import os
import re
import json
import logging
import tempfile
import io
import time
import signal
import subprocess
from threading import Event
from pathlib import Path
from threading import Thread, RLock, Timer
from collections import defaultdict
from queue import Queue, Empty
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse
from urllib.request import Request, urlopen

import telebot
from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
if not BOT_TOKEN:
    raise RuntimeError("BOT_TOKEN environment variable is required")

ADMIN_IDS = {
    int(value.strip())
    for value in os.getenv("ADMIN_IDS", "").split(",")
    if value.strip().lstrip("-").isdigit()
}
DATA_FILE = Path(os.getenv("DATA_FILE", "bot_data.json"))
MAX_TELEGRAM_TEXT = 3900
# Delete the original configured-channel media post only after its links have
# been saved and the live summary has been successfully published/updated.
DELETE_SOURCE_AFTER_COLLECTION = os.getenv("DELETE_SOURCE_AFTER_COLLECTION", "true").strip().lower() in {"1", "true", "yes", "on"}
# Render zero-downtime deploys may briefly run old and new instances together.
# Render normally sends SIGTERM to the old instance after its deploy grace
# period; keep the new instance healthy but do not start Telegram polling yet.
RENDER_POLLING_START_DELAY = max(65, int(os.getenv("RENDER_POLLING_START_DELAY", "75")))
shutdown_event = Event()

# Telegram API can occasionally respond slowly from Render. The library defaults
# to a 15-second read timeout, which caused summary publishing to fail.
try:
    telebot.apihelper.CONNECT_TIMEOUT = 25
    telebot.apihelper.READ_TIMEOUT = 60
except Exception:
    pass

bot = telebot.TeleBot(BOT_TOKEN, parse_mode=None)
logging.basicConfig(
    level=os.getenv("LOG_LEVEL", "INFO").upper(),
    format="%(asctime)s %(levelname)s %(name)s: %(message)s",
)
log = logging.getLogger("filename-gofile-organizer")
data_lock = RLock()
channel1_queue = Queue(maxsize=500)
channel1_queue_lock = RLock()
channel1_queued_ids = set()
CHANNEL1_QUEUE_DELAY = max(0.5, float(os.getenv("CHANNEL1_QUEUE_DELAY", "1.0")))

# Channel 2 groups separately arriving files after a 10-second quiet period.
CHANNEL2_BATCH_WAIT_SECONDS = 10
channel2_batch_lock = RLock()
channel2_pending_batches = {}
channel2_control_targets = {}
channel2_command_texts = {}
mega_link_lock = RLock()
mega_links_in_progress = set()

# Built-in noise words are deliberately conservative. Admin custom words are
# applied as whole words/phrases and are persisted in JSON.
BUILTIN_REMOVE_WORDS = [
    "download now", "join our channel", "join channel", "watch online",
    "uploaded by", "shared by", "forwarded from", "telegram",
    "t.me", "www.",
]

DEFAULT_DATA = {
    # The three workflows are independently configurable by private admin commands.
    "channel_ids": {
        "gofile": -1003701760731,
        "caption": -1003809972498,
        "hidden_name": -1003759240217,
        "mega_size": None,
    },
    "channel_id": None,  # legacy setting retained for backward compatibility
    "custom_remove_words": [],
    "collections": {},
    "live_posts": {},
    # Separate persistent tracking for Bot Live heartbeat messages.
    # Never reuse live_posts: that dictionary belongs to channel summary posts.
    "bot_status_posts": {},
    "bot_status_last_sent": {},
    "channel1_sticker_id": None,
    "link_auto_delete_minutes": 0,
    "leech_command": "/l1",
}

def load_data():
    if not DATA_FILE.exists():
        return json.loads(json.dumps(DEFAULT_DATA))
    try:
        with DATA_FILE.open("r", encoding="utf-8") as handle:
            loaded = json.load(handle)
        result = json.loads(json.dumps(DEFAULT_DATA))
        if isinstance(loaded, dict):
            result.update(loaded)
        if not isinstance(result.get("custom_remove_words"), list):
            result["custom_remove_words"] = []
        if not isinstance(result.get("collections"), dict):
            result["collections"] = {}
        if not isinstance(result.get("live_posts"), dict):
            result["live_posts"] = {}
        if not isinstance(result.get("bot_status_posts"), dict):
            result["bot_status_posts"] = {}
        if not isinstance(result.get("bot_status_last_sent"), dict):
            result["bot_status_last_sent"] = {}
        if not isinstance(result.get("channel_ids"), dict):
            result["channel_ids"] = dict(DEFAULT_DATA["channel_ids"])
        else:
            defaults = dict(DEFAULT_DATA["channel_ids"])
            defaults.update(result["channel_ids"])
            result["channel_ids"] = defaults
        return result
    except Exception:
        log.exception("Could not read JSON storage; starting with defaults")
        return json.loads(json.dumps(DEFAULT_DATA))

data = load_data()
# Existing convenient runtime views, backed by persistent JSON.
collections = defaultdict(dict)
for scope, groups in data.get("collections", {}).items():
    if isinstance(groups, dict):
        collections[str(scope)].update(groups)
live_posts = {
    str(key): value for key, value in data.get("live_posts", {}).items()
}

def save_data():
    """Atomic JSON write. Use a Render persistent disk for restart durability."""
    with data_lock:
        data["collections"] = {str(k): v for k, v in collections.items()}
        data["live_posts"] = {str(k): v for k, v in live_posts.items()}
        DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
        fd, temp_name = tempfile.mkstemp(
            prefix=DATA_FILE.name + ".", suffix=".tmp",
            dir=str(DATA_FILE.parent),
        )
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as handle:
                json.dump(data, handle, ensure_ascii=False, indent=2)
                handle.flush()
                os.fsync(handle.fileno())
            os.replace(temp_name, DATA_FILE)
        finally:
            if os.path.exists(temp_name):
                os.unlink(temp_name)

# Backup contains SETTINGS ONLY. Runtime collections, links and process data
# are deliberately excluded. Set BACKUP_CHANNEL_ID in Render as a recovery
# fallback if the local JSON file is ever lost; /setbackupchannel also stores it.
BACKUP_CHANNEL_ID = os.getenv("BACKUP_CHANNEL_ID", "").strip()
SETTINGS_BACKUP_VERSION = 1
SETTINGS_BACKUP_KEYS = (
    "channel_ids", "channel_id", "custom_remove_words",
    "channel1_sticker_id", "link_auto_delete_minutes", "leech_command",
)


def settings_snapshot():
    with data_lock:
        snapshot = {key: data.get(key) for key in SETTINGS_BACKUP_KEYS}
        snapshot["backup_version"] = SETTINGS_BACKUP_VERSION
        snapshot["backup_type"] = "my_cini_spot_bot_settings_only"
        snapshot["saved_at"] = int(time.time())
        return snapshot


def backup_settings_to_channel(notify_chat_id=None):
    channel_id = data.get("backup_channel_id") or BACKUP_CHANNEL_ID
    if not channel_id:
        return False
    payload = json.dumps(settings_snapshot(), ensure_ascii=False, indent=2).encode("utf-8")
    stream = io.BytesIO(payload)
    stream.name = "my_cini_spot_settings_backup.json"
    sent = bot.send_document(
        int(channel_id), stream,
        caption="⚙️ MY CINI SPOT — Settings Backup\nOnly bot settings are included. Links / collections / MEGA process data are not included.",
    )
    try:
        bot.pin_chat_message(int(channel_id), sent.message_id, disable_notification=True)
    except Exception:
        log.exception("Could not pin settings backup message")
        # Keep the uploaded document; do not remove a previous good backup.
    with data_lock:
        data["settings_backup_message_id"] = int(sent.message_id)
        # Persist the backup channel and message pointer without changing process data.
        save_data()
    log.info("Settings-only backup uploaded to channel %s (message %s)", channel_id, sent.message_id)
    if notify_chat_id:
        bot.send_message(notify_chat_id, "✅ Bot Settings Backup Channel-ல் சேமிக்கப்பட்டது.")
    return True


def restore_settings_from_backup():
    channel_id = data.get("backup_channel_id") or BACKUP_CHANNEL_ID
    if not channel_id:
        log.info("Settings restore skipped: backup channel is not configured")
        return False
    try:
        chat = bot.get_chat(int(channel_id))
        pinned = getattr(chat, "pinned_message", None)
        document = getattr(pinned, "document", None) if pinned else None
        if not document:
            log.warning("Settings restore skipped: no pinned backup document in channel %s", channel_id)
            return False
        file_info = bot.get_file(document.file_id)
        raw = bot.download_file(file_info.file_path)
        restored = json.loads(raw.decode("utf-8"))
        if restored.get("backup_type") != "my_cini_spot_bot_settings_only":
            raise ValueError("Pinned file is not a supported settings-only backup")
        with data_lock:
            for key in SETTINGS_BACKUP_KEYS:
                if key in restored:
                    data[key] = restored[key]
            if not isinstance(data.get("channel_ids"), dict):
                data["channel_ids"] = dict(DEFAULT_DATA["channel_ids"])
            merged = dict(DEFAULT_DATA["channel_ids"])
            merged.update(data["channel_ids"])
            data["channel_ids"] = merged
            if not isinstance(data.get("custom_remove_words"), list):
                data["custom_remove_words"] = []
            save_data()
        log.info("Restored bot settings from backup channel %s", channel_id)
        return True
    except Exception:
        log.exception("Could not restore bot settings from backup channel %s", channel_id)
        for admin_id in ADMIN_IDS:
            try:
                bot.send_message(admin_id, "⚠️ Settings Backup Restore தோல்வியடைந்தது. Render Logs-ஐச் சரிபார்க்கவும்.")
            except Exception:
                pass
        return False


def is_admin(user_id):
    return bool(user_id and user_id in ADMIN_IDS)

def private_admin_only(message):
    if getattr(message.chat, "type", None) != "private":
        bot.reply_to(message, "இந்த command-ஐ Bot private chat-ல் மட்டும் பயன்படுத்துங்கள்.")
        return False
    if not is_admin(getattr(message.from_user, "id", None)):
        bot.reply_to(message, "⛔ Admin மட்டும் இந்த command-ஐ பயன்படுத்த முடியும்.")
        return False
    return True

# Per-admin temporary states for setup commands.
pending_channel_setup = set()
pending_sticker_setup = set()

# ---------------------------------------------------------------------------
# Filename cleaning and metadata extraction
# ---------------------------------------------------------------------------
URL_RE = re.compile(r"https?://[^\s<>\])}]+", re.I)
QUALITY_RE = re.compile(r"(?i)\b(360|480|540|576|720|1080|1440|2160)\s*p\b|\b4k\b")

def extract_urls(text):
    found = URL_RE.findall(text or "")
    cleaned = []
    for url in found:
        url = url.rstrip(".,!?;:")
        if url and url not in cleaned:
            cleaned.append(url)
    return cleaned

def custom_words():
    with data_lock:
        return list(data.get("custom_remove_words", []))

def clean_filename(value, apply_custom=True):
    """Clean noisy release names while retaining release metadata."""
    s = (value or "").strip()
    if not s:
        return ""

    # Remove URLs, email-like handles, and common promotional fragments.
    s = URL_RE.sub(" ", s)
    s = re.sub(r"(?i)\b(?:https?://)?(?:www\.)?[a-z0-9-]+\.(?:com|in|net|org|xyz|io|co|me)\b", " ", s)
    s = re.sub(r"(?i)\b(?:@[A-Za-z0-9_]{2,}|t\.me/[A-Za-z0-9_]+)\b", " ", s)
    s = re.sub(
        r"(?i)\b(?:join\s+(?:our\s+)?(?:telegram\s+)?channel|"
        r"subscribe\s+now|watch\s+online|download\s+now|"
        r"click\s+here|free\s+download|follow\s+us)\b",
        " ", s,
    )
    s = re.sub(r"(?i)^\s*(?:uploaded\s+by|shared\s+by|forwarded\s+from)\s*[:\-]?\s*", "", s)

    # Preserve dots inside known release tokens before normalizing punctuation.
    s = s.replace("_", " ")
    s = re.sub(r"(?i)\b(web)\s*[\.\-_ ]?\s*(dl)\b", "WEB-DL", s)
    s = re.sub(r"(?i)\b(web)\s*[\.\-_ ]?\s*(rip)\b", "WEBRip", s)
    s = re.sub(r"(?i)\b(blu)\s*[\.\-_ ]?\s*(ray)\b", "BluRay", s)
    s = re.sub(r"(?i)\b(true)\s+web\s*dl\b", "TRUE WEB-DL", s)
    s = re.sub(r"(?i)\b(480|540|576|720|1080|1440|2160)\s*p\b", r"\1p", s)
    s = re.sub(r"(?i)\b(x\s*\.?\s*265)\b", "x265", s)
    s = re.sub(r"(?i)\b(x\s*\.?\s*264)\b", "x264", s)
    s = re.sub(r"(?i)\b(hevc|avc|aac|esub|hdr10|dovi|ddp?5?\.?1|atmos)\b",
               lambda m: m.group(0).upper(), s)
    # Remove file extension only from the end; it is not useful in a caption.
    s = re.sub(r"(?i)\.(?:mkv|mp4|avi|mov|wmv|m4v|mp3|flac|srt|zip|rar|7z)$", "", s)

    # Apply custom words conservatively as literal whole-word/phrase matches.
    if apply_custom:
        for word in custom_words():
            word = str(word).strip()
            if word:
                # Treat the configured text as a literal substring. This also
                # removes tags/phrases attached to punctuation or underscores.
                pattern = re.escape(word).replace(r"\ ", r"\s+")
                s = re.sub(pattern, " ", s, flags=re.I)

    # Remove remaining separator noise without deleting meaningful metadata.
    s = s.replace(".", " ")
    s = re.sub(r"\s*[-|•·]+\s*", " ", s)
    s = re.sub(r"[^\w\s\[\]\(\)\+\,'&]", " ", s, flags=re.UNICODE)
    s = re.sub(r"\s+", " ", s).strip(" _-")
    return s

def clean_caption_text(value):
    """Remove configured noise words while preserving caption labels/format."""
    if not value:
        return ""
    words = list(BUILTIN_REMOVE_WORDS) + custom_words()
    output = []
    for line in str(value).splitlines():
        current = line
        # Don't alter a line that consists only of a download URL.
        if current.strip().startswith(("http://", "https://")):
            output.append(current.strip())
            continue
        for word in sorted({str(w).strip() for w in words if str(w).strip()}, key=len, reverse=True):
            pattern = re.escape(word).replace(r"\ ", r"\s+")
            current = re.sub(pattern, "", current, flags=re.I)
        current = re.sub(r"[ \t]{2,}", " ", current)
        current = re.sub(r"[ \t]+([,:|])", r"\1", current)
        current = re.sub(r"([,:|])[ \t]{2,}", r"\1 ", current)
        current = current.strip(" \t-–|•")
        if current:
            output.append(current)
    result = "\n".join(output).strip()
    return result[:1024]

def quality_rank(text):
    match = QUALITY_RE.search(text or "")
    if not match:
        return 999
    return 2160 if match.group(0).casefold() == "4k" else int(match.group(1))

def extract_size_gb(value):
    match = re.search(r"(?i)\b(\d+(?:\.\d+)?)\s*(GB|GIB|MB|MIB)\b", value or "")
    if not match:
        return None
    amount = float(match.group(1))
    return amount if match.group(2).upper().startswith("G") else amount / 1024.0

def content_key(filename):
    value = clean_filename(filename)
    # Keep year, language, season and episode; strip only quality/codec/size.
    value = re.sub(r"(?i)\b(?:360|480|540|576|720|1080|1440|2160)p\b", " ", value)
    value = re.sub(
        r"(?i)\b(?:web-dl|webrip|bluray|hdtv|hdrip|avc|hevc|x264|x265|"
        r"aac|esub|hdr10|dovi|atmos)\b", " ", value,
    )
    value = re.sub(r"(?i)\b\d+(?:\.\d+)?\s*(?:mb|gb|mib|gib)\b", " ", value)
    value = re.sub(r"\s+", " ", value).strip(" -_")
    return value.casefold() or "unknown"

def get_media_original_filename(message):
    """Return only Telegram's actual file metadata; never infer from caption."""
    document = getattr(message, "document", None)
    video = getattr(message, "video", None)
    audio = getattr(message, "audio", None)
    candidates = [
        getattr(document, "file_name", None),
        getattr(video, "file_name", None),
        getattr(audio, "file_name", None),
    ]
    for candidate in candidates:
        if candidate and str(candidate).strip():
            name = str(candidate).strip()
            if name.casefold() not in {"file", "document", "video", "audio", "unknown"}:
                return name
    return None

def message_body(message):
    return "\n".join(
        part for part in [
            getattr(message, "text", "") or "",
            getattr(message, "caption", "") or "",
        ] if part
    )

# ---------------------------------------------------------------------------
# Link collection and live summary
# ---------------------------------------------------------------------------
def message_scope(message):
    # Keep private-chat collections separated by user; channel collections by chat.
    if getattr(message.chat, "type", None) == "private" and getattr(message, "from_user", None):
        return str(message.from_user.id)
    return str(message.chat.id)

def add_message_to_collection(message):
    scope_id = message_scope(message)
    body = message_body(message)
    urls = extract_urls(body)
    if not urls:
        return scope_id, 0, "no_links"

    original_name = get_media_original_filename(message)
    if original_name:
        filename = original_name
    else:
        # Link-post text is needed for collection heading; remove URLs first.
        filename = URL_RE.sub(" ", body)
        filename = next((line.strip() for line in filename.splitlines() if line.strip()), "")
    cleaned = clean_filename(filename) or "Unknown File"
    group_key = content_key(cleaned)
    bucket = collections[scope_id].setdefault(
        group_key, {"title": cleaned, "items": {}, "kind": "series" if re.search(
            r"(?i)\b(?:S\d{1,2}E\d{1,3}|Season\s*\d+|Episode\s*\d+)\b", cleaned
        ) else "movie"}
    )

    added = 0
    for url in urls:
        if url in bucket["items"]:
            continue
        metadata = body + " " + cleaned
        bucket["items"][url] = {
            "url": url,
            "name": cleaned,
            "quality": quality_rank(metadata),
            "size_gb": extract_size_gb(metadata),
        }
        added += 1
    if added:
        save_data()
    return scope_id, added, "ok"

def all_items(scope_id):
    result = []
    for bucket in collections[str(scope_id)].values():
        result.extend(bucket.get("items", {}).values())
    return sorted(result, key=lambda item: (
        item.get("quality", 999), item.get("name", "").casefold(), item.get("url", "")
    ))

def build_live_summary(scope_id):
    groups = collections[str(scope_id)]
    if not groups:
        return "இன்னும் cloud links வரவில்லை."
    sections = []
    ordered_groups = sorted(groups.values(), key=lambda b: (
        b.get("kind", "movie"), b.get("title", "").casefold()
    ))
    for kind, label in (("movie", "━━━━━━━━ 🎬 𝗠𝗢𝗩𝗜𝗘𝗦 ━━━━━━━━"), ("series", "━━━━━━━━ 📺 𝗪𝗘𝗕 𝗦𝗘𝗥𝗜𝗘𝗦 ━━━━━━━━")):
        kind_groups = [b for b in ordered_groups if b.get("kind", "movie") == kind]
        if not kind_groups:
            continue
        sections.append(label)
        for bucket in kind_groups:
            items = sorted(bucket.get("items", {}).values(), key=lambda item: (
                item.get("quality", 999), item.get("name", "").casefold(), item.get("url", "")
            ))
            lines = [f"🎞️ {bucket.get('title', 'Unknown File')}", "", "📥 ALL QUALITY LINKS"]
            for item in items:
                quality = item.get("release_label") or channel1_release_label(
            item.get("source_text", ""), item.get("quality", 999)
        )
                size = item.get("size_gb")
                size_text = ""
                if size is not None:
                    size_text = f" ({size:.2f}GB)" if size >= 1 else f" ({size * 1024:.0f}MB)"
                lines.extend([f"{quality}{size_text}", item.get("url", ""), ""])
            large = [
                item for item in items
                if item.get("size_gb") is not None and item["size_gb"] > 4
            ]
            lines.extend(["━━━━━━━━━━━━━━━━━━", "📦 ABOVE 4GB FILES"])
            if large:
                for item in large:
                    quality = item.get("release_label") or channel1_release_label(
            item.get("source_text", ""), item.get("quality", 999)
        )
                    lines.extend([f"{quality} – {item['size_gb']:.2f}GB", item.get("url", "")])
            else:
                lines.append("இன்னும் 4GB-க்கு மேல் files இல்லை.")
            sections.append("\n".join(lines))
    result = "\n\n".join(sections)
    if len(result) > MAX_TELEGRAM_TEXT:
        result = result[:MAX_TELEGRAM_TEXT - 80] + "\n\n…Summary நீளமாக உள்ளது. /links மூலம் எல்லா URLs-ஐப் பெறுங்கள்."
    return result

def live_keyboard(scope_id):
    keyboard = InlineKeyboardMarkup()
    keyboard.add(InlineKeyboardButton(
        "📋 Copy All Quality Links", callback_data=f"copy_all:{scope_id}"
    ))
    keyboard.add(InlineKeyboardButton(
        "📋 Copy Above 4GB Links", callback_data=f"copy_large:{scope_id}"
    ))
    return keyboard

def publish_or_update_live_post(scope_id, chat_id):
    text = build_live_summary(scope_id)
    message_id = live_posts.get(str(scope_id))
    if message_id:
        try:
            bot.edit_message_text(
                text, chat_id, int(message_id),
                reply_markup=live_keyboard(scope_id),
                disable_web_page_preview=True,
            )
            return
        except Exception as exc:
            log.info("Live summary edit failed; sending a new one: %s", exc)
    sent = bot.send_message(
        chat_id, text, reply_markup=live_keyboard(scope_id),
        disable_web_page_preview=True,
    )
    live_posts[str(scope_id)] = sent.message_id
    save_data()

# ---------------------------------------------------------------------------
# Four channel workflows
# ---------------------------------------------------------------------------
CHANNEL_KEYS = {
    "1": "gofile",
    "2": "caption",
    "3": "hidden_name",
    "4": "mega_size",
}
CHANNEL_LABELS = {
    "gofile": "Channel 1 - Automatic Cloud Link Organizer",
    "caption": "Movie / Web Series Caption Format",
    "hidden_name": "Hidden Original Filename -> Caption",
    "mega_size": "MEGA Link + File Size Converter",
}


def current_channel_id(key):
    ids = data.get("channel_ids", {})
    return ids.get(key)


def clean_release_caption(value):
    """Extract and normalize a release filename from varied forwarded captions."""
    raw = (value or "").strip()
    if not raw:
        return ""

    # Captions often contain a filename followed by download links and promo text.
    # Prefer the line that actually contains a supported media extension.
    lines = [line.strip() for line in raw.splitlines() if line.strip()]
    extension_pattern = re.compile(r"(?i)\.(mkv|mp4|avi|mov|wmv|m4v)\b")
    filename_line = next((line for line in lines if extension_pattern.search(line)), raw)
    s = filename_line

    # Apply the configured Custom Remove Words to Channel 2 filenames too.
    # Use literal matching before punctuation/Unicode normalization so styled
    # Telegram tags such as 𝗛𝗶𝗧𝗟𝗘𝗥»𝗬𝗧 are removed exactly as configured.
    for configured_word in sorted(
        {str(word).strip() for word in custom_words() if str(word).strip()},
        key=len, reverse=True,
    ):
        pattern = re.escape(configured_word).replace(r"\ ", r"\s+")
        s = re.sub(pattern, " ", s, flags=re.I)

    s = URL_RE.sub(" ", s)
    s = re.sub(r"(?i)\b(?:https?://)?(?:www\.)?[a-z0-9-]+\.(?:com|in|net|org|xyz|io|co|me)\b", " ", s)
    s = re.sub(r"(?i)@[A-Za-z0-9_]{2,}", " ", s)
    s = re.sub(
        r"(?i)\b(?:uploaded\s+by|shared\s+by|forwarded\s+from|join\s+(?:(?:our|now)\s+)?(?:channel|now)?|join\s+telegram|subscribe\s+now|download\s+now|watch\s+online|click\s+here|follow\s+us|best\s+experience)\b",
        " ", s,
    )
    # Remove common promo / download labels even when the emoji differs.
    s = re.sub(r"(?im)^\s*(?:🔥|📢|📥|👇|➡️|⚡|💢|🍿|🤝|channel\s*:|admin\s*:|main\s+channel\s*:|office(?:/backup)?\s*:|sony\s+vizha\s*:).*?$", " ", s)

    s = s.replace("_", " ")
    ext_match = re.search(r"(?i)\.(mkv|mp4|avi|mov|wmv|m4v)\s*$", s)
    extension = "." + ext_match.group(1).lower() if ext_match else ""
    if ext_match:
        s = s[:ext_match.start()]

    # Repair occasional split words such as "A ccordion" without merging
    # ordinary title words such as "A Silent Voice".
    s = re.sub(r"\b([A-Z])\s+([a-z]{3,})\b", lambda m: m.group(1) + m.group(2), s)

    s = re.sub(r"(?i)\btrue\s*[._ -]*\s*web\s*[._ -]*\s*dl\b", "TRUE WEB-DL", s)
    s = re.sub(r"(?i)\bweb\s*[._ -]*\s*dl\b", "WEB-DL", s)
    s = re.sub(r"(?i)\bweb\s*[._ -]*\s*rip\b", "WEBRip", s)
    s = re.sub(r"(?i)\bblu\s*[._ -]*\s*ray\b", "BluRay", s)
    s = re.sub(r"(?i)\b(\d{3,4})\s*p\b", r"\1p", s)

    # Normalize episode tokens before dots are converted to separators.
    s = re.sub(
        r"(?i)\bS\s*(\d{1,2})[\s._-]*E\s*(\d{1,3})\b",
        lambda m: f"S{int(m.group(1)):02d} E{int(m.group(2)):02d}", s,
    )
    s = re.sub(
        r"(?i)\bSeason\s*(\d{1,2})[\s._-]*Episode\s*(\d{1,3})\b",
        lambda m: f"S{int(m.group(1)):02d} E{int(m.group(2)):02d}", s,
    )

    # Preserve meaningful hyphens and decimal audio values while spacing separators.
    protected = {}
    for index, token in enumerate(("TRUE WEB-DL", "WEB-DL", "BD-Rip", "WEBRip", "BluRay")):
        placeholder = f"ZZTOKEN{index}ZZ"
        pattern = re.compile(re.escape(token), re.I)
        if pattern.search(s):
            s = pattern.sub(placeholder, s)
            protected[placeholder] = token
    decimals = {}
    def keep_decimal(match):
        key = f"ZZDECIMAL{len(decimals)}ZZ"
        decimals[key] = match.group(0)
        return key
    s = re.sub(r"(?<=\d)\.(?=\d)(?!\d{3,4}\s*p\b)", keep_decimal, s)
    s = s.replace(".", " ")
    for placeholder, decimal in decimals.items():
        s = s.replace(placeholder, decimal)
    s = re.sub(r"\s*[-|•·]+\s*", " - ", s)
    for placeholder, token in protected.items():
        s = s.replace(placeholder, token)
    s = re.sub(r"\s+", " ", s).strip(" -_|:;")
    s = re.sub(r"\s*\(\s*", " (", s)
    s = re.sub(r"\s*\)\s*", ") ", s)
    s = re.sub(r"\s+", " ", s).strip()
    if extension:
        s += extension
    return s[:1024]


def extract_hidden_video_title(message):
    """Try embedded video metadata tags if Telegram did not expose a filename.

    Telegram's Bot API often omits the original filename for messages sent as
    Video. This fallback reads embedded title/description tags with ffprobe.
    It cannot recover a filename that is not present in the uploaded media.
    """
    video = getattr(message, "video", None)
    media = video or getattr(message, "document", None)
    file_id = getattr(media, "file_id", None) if media else None
    if not file_id:
        return None
    try:
        info = bot.get_file(file_id)
        # Avoid attempting very large downloads through Telegram's Bot API.
        if getattr(info, "file_size", 0) and info.file_size > 20 * 1024 * 1024:
            log.info("Skip embedded metadata read: media exceeds Bot API download limit")
            return None
        payload = bot.download_file(info.file_path)
        suffix = Path(getattr(info, "file_path", "video.bin")).suffix or ".bin"
        with tempfile.NamedTemporaryFile(suffix=suffix) as temp:
            temp.write(payload)
            temp.flush()
            result = subprocess.run(
                ["ffprobe", "-v", "quiet", "-show_entries",
                 "format_tags=title,filename,description,comment",
                 "-of", "json", temp.name],
                capture_output=True, text=True, timeout=15, check=False,
            )
        if result.returncode != 0:
            return None
        parsed = json.loads(result.stdout or "{}")
        tags = parsed.get("format", {}).get("tags", {})
        for key in ("title", "filename", "description", "comment"):
            value = tags.get(key) or tags.get(key.upper())
            if value and str(value).strip():
                candidate = str(value).strip()
                candidate = re.sub(r"(?i)\.(?:mkv|mp4|avi|mov|wmv|m4v)$", "", candidate)
                if len(candidate) > 3 and candidate.casefold() not in {"video", "unknown", "file"}:
                    return candidate
    except FileNotFoundError:
        log.warning("ffprobe is not installed; cannot inspect hidden video metadata")
    except Exception:
        log.exception("Could not inspect embedded video filename metadata")
    return None


def channel1_normalize_styled_text(value):
    """Convert common mathematical bold/sans Telegram text to plain ASCII."""
    source = (
        "𝗔𝗕𝗖𝗗𝗘𝗙𝗚𝗛𝗜𝗝𝗞𝗟𝗠𝗡𝗢𝗣𝗤𝗥𝗦𝗧𝗨𝗩𝗪𝗫𝗬𝗭"
        "𝗮𝗯𝗰𝗱𝗲𝗳𝗴𝗵𝗶𝗷𝗸𝗹𝗺𝗻𝗼𝗽𝗾𝗿𝘀𝘁𝘂𝘃𝘄𝘅𝘆𝘇"
        "𝟬𝟭𝟮𝟯𝟰𝟱𝟲𝟳𝟴𝟵"
    )
    target = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    return str(value or "").translate(str.maketrans(source, target))


def channel1_identity_parts(filename):
    """Build a conservative identity: movie title+year, or series title+year+season.

    Quality, episode, language, audio and release-source labels are item metadata,
    not identity. This prevents a language/quality variation from splitting a show.
    """
    raw = channel1_normalize_styled_text(filename).strip()
    raw = re.sub(r"(?i)^\s*🎬\s*", "", raw)
    raw = re.sub(r"(?i)^\s*EDITING\s+AREA\s*:?\s*", "", raw)
    # These are audio/release labels, not part of a movie or series title.
    # Removing them makes "Spectre (2015)" and
    # "Spectre (2015) Original Audios Multi Audio" share one identity.
    raw = re.sub(r"(?i)\b(?:original\s+audios?|multi[\s_-]*audio)\b", " ", raw)

    # Capture season before stripping episode information.
    season_match = re.search(r"(?i)\bS\s*(\d{1,2})\b|\bSEASON\s*(\d{1,2})\b", raw)
    season = int(next((g for g in season_match.groups() if g), 0)) if season_match else 0
    is_series = bool(season_match or re.search(
        r"(?i)\b(?:EP(?:ISODE)?\s*\d{1,3}|S\d{1,2}\s*E\d{1,3})\b", raw
    ))

    # Remove language lists in brackets, but keep ordinary title words.
    language_words = r"Tamil|Telugu|Malayalam|Kannada|Hindi|English|Korean|Japanese|Chinese|Arabic|Bengali|Marathi|Punjabi|Gujarati|Spanish|French|German|Thai|Indonesian|Vietnamese|Tam|Tel|Mal|Kan|Hin|Kor|Eng"
    raw = re.sub(r"(?i)\[[^\]]*(?:" + language_words + r")[^\]]*\]", " ", raw)
    raw = re.sub(r"(?i)\([^)]*(?:" + language_words + r")[^)]*\)", " ", raw)
    # Language labels outside brackets are release metadata when placed before
    # common quality/source tags (e.g. "S01 Tamil TRUE WEB DL").
    raw = re.sub(
        r"(?i)\b(?:" + language_words + r")\b(?=\s*(?:TRUE\s+)?(?:WEB|HQ|HD|PRE\s*[-_. ]?DVD|(?:360|480|540|576|720|1080|1440|2160)\s*p)\b)",
        " ", raw,
    )

    # Remove language labels from the release title identity. They are used
    # separately to build language-specific posts below.
    raw = re.sub(r"(?i)\[[^\]]*(?:" + language_words + r")[^\]]*\]", " ", raw)
    raw = re.sub(r"(?i)\b(?:" + language_words + r")\b(?=\s*(?:\+|&|,|/|$))", " ", raw)
    raw = re.sub(r"(?i)(?:\s+|^)(?:Tamil|Telugu|Malayalam|Kannada|Hindi|English|Korean|Japanese|Chinese|Arabic|Bengali|Marathi|Punjabi|Gujarati|Spanish|French|German|Thai|Indonesian|Vietnamese|Tam|Tel|Mal|Kan|Hin|Kor|Eng)(?:\s*(?:\+|&|,|/)?\s*(?:Tamil|Telugu|Malayalam|Kannada|Hindi|English|Korean|Japanese|Chinese|Arabic|Bengali|Marathi|Punjabi|Gujarati|Spanish|French|German|Thai|Indonesian|Vietnamese|Tam|Tel|Mal|Kan|Hin|Kor|Eng))*\s*$", " ", raw, flags=re.I)

    # Strip audio/technical/release descriptors, but retain title, year and season.
    raw = re.sub(r"(?i)\([^)]*(?:DDP?|DD\s*\+|Kbps|AAC|AC3|EAC3|DTS|\b(?:2[ ._]0|5[ ._]1|7[ ._]1)\b)[^)]*\)", " ", raw)
    raw = re.sub(r"(?i)\bDD\s*\+?\s*5[ ._]?1\b|\b\d{2,4}\s*Kbps\b|\b(?:AAC|AC3|EAC3|DTS|DDP?)\b", " ", raw)
    # Quality/source tags are link metadata, never part of the movie identity.
    raw = re.sub(r"(?i)\b(?:360|480|540|576|720|1080|1440|2160)\s*p\b|\b4k\b", " ", raw)
    raw = re.sub(r"(?i)\b(?:TRUE\s+)?WEB\s*[-_. ]?DL\b|\bWEB\s*[-_. ]?RIP\b|\bBLU\s*[-_. ]?RAY\b|\bBD\s*[-_. ]?RIP\b|\bBR\s*[-_. ]?RIP\b|\bHDRIP\b|\bHDTV\b|\bPRE\s*[-_. ]?DVD\b", " ", raw)
    raw = re.sub(r"(?i)\b(?:SDR|HDR10|HDR|HQ|HD|x264|x265|H264|H265|HEVC|AVC|DOVI|ATMOS|ESUB)\b", " ", raw)
    # Print/source tags are also release metadata, not part of the movie name.
    # Keep CAM/TS/TC/DVD detection in channel1_detect_print_alert(), but strip
    # them from identity so CAM and WEB/BluRay copies of the same film group.
    raw = re.sub(
        r"(?i)\b(?:HDCAM|HD\s*[-_. ]?CAM|CAM(?:[\s._-]*RIP)?|HDTS|TS|TELE[\s._-]*SYNC|HDTC|TC|TELE[\s._-]*CINE|DVD(?:[\s._-]*RIP)?|SCR(?:EENER)?)\b",
        " ", raw,
    )
    raw = re.sub(r"(?i)\b\d+(?:\.\d+)?\s*(?:MB|GB|MIB|GIB)\b", " ", raw)

    # Remove episode labels/ranges; episode remains attached to each link below.
    raw = re.sub(r"(?i)\bS\s*\d{1,2}\s*E\s*\d{1,3}\b", " ", raw)
    raw = re.sub(r"(?i)\b(?:EP|EPISODE)\s*\(\s*\d{1,3}\s+\d{1,3}\s*\)", " ", raw)
    raw = re.sub(r"(?i)\b(?:EP|EPISODE|E)\s*\(?\s*\d{1,3}(?:\s*[-–]\s*\d{1,3})?\s*\)?", " ", raw)
    raw = re.sub(r"(?i)\bSEASON\s*\d{1,2}\b", " ", raw)
    # Remove stray audio-track suffixes only when audio metadata was present.
    if re.search(r"(?i)DDP?|Kbps|AAC|AC3|EAC3|DTS|WEB\s*[-_. ]?DL|WEB\s*[-_. ]?RIP", filename or ""):
        raw = re.sub(r"\s+\d{1,2}\s*$", "", raw)

    title = clean_filename(raw) or "Unknown File"
    # Repair unmatched brackets left behind when a release title ends in a year.
    if title.count("(") > title.count(")"):
        title = title.replace("(", "")
    if title.count("[") > title.count("]"):
        title = title.replace("[", "")
    # Preserve year exactly; normalize punctuation/case only for matching.
    title = re.sub(r"\s+", " ", title).strip(" -_()[]")
    title = re.sub(r"\s*\((19\d{2}|20\d{2})$", r" \1", title)
    year = re.search(r"\b(19\d{2}|20\d{2})\b", title)
    year_text = year.group(1) if year else ""
    season_text = f"S{season:02d}" if is_series and season else ("S00" if is_series else "")
    identity = re.sub(r"[^a-z0-9]+", " ", title.casefold()).strip()
    identity = re.sub(r"\s+", " ", identity)
    return title or "Unknown File", identity, year_text, season_text, is_series


def channel1_detect_languages(value):
    """Return every recognized language in source order (including multi-audio)."""
    text = channel1_normalize_styled_text(value)
    # An explicit Multi Audio label is authoritative even when the source
    # heading does not enumerate every language.
    if re.search(r"(?i)\bmulti[\s_-]*audio\b", text):
        return ["Multi Audio"]
    aliases = [
        ("Tamil", ("Tamil", "Tam")),
        ("Telugu", ("Telugu", "Tel")),
        ("Hindi", ("Hindi", "Hin")),
        ("Malayalam", ("Malayalam", "Mal")),
        ("Kannada", ("Kannada", "Kan")),
        ("English", ("English", "Eng")),
        ("Korean", ("Korean", "Kor")),
        ("Japanese", ("Japanese", "Jap")),
        ("Chinese", ("Chinese", "Chi")),
        ("Arabic", ("Arabic",)),
        ("Bengali", ("Bengali",)),
        ("Marathi", ("Marathi",)),
        ("Punjabi", ("Punjabi",)),
        ("Gujarati", ("Gujarati",)),
        ("Spanish", ("Spanish",)),
        ("French", ("French",)),
        ("German", ("German",)),
        ("Thai", ("Thai",)),
        ("Indonesian", ("Indonesian",)),
        ("Vietnamese", ("Vietnamese",)),
    ]
    found = []
    for canonical, names in aliases:
        pattern = r"(?i)(?<![A-Za-z])(?:" + "|".join(map(re.escape, names)) + r")(?![A-Za-z])"
        match = re.search(pattern, text)
        if match:
            found.append((match.start(), canonical))
    if not found and re.search(r"(?i)\bmulti[\s_-]*audio\b", text):
        # Cloud Link Updater headings may say only "Multi Audio" without
        # listing the actual languages. Keep those links in the Multi Audio
        # bucket instead of incorrectly creating an Unknown Language post.
        return ["Multi Audio"]
    return [name for _pos, name in sorted(found)]


def channel1_detect_language(value):
    languages = channel1_detect_languages(value)
    return languages[0] if languages else "Unknown Language"


def channel1_detect_print_alert(value):
    """Detect theatre/pre-DVD release tags from the original filename metadata."""
    text = channel1_normalize_styled_text(value)
    theatre_patterns = (
        # CAM family and common uploader variants.
        r"\b(?:HDCAM|HD[\s._-]*CAM|HQ[\s._-]*CAM|CLEAN[\s._-]*CAM|PROPER[\s._-]*CAM|LINE[\s._-]*CAM|KOREAN[\s._-]*CAM|RUSSIAN[\s._-]*CAM|CAM(?:[\s._-]*RIP|[\s._-]*PRINT)?)\b",
        # Telesync / TS family.
        r"\b(?:HD[\s._-]*TS|TS|TELE[\s._-]*SYNC|TELESYNC)\b",
        # Telecine / TC family.
        r"\b(?:HD[\s._-]*TC|TC|TELE[\s._-]*CINE|TELECINE)\b",
    )
    if any(re.search(pattern, text, re.I) for pattern in theatre_patterns):
        return "theatre"
    # Pre-DVD, DVD screener and DVD-rip labels are separately identified.
    dvd_patterns = (
        r"\bPRE[\s._-]*DVD(?:[\s._-]*RIP)?\b",
        r"\bDVD[\s._-]*(?:RIP|SCR|SCREENER)\b",
        r"\b(?:DVD|DVDSCR|PDVD)\b",
    )
    if any(re.search(pattern, text, re.I) for pattern in dvd_patterns):
        return "dvd"
    return ""


def channel1_display_title(filename):
    title = channel1_identity_parts(filename)[0]
    languages = channel1_detect_languages(filename)
    if len(languages) == 1:
        return f"{title} {languages[0]}"
    if len(languages) > 1:
        return f"{title} Multi Audio"
    return f"{title} Unknown Language"


def channel1_group_key(filename, metadata=""):
    """Group by title/year/season and language class; quality stays per link."""
    _title, identity, year, season, is_series = channel1_identity_parts(filename)
    languages = channel1_detect_languages(f"{filename} {metadata}")
    language_class = languages[0].casefold() if len(languages) == 1 else ("multi audio" if len(languages) > 1 else "unknown language")
    kind = "series" if is_series else "movie"
    return "|".join((kind, identity or "unknown", year, season, language_class))


def channel1_episode_label(value):
    """Extract single episodes or episode ranges such as EP (03-04)."""
    text = str(value or "")
    match = re.search(r"(?i)\bS\s*(\d{1,2})\s*E\s*(\d{1,3})\b", text)
    if match:
        return f"S{int(match.group(1)):02d}E{int(match.group(2)):02d}"
    match = re.search(
        r"(?i)\b(?:EP(?:ISODE)?|E)\s*\(?\s*(\d{1,3})\s*[-–]\s*(\d{1,3})\s*\)?",
        text,
    )
    if match:
        return f"EP ({int(match.group(1)):02d}-{int(match.group(2)):02d})"
    match = re.search(r"(?i)\b(?:EP(?:ISODE)?|E)\s*\(?\s*(\d{1,3})", text)
    if match:
        return f"EP{int(match.group(1)):02d}"
    return ""


def channel1_parse_sections(body, fallback_name=None):
    """Parse one or many 🎬 title blocks from a forwarded/editing-area message."""
    lines = str(body or "").splitlines()
    sections = []
    current_title = None
    current_lines = []
    for line in lines:
        stripped = line.strip()
        if re.match(r"^🎬\s*", stripped):
            if current_title is not None:
                sections.append((current_title, current_lines))
            current_title = re.sub(r"^🎬\s*", "", stripped).strip()
            current_lines = []
        elif current_title is not None:
            current_lines.append(stripped)
    if current_title is not None:
        sections.append((current_title, current_lines))

    if not sections:
        # A GoFile Dump may contain many filename + Cloud Link pairs in one
        # message without 🎬 headings. Treat each filename as its own release
        # block so its language/quality/size stay attached to the right URL.
        filename_re = re.compile(r"(?i)\.(?:mkv|mp4|avi|mov|wmv|m4v|mp3|flac)\b")
        file_blocks = []
        current_title = None
        current_lines = []
        for line in lines:
            stripped = line.strip()
            if filename_re.search(stripped):
                if current_title is not None:
                    file_blocks.append((current_title, current_lines))
                current_title = stripped
                current_lines = [stripped]
            elif current_title is not None:
                current_lines.append(stripped)
        if current_title is not None:
            file_blocks.append((current_title, current_lines))

        if file_blocks:
            sections = file_blocks
        else:
            title = fallback_name or next((x.strip() for x in lines if x.strip() and x.strip().casefold() not in {"editing area:", "editing area"}), "Unknown File")
            sections = [(title, lines)]

    parsed = []
    for title, section_lines in sections:
        pending_meta = []
        for line in section_lines:
            if not line:
                continue
            if URL_RE.search(line):
                urls = extract_urls(line)
                meta = " ".join(pending_meta[-2:])
                # If no per-link line exists, use the title only; never borrow
                # quality/size from a different movie or episode block.
                for url in urls:
                    parsed.append((title, meta or title, url))
                pending_meta = []
            else:
                # Ignore editing labels and keep only nearby metadata lines.
                if line.casefold() not in {"editing area:", "editing area"}:
                    pending_meta.append(line)
                    if len(pending_meta) > 3:
                        pending_meta = pending_meta[-3:]
    return parsed


def channel1_release_label(value, quality=999):
    """Readable quality/source label when a release has no numeric resolution."""
    if quality != 999:
        return f"{quality}p"
    text = channel1_normalize_styled_text(value)
    patterns = (
        # Keep source-print names visible when no numeric resolution is present.
        (r"\bPRE[\s._-]*DVD(?:[\s._-]*RIP)?\b", "PreDVD"),
        (r"\bDVD[\s._-]*(?:SCR|SCREENER)\b|\bDVDSCR\b", "DVDScr"),
        (r"\bPDVD\b", "PDVD"),
        (r"\bDVD[\s._-]*RIP\b|\bDVD\b", "DVD"),
        (r"\bHDCAM\b|\bHD[\s._-]*CAM\b", "HDCAM"),
        (r"\b(?:HQ|CLEAN|PROPER|LINE|KOREAN|RUSSIAN)[\s._-]*CAM\b|\bCAM(?:[\s._-]*RIP)?\b", "CAM"),
        (r"\bHD[\s._-]*TS\b|\bTS\b|\bTELE[\s._-]*SYNC\b", "TS"),
        (r"\bHD[\s._-]*TC\b|\bTC\b|\bTELE[\s._-]*CINE\b", "TC"),
        (r"\bTRUE\s+WEB\s*[-_. ]?DL\b", "TRUE WEB-DL"),
        (r"\bWEB\s*[-_. ]?DL\b", "WEB-DL"),
        (r"\bWEB\s*[-_. ]?RIP\b", "WEBRip"),
        (r"\bBLU\s*[-_. ]?RAY\b", "BluRay"),
        (r"\bBR\s*[-_. ]?RIP\b", "BR-Rip"),
        (r"\bHQ\s+HDRIP\b", "HQ HDRip"),
        (r"\bHDRIP\b", "HDRip"),
        (r"\bHDTV\b", "HDTV"),
    )
    for pattern, label in patterns:
        if re.search(pattern, text, re.I):
            return label
    return "Unspecified Quality"


def channel1_item_sort_key(item):
    episode = item.get("episode", "")
    match = re.search(r"(?i)(?:S\d{2}E|EP\s*\()?([0-9]{1,3})", episode)
    episode_number = int(match.group(1)) if match else 0
    return (episode_number, item.get("quality", 999), item.get("url", ""))

def channel1_group_token(group_key):
    import hashlib
    return hashlib.md5(str(group_key).encode("utf-8")).hexdigest()[:12]


def channel1_live_key(scope_id, group_key):
    return f"channel1:{scope_id}:{channel1_group_token(group_key)}"


def channel1_keyboard(scope_id, group_key, bucket=None):
    """Copy files up to 4GB; show a separate button for each file above 4GB."""
    import hashlib
    token = channel1_group_token(group_key)
    keyboard = InlineKeyboardMarkup(row_width=1)
    if (bucket or {}).get("size_class") != "4gbplus":
        keyboard.add(InlineKeyboardButton(
            "📋 Copy Links (Up to 4GB)", callback_data=f"c1copy:{scope_id}:{token}"
        ))
    items = sorted((bucket or {}).get("items", {}).values(), key=channel1_item_sort_key)
    for item in items:
        size = item.get("size_gb")
        if size is None or size <= 4:
            continue
        languages = item.get("languages") or []
        language_text = " + ".join(languages) if languages else "Language ?"
        size_text = f"({size:.2f}".rstrip("0").rstrip(".") + "GB)" if size >= 1 else f"({size * 1024:.0f}MB)"
        item_token = hashlib.md5(item.get("url", "").encode("utf-8")).hexdigest()[:10]
        label = f"⬆️ ABOVE 4GB | {language_text} | {size_text}"
        keyboard.add(InlineKeyboardButton(
            label[:60], callback_data=f"c1one:{scope_id}:{token}:{item_token}"
        ))
    return keyboard


def find_channel1_group(scope_id, token):
    # A stale/empty collection must not crash the Copy button callback.
    for group_key, bucket in collections.get(str(scope_id), {}).items():
        if channel1_group_token(group_key) == token:
            return group_key, bucket
    return None, None


def premium_movie_title(value, kind="movie", alert=False):
    """Premium bold title with the correct movie/series icon and alert prefix."""
    text = str(value or "Unknown File")
    normal = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    styled = (
        "𝗔𝗕𝗖𝗗𝗘𝗙𝗚𝗛𝗜𝗝𝗞𝗟𝗠𝗡𝗢𝗣𝗤𝗥𝗦𝗧𝗨𝗩𝗪𝗫𝗬𝗭"
        "𝗮𝗯𝗰𝗱𝗲𝗳𝗴𝗵𝗶𝗷𝗸𝗹𝗺𝗻𝗼𝗽𝗾𝗿𝘀𝘁𝘂𝘃𝘄𝘅𝘆𝘇"
        "𝟬𝟭𝟮𝟯𝟰𝟱𝟲𝟳𝟴𝟵"
    )
    icon = "📺" if kind == "series" else "🎬"
    prefix = "🚨 " if alert else ""
    return f"{prefix}{icon} " + text.translate(str.maketrans(normal, styled))


def build_channel1_group_summary(bucket):
    items = sorted(bucket.get("items", {}).values(), key=channel1_item_sort_key)
    # Alert from source filename tags, not resolution. This leaves movie identity
    # and grouping untouched while making the print type visible in the heading.
    print_alerts = {
        channel1_detect_print_alert(item.get("source_text", ""))
        for item in items
    }
    kind = bucket.get("kind", "movie")
    has_print_alert = bool(print_alerts)
    lines = ["━━━━━━━━━━━━━━━━━━"]
    lines.append("📺 𝗪𝗘𝗕 𝗦𝗘𝗥𝗜𝗘𝗦 𝗥𝗘𝗟𝗘𝗔𝗦𝗘" if kind == "series" else "🎬 𝗠𝗢𝗩𝗜𝗘 𝗥𝗘𝗟𝗘𝗔𝗦𝗘")
    lines.append("━━━━━━━━━━━━━━━━━━")
    if "theatre" in print_alerts:
        lines.append("🚨 THEATER PRINT ALERT • CAM / TS / TC")
    if "dvd" in print_alerts:
        lines.append("🚨 DVD / PREDVD PRINT ALERT")
    lines.extend([premium_movie_title(bucket.get("title", "Unknown File"), kind, has_print_alert)])
    # Mixed-language variants (e.g. Tam+Tel+Hin and Tam+Tel+Hin+Mal+Kan+Eng)
    # intentionally share one Multi Audio group, regardless of exact track list.
    group_languages = bucket.get("languages") or []
    if len(group_languages) > 1 or (group_languages and group_languages[0] == "Multi Audio"):
        lines.append("🔊 Audio: Multi Audio")
    elif len(group_languages) == 1:
        lines.append(f"🔊 Audio: {group_languages[0]}")
    else:
        lines.append("🔊 Audio: Unknown Language")
    lines.extend(["", "━━━━━━━━━━━━━━━━━━", "📥 𝗔𝗩𝗔𝗜𝗟𝗔𝗕𝗟𝗘 𝗤𝗨𝗔𝗟𝗜𝗧𝗜𝗘𝗦", ""])
    normal_items = [item for item in items if item.get("size_gb") is None or item.get("size_gb") <= 4]
    large_items = [item for item in items if item.get("size_gb") is not None and item.get("size_gb") > 4]

    for item in normal_items:
        size = item.get("size_gb")
        quality = item.get("release_label") or channel1_release_label(
            item.get("source_text", ""), item.get("quality", 999)
        )
        size_text = ""
        if size is not None:
            size_text = f" ({size:.2f}GB)" if size >= 1 else f" ({size * 1024:.0f}MB)"
        episode = (item.get("episode", "") + " – ") if item.get("episode") else ""
        print_type = channel1_detect_print_alert(item.get("source_text", ""))
        alert_prefix = "🚨 " if print_type else ""
        lines.extend([f"{alert_prefix}📥 {episode}{quality}{size_text}", item.get("url", ""), ""])

    if large_items:
        lines.extend(["━━━━━━━━━━━━━━━━━━", "📦 ABOVE 4GB FILES", ""])
        for item in large_items:
            size = item.get("size_gb")
            quality = item.get("release_label") or channel1_release_label(
                item.get("source_text", ""), item.get("quality", 999)
            )
            episode = (item.get("episode", "") + " – ") if item.get("episode") else ""
            size_text = f" ({size:.2f}GB)"
            print_type = channel1_detect_print_alert(item.get("source_text", ""))
            alert_prefix = "🚨 " if print_type else ""
            lines.extend([f"{alert_prefix}⬆️ {episode}{quality}{size_text}", item.get("url", ""), ""])

    result = "\n".join(lines).strip()
    if len(result) > MAX_TELEGRAM_TEXT:
        result = result[:MAX_TELEGRAM_TEXT - 40] + "\n…More links available with Copy Links."
    return result


def add_channel1_message(message, scope_id_override=None):
    """Collect links into separate per-language and above-4GB movie tasks."""
    scope_id = str(scope_id_override if scope_id_override is not None else message.chat.id)
    body = message_body(message)
    urls = extract_urls(body)
    if not urls:
        return scope_id, None, 0, "no_links"

    original_name = get_media_original_filename(message)
    entries = channel1_parse_sections(body, original_name or "")
    if not entries:
        return scope_id, None, 0, "no_links"

    total_added = 0
    migrated = False
    touched_groups = []
    for raw_title, metadata, url in entries:
        metadata_text = f"{raw_title} {metadata} {original_name or ''}"
        languages = channel1_detect_languages(metadata_text)
        clean_title, _identity, _year, _season, is_series = channel1_identity_parts(raw_title)
        kind = "series" if is_series else "movie"

        # Resolve size before choosing the task: exactly 4.00GB stays in the normal group.
        size_gb = extract_size_gb(metadata_text)
        media_size = None
        for media_kind in ("document", "video", "audio"):
            media = getattr(message, media_kind, None)
            if media and getattr(media, "file_size", None):
                media_size = int(media.file_size) / (1024 ** 3)
                break
        if media_size is not None and len(entries) == 1:
            size_gb = media_size

        size_class = "4gbplus" if size_gb is not None and size_gb > 4 else "under4"
        base_group_key = channel1_group_key(raw_title, f"{metadata} {original_name or ''}")
        group_key = f"{base_group_key}|{size_class}"

        # One post per single language; all mixed-language releases share Multi Audio.
        if len(languages) == 1:
            title = f"{clean_title} {languages[0]}"
        elif len(languages) > 1:
            title = f"{clean_title} Multi Audio"
        else:
            title = f"{clean_title} Unknown Language"
        if size_class == "4gbplus":
            title = f"{title} ABOVE 4GB"

        # Merge buckets created by older versions, which included language in
        # the group key. Keep up-to-4GB and above-4GB collections separate as before.
        base_parts = base_group_key.split("|")
        for old_key, old_bucket in list(collections[scope_id].items()):
            if old_key == group_key:
                continue
            old_parts = str(old_key).split("|")
            if old_parts[:5] != base_parts[:5]:
                continue

            # Do not merge a different language class or size class.
            if len(old_parts) == 6 and old_parts[-1] in {"under4", "4gbplus"}:
                continue

            old_items = old_bucket.get("items", {})
            old_languages = old_bucket.get("languages") or channel1_detect_languages(old_bucket.get("title", ""))
            for old_item in old_items.values():
                old_size = old_item.get("size_gb")
                old_class = "4gbplus" if old_size is not None and old_size > 4 else "under4"
                old_key_new = f"{base_group_key}|{old_class}"
                migrated_title = clean_title + (" ABOVE 4GB" if old_class == "4gbplus" else "")
                migrated_bucket = collections[scope_id].setdefault(old_key_new, {
                    "title": migrated_title,
                    "items": {},
                    "kind": old_bucket.get("kind", kind),
                    "languages": [],
                    "size_class": old_class,
                })
                migrated_bucket.setdefault("items", {}).setdefault(old_item.get("url"), old_item)
                migrated_bucket["size_class"] = old_class
                for language in (old_item.get("languages") or old_languages):
                    if language not in migrated_bucket.setdefault("languages", []):
                        migrated_bucket["languages"].append(language)
                if old_key_new not in touched_groups:
                    touched_groups.append(old_key_new)

            # Remove the old summary/sticker so the canonical post can replace it.
            old_post_key = channel1_live_key(scope_id, old_key)
            old_post_id = live_posts.pop(old_post_key, None)
            old_sticker_id = live_posts.pop(old_post_key + ":sticker", None)
            if old_post_id:
                try:
                    bot.delete_message(message.chat.id, int(old_post_id))
                except Exception:
                    log.info("Could not remove migrated summary post %s", old_post_id)
            if old_sticker_id:
                canonical_sticker_key = channel1_live_key(scope_id, group_key) + ":sticker"
                if not live_posts.get(canonical_sticker_key):
                    live_posts[canonical_sticker_key] = old_sticker_id
                else:
                    try:
                        bot.delete_message(message.chat.id, int(old_sticker_id))
                    except Exception:
                        log.info("Could not remove duplicate migrated sticker %s", old_sticker_id)
            collections[scope_id].pop(old_key, None)
            migrated = True

        bucket = collections[scope_id].setdefault(group_key, {
            "title": title, "items": {}, "kind": kind, "languages": [],
            "size_class": size_class,
        })
        bucket.setdefault("languages", [])
        bucket["size_class"] = size_class
        for language in languages:
            if language not in bucket["languages"]:
                bucket["languages"].append(language)
        if not bucket.get("title"):
            bucket["title"] = title
        if kind == "series":
            bucket["kind"] = "series"

        quality = quality_rank(metadata_text)
        episode = channel1_episode_label(metadata_text)

        # A URL is unique across all task buckets in this channel.
        duplicate = any(url in other.get("items", {}) for other in collections[scope_id].values())
        if duplicate:
            if group_key not in touched_groups:
                touched_groups.append(group_key)
            continue

        bucket["items"][url] = {
            "url": url,
            "name": title,
            "quality": quality,
            "release_label": channel1_release_label(metadata_text, quality),
            "size_gb": size_gb,
            "episode": episode,
            "languages": languages,
            # Preserve the original release text so summary alerts can identify
            # CAM/TS/TC or DVD sources without guessing from resolution.
            "source_text": metadata_text,
        }
        total_added += 1
        if group_key not in touched_groups:
            touched_groups.append(group_key)

    if total_added or migrated:
        save_data()
    if not total_added and not migrated:
        # A previous attempt may have saved the links but timed out while sending
        # the Telegram summary. Keep the group keys so publishing can be retried.
        return scope_id, touched_groups, 0, "duplicate_only"
    return scope_id, touched_groups, total_added, "ok"


def publish_or_update_channel1_post(scope_id, chat_id, group_key):
    """Maintain one automatically updated summary post per movie/series."""
    bucket = collections[str(scope_id)].get(group_key)
    if not bucket:
        return None
    text = build_channel1_group_summary(bucket)
    post_key = channel1_live_key(scope_id, group_key)
    message_id = live_posts.get(post_key)
    keyboard = channel1_keyboard(scope_id, group_key, bucket)
    sticker_key = post_key + ":sticker"
    if message_id:
        try:
            bot.edit_message_text(
                text, chat_id, int(message_id), reply_markup=keyboard,
                disable_web_page_preview=True,
            )
            # Add the configured separator once, never on every edit/update.
            sticker_id = data.get("channel1_sticker_id")
            if sticker_id and not live_posts.get(sticker_key):
                try:
                    sticker_message = bot.send_sticker(chat_id, sticker_id)
                    live_posts[sticker_key] = sticker_message.message_id
                    save_data()
                except Exception:
                    log.exception("Could not send configured separator sticker")
            return int(message_id)
        except Exception as exc:
            if "message is not modified" in str(exc).casefold():
                log.debug("Channel 1 summary already up to date: chat=%s post=%s", chat_id, message_id)
                return int(message_id)
            # Replace only when Telegram confirms the old post is gone. If delete
            # fails for a permission/network reason, do not create a duplicate.
            log.warning(
                "Channel 1 summary edit failed for chat=%s post=%s; replacing it: %s",
                chat_id, message_id, exc,
            )
            deleted = False
            try:
                bot.delete_message(chat_id, int(message_id))
                deleted = True
            except Exception as delete_exc:
                error_text = str(delete_exc).casefold()
                # Telegram says the post is already absent: safe to replace it.
                deleted = any(token in error_text for token in (
                    "message to delete not found", "message_id_invalid",
                    "message to edit not found", "message not found",
                ))
                log.warning(
                    "Could not delete stale Channel 1 summary chat=%s post=%s: %s",
                    chat_id, message_id, delete_exc,
                )
            if not deleted:
                return None
            live_posts.pop(post_key, None)
            save_data()
    sent = bot.send_message(
        chat_id, text, reply_markup=keyboard, disable_web_page_preview=True,
    )
    live_posts[post_key] = sent.message_id
    sticker_id = data.get("channel1_sticker_id")
    # This also covers the replacement-post path after an edit failure: retain
    # the existing sticker instead of sending another one for the same group.
    if sticker_id and not live_posts.get(sticker_key):
        try:
            sticker_message = bot.send_sticker(chat_id, sticker_id)
            live_posts[sticker_key] = sticker_message.message_id
        except Exception:
            log.exception("Could not send configured separator sticker")
    save_data()
    return sent.message_id


def process_gofile_channel(message):
    """Aggregate links from any source channel into the admin-configured Channel 1."""
    body = message_body(message)
    if not extract_urls(body):
        return True
    try:
        destination_id = data.get("channel_ids", {}).get("gofile")
        if not destination_id:
            log.warning("Channel 1 destination is not configured; source ignored: %s", message.chat.id)
            return True
        destination_id = int(destination_id)
        # Keep one shared collection for all source channels, keyed to the
        # configured destination, so matching titles from different sources merge.
        scope_id, group_keys, added, status = add_channel1_message(message, destination_id)
        if status not in {"ok", "duplicate_only"} or not group_keys:
            return True
        published_ids = []
        for group_key in group_keys:
            published_id = publish_or_update_channel1_post(scope_id, destination_id, group_key)
            if not published_id:
                raise RuntimeError(f"Summary post was not confirmed for group {group_key}")
            published_ids.append(int(published_id))
            log.info(
                "Channel 1 cloud links processed: source=%s destination=%s title=%s added=%s",
                message.chat.id, destination_id,
                collections[scope_id][group_key].get("title"), added,
            )
        # Never delete a source post from another channel. Preserve the existing
        # optional cleanup only when source and destination are the same chat.
        is_media = any(getattr(message, kind, None) for kind in ("photo", "document", "video", "audio"))
        if (DELETE_SOURCE_AFTER_COLLECTION and is_media
                and int(message.chat.id) == destination_id
                and published_ids and int(message.message_id) not in published_ids):
            try:
                bot.delete_message(message.chat.id, message.message_id)
                log.info("Deleted processed source media: channel=%s message_id=%s", message.chat.id, message.message_id)
            except Exception:
                log.exception("Could not delete processed Channel 1 source media post")
        return True
    except Exception:
        log.exception("Channel 1 automatic cloud-link processing failed")
        return False


def enqueue_channel1_message(message):
    """Queue Channel 1 updates and ignore duplicate Telegram update IDs."""
    queue_id = (int(message.chat.id), int(message.message_id))
    with channel1_queue_lock:
        if queue_id in channel1_queued_ids:
            return False
        try:
            channel1_queue.put_nowait(message)
        except Exception:
            log.exception("Channel 1 queue is full; update was not accepted: %s", queue_id)
            return False
        channel1_queued_ids.add(queue_id)
    log.info("Channel 1 update queued: chat=%s message=%s pending=%s", *queue_id, channel1_queue.qsize())
    return True


def channel1_queue_worker():
    """Process Channel 1 source posts one at a time at a steady rate."""
    log.info("Channel 1 sequential queue worker started; delay=%.2fs", CHANNEL1_QUEUE_DELAY)
    while not shutdown_event.is_set() or not channel1_queue.empty():
        try:
            message = channel1_queue.get(timeout=1.0)
        except Empty:
            continue
        queue_id = (int(message.chat.id), int(message.message_id))
        try:
            processed = False
            for attempt in range(1, 4):
                try:
                    processed = process_gofile_channel(message)
                except Exception:
                    log.exception("Unhandled Channel 1 queue worker error: %s", queue_id)
                    processed = False
                if processed:
                    break
                if attempt < 3 and not shutdown_event.is_set():
                    wait_seconds = 2 * attempt
                    log.warning(
                        "Channel 1 processing failed; retrying attempt %s/3 in %ss: %s",
                        attempt + 1, wait_seconds, queue_id,
                    )
                    time.sleep(wait_seconds)
            if not processed:
                log.error("Channel 1 processing failed after 3 attempts: %s", queue_id)
        finally:
            with channel1_queue_lock:
                channel1_queued_ids.discard(queue_id)
            channel1_queue.task_done()
        # Small, steady pause avoids burst API calls and Telegram flood limits.
        if CHANNEL1_QUEUE_DELAY and (not shutdown_event.is_set()):
            time.sleep(CHANNEL1_QUEUE_DELAY)


def start_channel1_queue_worker():
    Thread(
        target=channel1_queue_worker, daemon=True,
        name="channel1-sequential-queue",
    ).start()


def get_leech_command():
    with data_lock:
        return str(data.get("leech_command", "/l1") or "/l1").strip()


def channel2_post_link(message):
    """Build a Telegram post URL for this exact Channel 2 file message."""
    chat = getattr(message, "chat", None)
    chat_id = str(getattr(chat, "id", "") or "")
    message_id = getattr(message, "message_id", None)
    if not message_id:
        return ""
    username = getattr(chat, "username", None)
    if username:
        return f"https://t.me/{username}/{message_id}"
    # Telegram private-channel links omit the -100 prefix from the channel ID.
    if chat_id.startswith("-100"):
        return f"https://t.me/c/{chat_id[4:]}/{message_id}"
    return ""


def format_channel2_caption(source, message=None, filename_override=None):
    """Return only the cleaned filename for the original media caption."""
    if filename_override:
        cleaned_filename = str(filename_override).strip()
    else:
        cleaned_filename = clean_release_caption(source)
    return cleaned_filename[:1024] if cleaned_filename else ""


def channel2_command_keyboard():
    """Shared controls for leech command, audio suffix, and language selection."""
    keyboard = InlineKeyboardMarkup(row_width=5)
    keyboard.add(*[
        InlineKeyboardButton(command, callback_data=f"leechcmd:{command}")
        for command in ("/l", "/l1", "/l2", "/l3", "/l4")
    ])
    keyboard.row(
        InlineKeyboardButton("audr", callback_data="leechsuffix:audr"),
        InlineKeyboardButton("audc", callback_data="leechsuffix:audc"),
    )
    languages = ("Tamil", "English", "Hindi", "Telugu", "Malayalam", "Kannada")
    for start in range(0, len(languages), 3):
        keyboard.row(*[
            InlineKeyboardButton(lang, callback_data=f"leechlang:{lang}")
            for lang in languages[start:start + 3]
        ])
    return keyboard


def update_leech_filename(text, *, language=None, suffix=None):
    """Update only the filename portion of a generated /l command."""
    match = re.match(r"^(\/l[1-4]?\s+https?://\S+\s+-n\s+)(.*)$", text, re.I | re.S)
    if not match:
        return text
    prefix, filename = match.groups()

    if language:
        # Replace a mixed-language bracket or an already-selected standalone language.
        bracket_pattern = re.compile(r"\[(?:Tam|Tamil|Tel|Telugu|Hin|Hindi|Eng|English|Mal|Malayalam|Kan|Kannada)(?:\s*\+\s*(?:Tam|Tamil|Tel|Telugu|Hin|Hindi|Eng|English|Mal|Malayalam|Kan|Kannada))*\]", re.I)
        if bracket_pattern.search(filename):
            filename = bracket_pattern.sub(language, filename, count=1)
        else:
            standalone = re.compile(
                r"(?i)(\s-\s)(Tamil|English|Hindi|Telugu|Malayalam|Kannada)(\s-\s)"
            )
            if standalone.search(filename):
                filename = standalone.sub(lambda m: m.group(1) + language + m.group(3), filename, count=1)

    if suffix:
        # Leech-compatible suffix: one space before the hyphen, none after it.
        # Replace a previously selected audr/audc suffix instead of stacking it.
        filename = re.sub(r"(?i)\s+-aud[rc](?=\.[^.\s]+$)", "", filename)
        ext_match = re.search(r"(?i)(\.[^.\s]+)$", filename)
        if ext_match:
            filename = filename[:ext_match.start()].rstrip() + f" -{suffix}" + filename[ext_match.start():]
        else:
            filename = filename.rstrip() + f" -{suffix}"
    return prefix + filename


def apply_channel2_text_update(call, action, value):
    key = (int(call.message.chat.id), int(call.message.message_id))
    with channel2_batch_lock:
        target_ids = list(channel2_control_targets.get(key, []))
    if not target_ids:
        bot.answer_callback_query(call.id, "இந்த Button-க்கு File messages கிடைக்கவில்லை.", show_alert=True)
        return
    changed = 0
    for target_id in target_ids:
        target_key = (int(call.message.chat.id), int(target_id))
        with channel2_batch_lock:
            original_text = channel2_command_texts.get(target_key, "")
        if not original_text:
            continue
        if action == "language":
            updated = update_leech_filename(original_text, language=value)
        else:
            updated = update_leech_filename(original_text, suffix=value)
        if updated == original_text:
            continue
        try:
            bot.edit_message_text(
                updated, chat_id=call.message.chat.id, message_id=target_id,
                disable_web_page_preview=True,
            )
            with channel2_batch_lock:
                channel2_command_texts[target_key] = updated
            changed += 1
        except Exception:
            log.exception("Could not update Channel 2 %s for command message %s", action, target_id)
    bot.answer_callback_query(call.id, f"{changed} file(s) updated: {value}")


def flush_channel2_batch(chat_id):
    """Send one shared command selector for individually published file commands."""
    with channel2_batch_lock:
        batch = channel2_pending_batches.pop(int(chat_id), None)
    if not batch:
        return
    message_ids = batch.get("message_ids", [])
    if not message_ids:
        return
    try:
        control = bot.send_message(
            int(chat_id),
            "File Rename Auto Process: Select command for all files above 👇",
            reply_markup=channel2_command_keyboard(),
            disable_web_page_preview=True,
        )
        with channel2_batch_lock:
            channel2_control_targets[(int(chat_id), int(control.message_id))] = list(message_ids)
        log.info("Published one shared Channel 2 command selector for %s file(s)", len(message_ids))
    except Exception:
        log.exception("Could not publish shared Channel 2 command selector in channel %s", chat_id)


def queue_channel2_command(chat_id, command_message_id):
    """Collect only message IDs for one shared selector; file commands stay separate."""
    chat_id = int(chat_id)
    with channel2_batch_lock:
        old = channel2_pending_batches.get(chat_id)
        if old and old.get("timer"):
            old["timer"].cancel()
        if not old:
            old = {"message_ids": [], "timer": None}
            channel2_pending_batches[chat_id] = old
        old["message_ids"].append(int(command_message_id))
        timer = Timer(CHANNEL2_BATCH_WAIT_SECONDS, flush_channel2_batch, args=(chat_id,))
        timer.daemon = True
        old["timer"] = timer
        timer.start()


def process_caption_channel(message):
    """Clean each file caption and publish one separate Leech command per file."""
    if not any(getattr(message, kind, None) for kind in ("document", "video", "audio")):
        return
    caption = (getattr(message, "caption", None) or "").strip()
    original_filename = get_media_original_filename(message)

    if caption:
        source = caption
        caption_has_extension = bool(
            re.search(r"(?i)\.(?:mkv|mp4|avi|mov|wmv|m4v)\b", caption)
        )
        if not caption_has_extension and original_filename:
            extension_match = re.search(
                r"(?i)(\.(?:mkv|mp4|avi|mov|wmv|m4v))\s*$",
                original_filename.strip(),
            )
            if extension_match:
                source = source.rstrip() + extension_match.group(1).lower()
    else:
        source = original_filename

    formatted = format_channel2_caption(source, message=message)
    if not formatted:
        return

    try:
        if formatted != caption:
            bot.edit_message_caption(
                chat_id=message.chat.id, message_id=message.message_id,
                caption=formatted,
            )
        log.info("Standardized movie/series caption in channel %s", message.chat.id)
    except Exception:
        log.exception("Could not update formatted caption in channel %s", message.chat.id)
        return

    leech_command = get_leech_command()
    post_link = channel2_post_link(message)
    if not post_link:
        log.warning("Cannot create Channel 2 Leech link: missing chat/message id")
        return
    command_text = f"{leech_command} {post_link} -n {formatted}"
    try:
        sent = bot.send_message(
            message.chat.id,
            command_text,
            disable_web_page_preview=True,
        )
        with channel2_batch_lock:
            channel2_command_texts[(int(message.chat.id), int(sent.message_id))] = command_text
        queue_channel2_command(message.chat.id, sent.message_id)
        log.info("Published individual Channel 2 Leech command for message %s", message.message_id)
    except Exception:
        log.exception("Could not publish individual Channel 2 Leech command in channel %s", message.chat.id)

def process_hidden_name_channel(message):
    """If Telegram has no filename, try embedded metadata and add it to caption."""
    if not getattr(message, "video", None):
        return
    existing_filename = get_media_original_filename(message)
    if existing_filename:
        log.info("Video already has filename metadata; leaving channel post unchanged")
        return
    hidden_name = extract_hidden_video_title(message)
    if not hidden_name:
        log.info("No embedded original filename/title found for video in channel %s", message.chat.id)
        return
    caption = (getattr(message, "caption", None) or "").strip()
    if hidden_name.casefold() in caption.casefold():
        return
    updated = (caption + "\n" + hidden_name).strip() if caption else hidden_name
    try:
        bot.edit_message_caption(chat_id=message.chat.id, message_id=message.message_id, caption=updated[:1024])
        log.info("Embedded filename added to caption in channel %s", message.chat.id)
    except Exception:
        log.exception("Could not add embedded filename to caption")

# ---------------------------------------------------------------------------
# Channel 4: MEGA bypass message -> clean MEGA link + real size
# ---------------------------------------------------------------------------
MEGA_URL_RE = re.compile(r"https?://(?:www\.)?mega\.nz/(?:folder|file)/[^\s<>]+", re.I)


def mega_extract_bypassed_link(body):
    """Only accept the URL on/after the Bypassed label, never Original URLs."""
    text = body or ""
    match = re.search(r"(?im)^\s*(?:▸\s*)?Bypassed\s*➙\s*(https?://[^\s<>]+)", text)
    if match:
        url = match.group(1).rstrip(".,!?;:)")
        return url if MEGA_URL_RE.fullmatch(url) else None
    # Some source variants put the Bypassed label and URL on separate lines.
    match = re.search(r"(?is)\bBypassed\b.{0,100}?(https?://(?:www\.)?mega\.nz/(?:folder|file)/[^\s<>]+)", text)
    return match.group(1).rstrip(".,!?;:)") if match else None


def mega_api_call(payload, public_folder_handle=None):
    """Call MEGA API; public-folder requests must route with n=HANDLE in URL."""
    import secrets
    api_url = (
        f"https://g.api.mega.co.nz/cs?id={int(time.time() * 1000)}"
        f"{secrets.randbelow(900000) + 100000}"
    )
    if public_folder_handle:
        api_url += "&n=" + public_folder_handle
    request = Request(
        api_url,
        data=json.dumps([payload]).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "User-Agent": "Mozilla/5.0",
            "Accept": "application/json",
        },
        method="POST",
    )
    with urlopen(request, timeout=30) as response:
        raw = response.read().decode("utf-8")
    result = json.loads(raw)
    if isinstance(result, list) and result:
        result = result[0]
    if isinstance(result, int) and result < 0:
        raise RuntimeError(f"MEGA API error {result}")
    return result


def mega_get_size(url):
    """Return (bytes, kind); folder size is the sum of all file nodes returned by MEGA."""
    parsed = urlparse(url)
    path_parts = [part for part in parsed.path.split("/") if part]
    if len(path_parts) < 2 or path_parts[0] not in {"folder", "file"}:
        raise ValueError("Unsupported MEGA URL")
    kind, handle = path_parts[0], path_parts[1]
    if kind == "file":
        result = mega_api_call({"a": "g", "p": handle})
        if isinstance(result, dict) and result.get("s") is not None:
            return int(result["s"]), "File"
        raise ValueError("MEGA did not return file size")

    # MEGA expects the public folder handle as the URL query parameter `n`;
    # putting it inside the JSON action payload can return an API error.
    result = mega_api_call({"a": "f", "c": 1, "r": 1, "ca": 1}, public_folder_handle=handle)
    if not isinstance(result, dict) or not isinstance(result.get("f"), list):
        raise ValueError("MEGA folder listing unavailable")
    total = sum(int(node.get("s", 0) or 0) for node in result["f"] if isinstance(node, dict) and node.get("t") == 0)
    if total <= 0:
        # Empty folders are valid; a zero-size result is still a known size.
        if any(isinstance(node, dict) and node.get("t") == 0 for node in result["f"]):
            return 0, "Folder"
    return total, "Folder"


def format_bytes(size):
    value = float(size)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if value < 1024 or unit == "TB":
            return f"{value:.2f} {unit}" if unit != "B" else f"{int(value)} B"
        value /= 1024


def process_mega_size_channel(message):
    body = message_body(message)
    link = mega_extract_bypassed_link(body)
    if not link:
        return False

    normalized_link = link.strip().rstrip("/")
    with mega_link_lock:
        with data_lock:
            processed = data.setdefault("mega_processed_links", [])
            duplicate = normalized_link in processed
        if not duplicate and normalized_link not in mega_links_in_progress:
            mega_links_in_progress.add(normalized_link)
        else:
            duplicate = True
    if duplicate:
        log.info("Channel 4 duplicate/in-progress MEGA link skipped: %s", normalized_link)
        try:
            bot.delete_message(message.chat.id, message.message_id)
        except Exception:
            log.exception("Could not delete duplicate MEGA source message")
        return True

    try:
        size_bytes, kind = mega_get_size(link)
        size_text = format_bytes(size_bytes)
        output = f"📁 MEGA {kind}\n\nFile Size : {size_text}\n\n🔗 MEGA Link :\n{link}"
    except Exception as exc:
        error_text = str(exc)
        invalid = (
            "MEGA API error" in error_text
            or "did not return file size" in error_text
            or "folder listing unavailable" in error_text
            or "Unsupported MEGA URL" in error_text
        )
        if not invalid:
            with mega_link_lock:
                mega_links_in_progress.discard(normalized_link)
            log.warning("Temporary MEGA lookup failure for %s: %s", link, exc)
            return False

        log.warning("Invalid/unavailable MEGA link: %s (%s)", link, exc)
        alert = f"⚠️ INVALID MEGA LINK\n\nThis MEGA link is not opening or is unavailable.\n\n{link}"
        try:
            bot.send_message(message.chat.id, alert, disable_web_page_preview=True)
        except Exception:
            with mega_link_lock:
                mega_links_in_progress.discard(normalized_link)
            log.exception("Could not send invalid MEGA link alert")
            return False
        with data_lock:
            history = data.setdefault("mega_processed_links", [])
            if normalized_link not in history:
                history.append(normalized_link)
                data["mega_processed_links"] = history[-20000:]
                save_data()
        with mega_link_lock:
            mega_links_in_progress.discard(normalized_link)
        try:
            bot.delete_message(message.chat.id, message.message_id)
            log.info("Deleted invalid MEGA source message: %s", message.message_id)
        except Exception:
            log.exception("Could not delete invalid MEGA source message")
        return True

    sent = bot.send_message(message.chat.id, output, disable_web_page_preview=True)
    with data_lock:
        history = data.setdefault("mega_processed_links", [])
        if normalized_link not in history:
            history.append(normalized_link)
            data["mega_processed_links"] = history[-20000:]
            save_data()
    with mega_link_lock:
        mega_links_in_progress.discard(normalized_link)
    try:
        bot.delete_message(message.chat.id, message.message_id)
        log.info(
            "Channel 4 source deleted after conversion: chat=%s source=%s replacement=%s",
            message.chat.id, message.message_id, sent.message_id,
        )
    except Exception as exc:
        log.warning(
            "Channel 4 converted, but source deletion failed: chat=%s message=%s error=%s",
            message.chat.id, message.message_id, exc,
        )
    log.info("Channel 4 MEGA link converted: chat=%s message=%s", message.chat.id, message.message_id)
    return True

# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------
@bot.message_handler(commands=["start", "help"])
def start(message):
    bot.reply_to(
        message,
        "👋 Filename Cleaner & Gofile Auto Collection Bot\n\n"
        "• Filename text அனுப்பினால் clean செய்து தரும்.\n"
        "• /caption — Reply செய்த Channel media caption-ஐ clean செய்யவும்.\n"
        "• /setleechcommand /l4 — Channel 2 ஒவ்வொரு File-க்கும் Telegram post link + -n cleaned filename உடன் Leech command உருவாக்கும்.\n"
        "• Bulk Caption Clean — Configured Channel-ல் பல Files/Album வந்தால் தானாக clean ஆகும்.\n"
        "• /links — collected URLs\n"
        "• /clear — உங்கள் collection clear\n"
        "• Channel 1: Movie / Web Series Cloud Links auto collect + group செய்யும்.\n"
        "• Channel 2: Movie / Web Series caption format செய்யும்.\n"
        "• Channel 3: Video-வில் filename இல்லையெனில் embedded title கண்டுபிடித்து caption-ல் சேர்க்க முயலும்.\n"
        "• Channel 4: Bypassed MEGA link-ஐ File Size + MEGA Link ஆக மாற்றும்.\n\n"
        "Admin commands (private chat): /status — நான்கு Channel Bot Working Status; /channels, /setchannel1 ID, /setchannel2 ID, /setchannel3 ID, /setchannel4 ID\n"
        "• /words அல்லது /viewwords — Remove Words பார்க்க; /addword WORD — சேர்க்க; /delword WORD — நீக்க; /clearwords — அனைத்தையும் clear\n"
        "• /setbackupchannel ID — Settings மட்டும் backup/restore; /backupsettings — manual backup\n"
        "• /setsticker — Movie Posts நடுவில் வரும் Sticker-ஐ அமைக்கவும்.\n"
        "• /setdelete 5 — Copy Link message-ஐ 5 minutes-ல் auto delete செய்யவும்; /setdelete 0 = OFF.",
    )

@bot.message_handler(commands=["setsticker"])
def set_channel1_sticker(message):
    if not private_admin_only(message):
        return
    pending_sticker_setup.add(message.from_user.id)
    bot.reply_to(message, "🎨 இப்போது விரும்பும் Telegram Sticker-ஐ அனுப்புங்கள். அது Movie / Web Series Posts நடுவில் வரும்.")


@bot.message_handler(commands=["setleechcommand"])
def set_leech_command(message):
    if not private_admin_only(message):
        return
    raw = (message.text or "").partition(" ")[2].strip()
    if not raw:
        bot.reply_to(
            message,
            "Leech command set செய்யவும். உதா: /setleechcommand /l4\n"
            "கிடைக்கும் command: /l, /l1, /l2, /l3, /l4\n"
            "OFF செய்ய: /setleechcommand off",
        )
        return
    if raw.casefold() in {"off", "none", "0", "disable"}:
        value = ""
    else:
        raw = raw.split()[0].strip()
        if not re.fullmatch(r"/?l[1-4]?", raw, re.I):
            bot.reply_to(message, "❌ /l, /l1, /l2, /l3 அல்லது /l4 மட்டும் set செய்யவும். உதா: /setleechcommand /l4")
            return
        value = raw if raw.startswith("/") else "/" + raw
    with data_lock:
        data["leech_command"] = value
        save_data()
    bot.reply_to(message, "✅ Leech command: " + (value if value else "OFF") + "\nஇனி Channel 2-ல் 10 விநாடி இடைவெளியில் வரும் Files ஒரே Leech message-ல் தனித்தனி filename-களுடன் வரும்; கீழே உள்ள buttons மூலம் command மாற்றலாம்.")
    try:
        backup_settings_to_channel()
    except Exception:
        log.exception("Backup after leech command update failed")


@bot.message_handler(commands=["caption", "rename"])
def rename_reply(message):
    """Edit caption only; never re-upload or rename the underlying file."""
    target = getattr(message, "reply_to_message", None)
    if not target:
        bot.reply_to(message, "Caption மாற்ற வேண்டிய Channel File message-க்கு Reply செய்து /caption கொடுங்கள்.")
        return
    if not getattr(target, "caption", None):
        bot.reply_to(message, "இந்த File-ல் Caption இல்லை. Caption உள்ள Media-க்கு மட்டும் edit செய்ய முடியும்.")
        return
    cleaned = clean_caption_text(target.caption)
    if not cleaned or cleaned == target.caption:
        bot.reply_to(message, "ℹ️ Caption-ல் மாற்றம் தேவையில்லை.")
        return
    try:
        bot.edit_message_caption(
            chat_id=target.chat.id,
            message_id=target.message_id,
            caption=cleaned,
        )
        bot.reply_to(message, "✅ Caption மட்டும் மாற்றப்பட்டது. Original File / Filename மாற்றப்படவில்லை.")
    except Exception as exc:
        log.exception("Caption edit failed")
        bot.reply_to(
            message,
            "❌ Telegram இந்த Message-ன் Caption-ஐ Edit செய்ய அனுமதிக்கவில்லை.\n"
            "Channel-ல் Bot-க்கு Edit Messages permission இருக்க வேண்டும்; Bot-ஆல் edit செய்யக்கூடிய message ஆகவும் இருக்க வேண்டும்.\n"
            f"Details: {exc}",
        )

@bot.message_handler(commands=["words", "viewwords", "viewremovewords", "removewords"])
def show_words(message):
    if not private_admin_only(message):
        return
    words = custom_words()
    bot.reply_to(message, "🧹 Custom Remove Words:\n" + ("\n".join(f"• {w}" for w in words) if words else "எதுவும் சேர்க்கப்படவில்லை."))

@bot.message_handler(commands=["addword"])
def add_word(message):
    if not private_admin_only(message):
        return
    word = (message.text or "").partition(" ")[2].strip()
    if not word:
        bot.reply_to(message, "பயன்பாடு: /addword unwantedword")
        return
    if len(word) > 80 or "\n" in word:
        bot.reply_to(message, "ஒரு வார்த்தை அல்லது குறுகிய phrase மட்டும் கொடுக்கவும் (அதிகபட்சம் 80 எழுத்துகள்).")
        return
    with data_lock:
        words = data.setdefault("custom_remove_words", [])
        if any(str(item).casefold() == word.casefold() for item in words):
            bot.reply_to(message, "இந்த word ஏற்கனவே உள்ளது.")
            return
        words.append(word)
        save_data()
    bot.reply_to(message, f"✅ '{word}' சேர்க்கப்பட்டது.")
    try:
        backup_settings_to_channel()
    except Exception:
        log.exception("Backup after addword failed")

@bot.message_handler(commands=["delword", "removeword"])
def delete_word(message):
    if not private_admin_only(message):
        return
    word = (message.text or "").partition(" ")[2].strip()
    if not word:
        bot.reply_to(message, "பயன்பாடு: /delword unwantedword")
        return
    with data_lock:
        words = data.setdefault("custom_remove_words", [])
        remaining = [item for item in words if str(item).casefold() != word.casefold()]
        if len(remaining) == len(words):
            bot.reply_to(message, "அந்த word பட்டியலில் இல்லை.")
            return
        data["custom_remove_words"] = remaining
        save_data()
    bot.reply_to(message, f"✅ '{word}' நீக்கப்பட்டது.")
    try:
        backup_settings_to_channel()
    except Exception:
        log.exception("Backup after delword failed")

@bot.message_handler(commands=["clearwords"])
def clear_words(message):
    if not private_admin_only(message):
        return
    with data_lock:
        data["custom_remove_words"] = []
        save_data()
    bot.reply_to(message, "✅ Custom Remove Words மட்டும் clear செய்யப்பட்டது.")
    try:
        backup_settings_to_channel()
    except Exception:
        log.exception("Backup after clearwords failed")

@bot.message_handler(commands=["setbackupchannel"])
def set_backup_channel(message):
    if not private_admin_only(message):
        return
    raw = (message.text or "").partition(" ")[2].strip()
    if not re.fullmatch(r"-100\d{6,}", raw):
        bot.reply_to(message, "பயன்பாடு: /setbackupchannel -1001234567890")
        return
    channel_id = int(raw)
    try:
        chat = bot.get_chat(channel_id)
        member = bot.get_chat_member(channel_id, bot.get_me().id)
        if getattr(chat, "type", None) != "channel" or getattr(member, "status", None) != "administrator":
            bot.reply_to(message, "❌ Backup Channel-ல் Bot-ஐ Admin ஆக add செய்யுங்கள்.")
            return
        if getattr(member, "can_post_messages", True) is False:
            bot.reply_to(message, "❌ Bot-க்கு Post Messages permission தேவை.")
            return
        with data_lock:
            data["backup_channel_id"] = channel_id
            save_data()
        bot.reply_to(message, "✅ Backup Channel அமைக்கப்பட்டது. இப்போது Settings மட்டும் backup செய்கிறேன்...")
        backup_settings_to_channel(message.chat.id)
    except Exception as exc:
        log.exception("Backup channel setup failed")
        bot.reply_to(message, f"❌ Backup Channel சரிபார்க்க முடியவில்லை: {exc}")


@bot.message_handler(commands=["backupsettings"])
def manual_settings_backup(message):
    if not private_admin_only(message):
        return
    try:
        if backup_settings_to_channel():
            bot.reply_to(message, "✅ Settings backup வெற்றிகரமாகச் சேமிக்கப்பட்டது.")
        else:
            bot.reply_to(message, "முதலில் /setbackupchannel ID அமைக்கவும்.")
    except Exception as exc:
        log.exception("Manual settings backup failed")
        bot.reply_to(message, f"❌ Backup தோல்வி: {exc}")


@bot.message_handler(commands=["channels"])
def show_channels(message):
    if not private_admin_only(message):
        return
    ids = data.get("channel_ids", {})
    lines = ["⚙️ நான்கு Channel Settings:"]
    for number, key in CHANNEL_KEYS.items():
        lines.append(f"{number}. {CHANNEL_LABELS[key]}: {ids.get(key)}")
    lines.append("\nChange செய்ய: /setchannel1 ID முதல் /setchannel4 ID வரை பயன்படுத்தவும்.")
    bot.reply_to(message, "\n".join(lines))



@bot.message_handler(commands=["status"])
def show_bot_working_status(message):
    """Report recent Bot Live heartbeat delivery for all four configured channels."""
    if not private_admin_only(message):
        return

    now = time.time()
    lines = ["💚 MY CINI SPOT — BOT WORKING STATUS", "━━━━━━━━━━━━━━━━━━"]
    with data_lock:
        ids = dict(data.get("channel_ids", {}))
        last_sent = dict(data.get("bot_status_last_sent", {}))

    for number, key in CHANNEL_KEYS.items():
        channel_id = ids.get(key)
        if not channel_id:
            lines.append(f"⚪ Channel {number}: Not configured")
            continue
        status_key = f"channel:{int(channel_id)}"
        sent_at = last_sent.get(status_key)
        if sent_at:
            try:
                age = max(0, int(now - float(sent_at)))
                state = "🟢 Working" if age <= 30 * 60 else "⚠️ Heartbeat overdue"
                local_time = time.strftime(
                    "%d-%m-%Y %I:%M:%S %p", time.gmtime(float(sent_at) + 19800)
                ) + " IST"
                lines.append(
                    f"Channel {number}: {state}\n"
                    f"   Last Bot Live: {local_time}\n"
                    f"   ID: {channel_id}"
                )
            except (TypeError, ValueError, OverflowError):
                lines.append(f"⚠️ Channel {number}: Status data invalid\n   ID: {channel_id}")
        else:
            lines.append(f"⏳ Channel {number}: First heartbeat pending\n   ID: {channel_id}")

    lines.extend([
        "━━━━━━━━━━━━━━━━━━",
        "⏱️ Bot Live message: ஒவ்வொரு 15 நிமிடத்திற்கும்",
        "ℹ️ Working = அந்த Channel-க்கு சமீபத்தில் Bot Live message வெற்றிகரமாக அனுப்பப்பட்டது."
    ])
    bot.reply_to(message, "\n".join(lines))



def set_channel_from_command(message, number):
    if not private_admin_only(message):
        return

    # Robustly accept one command or multiple /setchannel commands pasted
    # in the same Telegram message. Whitespace may include CRLF/newlines.
    raw_text = (getattr(message, "text", None) or getattr(message, "caption", None) or "").strip()
    parsed = []
    command_pattern = re.compile(
        r"(?i)/setchannel([1-4])(?:@[A-Za-z0-9_]+)?[\s:=]+(-100[0-9]{6,})"
    )
    for match in command_pattern.finditer(raw_text):
        parsed.append((match.group(1), match.group(2)))

    if not parsed:
        bot.reply_to(
            message,
            "❌ Command format புரியவில்லை. இப்படி அனுப்பவும்:\n"
            "/setchannel1 -1003701760731\n"
            "/setchannel2 -1003809972498\n"
            "/setchannel3 -1003759240217\n"
            "/setchannel4 -1006084700460"
        )
        return

    # Reject duplicate channel commands in the same message instead of
    # silently applying an ambiguous value.
    seen_numbers = set()
    for channel_number, _raw_id in parsed:
        if channel_number in seen_numbers:
            bot.reply_to(message, f"❌ Channel {channel_number} command ஒன்றுக்கு மேல் உள்ளது. ஒரே command மட்டும் அனுப்பவும்.")
            return
        seen_numbers.add(channel_number)

    results = []
    for channel_number, raw_id in parsed:
        channel_id = int(raw_id)
        key = CHANNEL_KEYS[channel_number]
        try:
            chat = bot.get_chat(channel_id)
            if getattr(chat, "type", None) != "channel":
                results.append(f"❌ Channel {channel_number}: இந்த ID Telegram Channel அல்ல. ({channel_id})")
                continue
            member = bot.get_chat_member(channel_id, bot.get_me().id)
            if getattr(member, "status", None) != "administrator":
                results.append(f"❌ Channel {channel_number}: Bot Admin இல்லை. ({channel_id})")
                continue
            if getattr(member, "can_edit_messages", True) is False:
                results.append(f"❌ Channel {channel_number}: Edit Messages permission இல்லை. ({channel_id})")
                continue
            if key == "gofile" and getattr(member, "can_delete_messages", True) is False:
                results.append(f"❌ Channel {channel_number}: Delete Messages permission இல்லை. ({channel_id})")
                continue
            with data_lock:
                data.setdefault("channel_ids", {})[key] = channel_id
                save_data()
            results.append(f"✅ Channel {channel_number} – {CHANNEL_LABELS[key]} Set ஆனது\n{getattr(chat, 'title', 'Channel')}\n{channel_id}")
        except Exception as exc:
            log.exception("Channel %s ID update failed", channel_number)
            results.append(f"❌ Channel {channel_number} சரிபார்க்க முடியவில்லை: {exc}")

    bot.reply_to(message, "\n\n".join(results))
    if any(line.startswith("✅") for line in results):
        try:
            backup_settings_to_channel()
        except Exception:
            log.exception("Backup after channel update failed")


@bot.message_handler(commands=["setchannel1"])
def set_channel1(message):
    set_channel_from_command(message, "1")


@bot.message_handler(commands=["setchannel2"])
def set_channel2(message):
    set_channel_from_command(message, "2")


@bot.message_handler(commands=["setchannel3"])
def set_channel3(message):
    set_channel_from_command(message, "3")


@bot.message_handler(commands=["setchannel4"])
def set_channel4(message):
    set_channel_from_command(message, "4")


@bot.message_handler(commands=["addchannel"])
def add_channel_legacy(message):
    if private_admin_only(message):
        bot.reply_to(message, "இப்போது தனித்தனி Channel மாற்றம் செய்யலாம்:\n/setchannel1 ID\n/setchannel2 ID\n/setchannel3 ID\n/channels")


@bot.message_handler(commands=["removechannel"])
def remove_channel_legacy(message):
    if not private_admin_only(message):
        return
    bot.reply_to(message, "ஒரு Channel மட்டும் மாற்ற வேண்டுமெனில் அதற்கான /setchannel1, /setchannel2 அல்லது /setchannel3 command-ல் புதிய ID கொடுங்கள். தற்போதைய மூன்று ID-களும் மாற்றமின்றி உள்ளன.")

@bot.message_handler(commands=["done"])
def done(message):
    # Backward-compatible legacy command; live collection does not require it.
    scope_id = message_scope(message)
    bot.send_message(
        message.chat.id, build_live_summary(scope_id),
        reply_markup=live_keyboard(scope_id),
        disable_web_page_preview=True,
    )

@bot.message_handler(commands=["links"])
def links(message):
    items = all_items(message_scope(message))
    if not items:
        bot.reply_to(message, "இன்னும் links இல்லை.")
        return
    text = "\n".join(item["url"] for item in items)
    for offset in range(0, len(text), MAX_TELEGRAM_TEXT):
        bot.send_message(message.chat.id, text[offset:offset + MAX_TELEGRAM_TEXT], disable_web_page_preview=True)

@bot.message_handler(commands=["clear"])
def clear(message):
    scope_id = message_scope(message)
    collections.pop(str(scope_id), None)
    live_posts.pop(str(scope_id), None)
    save_data()
    bot.reply_to(message, "Collection clear செய்யப்பட்டது.")

def send_temporary_link_message(chat_id, text):
    """Send a separate URL reply; ONLY this returned message is auto-deleted.

    The channel's original movie post and its Copy buttons are never passed to
    the delete function, so they remain available for future clicks.
    """
    sent = bot.send_message(chat_id, text, disable_web_page_preview=True)
    minutes = int(data.get("link_auto_delete_minutes", 0) or 0)
    if minutes > 0:
        message_id = sent.message_id  # capture only the newly sent URL message
        timer = Timer(
            minutes * 60,
            lambda cid=chat_id, mid=message_id: _delete_temporary_link_message(cid, mid),
        )
        timer.daemon = True
        timer.start()
    return sent


def _delete_temporary_link_message(chat_id, message_id):
    try:
        bot.delete_message(chat_id, message_id)
    except Exception as exc:
        log.info("Auto-delete link message failed (%s): %s", message_id, exc)


@bot.message_handler(commands=["setdelete"])
def set_link_auto_delete(message):
    if not private_admin_only(message):
        return
    raw = (message.text or "").partition(" ")[2].strip()
    if not raw:
        current = int(data.get("link_auto_delete_minutes", 0) or 0)
        bot.reply_to(message, f"தற்போதைய Link Auto Delete: {current} minutes\nஅமைக்க: /setdelete 5\nOff செய்ய: /setdelete 0")
        return
    if not raw.isdigit() or int(raw) > 1440:
        bot.reply_to(message, "0 முதல் 1440 வரை minutes கொடுக்கவும். உதா: /setdelete 5")
        return
    data["link_auto_delete_minutes"] = int(raw)
    save_data()
    bot.reply_to(message, "✅ Link message auto-delete: " + (f"{raw} minutes" if int(raw) else "OFF"))
    try:
        backup_settings_to_channel()
    except Exception:
        log.exception("Backup after auto-delete update failed")


@bot.callback_query_handler(func=lambda call: bool(call.data) and call.data.startswith("leechsuffix:"))
def channel2_leech_suffix_callback(call):
    try:
        suffix = call.data.split(":", 1)[1].lower()
        if suffix not in {"audr", "audc"}:
            bot.answer_callback_query(call.id, "Invalid suffix.")
            return
        apply_channel2_text_update(call, "suffix", suffix)
    except Exception as exc:
        log.exception("Channel 2 suffix button failed: %s", exc)
        try:
            bot.answer_callback_query(call.id, "Suffix மாற்ற முடியவில்லை.", show_alert=True)
        except Exception:
            pass


@bot.callback_query_handler(func=lambda call: bool(call.data) and call.data.startswith("leechlang:"))
def channel2_leech_language_callback(call):
    try:
        language = call.data.split(":", 1)[1]
        if language not in {"Tamil", "English", "Hindi", "Telugu", "Malayalam", "Kannada"}:
            bot.answer_callback_query(call.id, "Invalid language.")
            return
        apply_channel2_text_update(call, "language", language)
    except Exception as exc:
        log.exception("Channel 2 language button failed: %s", exc)
        try:
            bot.answer_callback_query(call.id, "Language மாற்ற முடியவில்லை.", show_alert=True)
        except Exception:
            pass


@bot.callback_query_handler(func=lambda call: bool(call.data) and call.data.startswith("leechcmd:"))
def channel2_leech_command_callback(call):
    try:
        command = call.data.split(":", 1)[1]
        if command not in {"/l", "/l1", "/l2", "/l3", "/l4"}:
            bot.answer_callback_query(call.id, "Invalid command.")
            return
        key = (int(call.message.chat.id), int(call.message.message_id))
        with channel2_batch_lock:
            target_ids = list(channel2_control_targets.get(key, []))
        if not target_ids:
            bot.answer_callback_query(call.id, "இந்த Button-க்கு File messages கிடைக்கவில்லை.", show_alert=True)
            return
        changed = 0
        for target_id in target_ids:
            target_key = (int(call.message.chat.id), int(target_id))
            with channel2_batch_lock:
                original_text = channel2_command_texts.get(target_key, "")
            if not original_text:
                continue
            updated = re.sub(r"^/l[1-4]? (?=https?://)", command + " ", original_text, count=1)
            try:
                bot.edit_message_text(
                    updated,
                    chat_id=call.message.chat.id,
                    message_id=target_id,
                    disable_web_page_preview=True,
                )
                with channel2_batch_lock:
                    channel2_command_texts[target_key] = updated
                changed += 1
            except Exception:
                log.exception("Could not update Channel 2 command message %s", target_id)
        bot.answer_callback_query(call.id, f"{changed} file command(s) updated to {command}.")
    except Exception as exc:
        log.exception("Channel 2 Leech command button failed: %s", exc)
        try:
            bot.answer_callback_query(call.id, "Command மாற்ற முடியவில்லை.", show_alert=True)
        except Exception:
            pass


@bot.callback_query_handler(func=lambda call: (
    call.data.startswith(("copy_all:", "copy_large:", "c1copy:", "c1one:", "c1large:", "c1langs:", "c1clear:"))
))
def copy_links_callback(call):
    try:
        parts = call.data.split(":")
        action = parts[0]
        if action in {"c1copy", "c1one", "c1large", "c1langs", "c1clear"}:
            scope_id = str(int(parts[1]))
            token = parts[2]
            group_key, bucket = find_channel1_group(scope_id, token)
            if not bucket:
                bot.answer_callback_query(call.id, "இந்த Movie Collection இல்லை.")
                return
            if action == "c1langs":
                languages = bucket.get("languages", [])
                if not languages:
                    # Backward compatibility: derive languages from saved filenames.
                    languages = sorted({
                        lang for item in bucket.get("items", {}).values()
                        for lang in channel1_detect_languages(item.get("name", ""))
                    })
                language_text = "🌐 Available Languages\n" + (" + ".join(languages) if languages else "Language details unavailable.")
                bot.answer_callback_query(call.id, "Language list அனுப்பப்பட்டது.")
                bot.send_message(call.message.chat.id, language_text)
                return
            if action == "c1clear":
                collections[scope_id].pop(group_key, None)
                post_key = channel1_live_key(scope_id, group_key)
                live_posts.pop(post_key, None)
                sticker_message_id = live_posts.pop(post_key + ":sticker", None)
                if sticker_message_id:
                    try:
                        bot.delete_message(call.message.chat.id, int(sticker_message_id))
                    except Exception:
                        pass
                save_data()
                try:
                    bot.delete_message(call.message.chat.id, call.message.message_id)
                except Exception:
                    pass
                bot.answer_callback_query(call.id, "இந்த Movie Collection clear செய்யப்பட்டது.")
                return
            items = sorted(bucket.get("items", {}).values(), key=channel1_item_sort_key)
            if action == "c1copy":
                # Cloud Link Updater filename blocks often do not include file
                # sizes. Unknown-size links must remain copyable from the normal
                # Copy All Links button; only known 4GB+ files are excluded.
                items = [
                    item for item in items
                    if item.get("size_gb") is None or item.get("size_gb") <= 4
                ]
            elif action == "c1large":
                items = [item for item in items if item.get("size_gb") is not None and item.get("size_gb") > 4]
            elif action == "c1one":
                import hashlib
                if len(parts) < 4:
                    bot.answer_callback_query(call.id, "Invalid file selection.")
                    return
                selected_token = parts[3]
                selected = next((item for item in items if hashlib.md5(item.get("url", "").encode("utf-8")).hexdigest()[:10] == selected_token), None)
                if not selected:
                    bot.answer_callback_query(call.id, "இந்த File கிடைக்கவில்லை.")
                    return
                items = [selected]
        else:
            scope_id = str(int(parts[1]))
            items = all_items(scope_id)
            if action == "copy_large":
                items = [item for item in items if item.get("size_gb") is not None and item["size_gb"] > 4]
    except (ValueError, IndexError, AttributeError):
        bot.answer_callback_query(call.id, "Invalid request.")
        return

    if not items:
        bot.answer_callback_query(call.id, "இந்தப் பகுதியில் links இல்லை அல்லது file size தெரியவில்லை.")
        return
    text = "\n".join(item["url"] for item in items)
    try:
        for offset in range(0, len(text), MAX_TELEGRAM_TEXT):
            # This creates a NEW URL message; the original post/button is untouched.
            send_temporary_link_message(
                call.message.chat.id, text[offset:offset + MAX_TELEGRAM_TEXT]
            )
        bot.answer_callback_query(call.id, "URL list அனுப்பப்பட்டது; long-press செய்து Copy செய்யுங்கள்.")
    except Exception as exc:
        log.exception("Copy links callback failed: %s", exc)
        try:
            bot.answer_callback_query(call.id, "Link அனுப்ப முடியவில்லை. Bot admin permission / Render Logs சரிபார்க்கவும்.", show_alert=True)
        except Exception:
            pass


# ---------------------------------------------------------------------------
# Incoming messages: admin setup, cleaner, and private-chat collection
# ---------------------------------------------------------------------------
@bot.message_handler(content_types=["text", "document", "video", "audio", "sticker"])
def handle_input(message):
    # Save the next sticker sent by an admin after /setsticker.
    if (
        message.content_type == "sticker"
        and getattr(message.chat, "type", None) == "private"
        and message.from_user
        and message.from_user.id in pending_sticker_setup
        and is_admin(message.from_user.id)
    ):
        pending_sticker_setup.discard(message.from_user.id)
        data["channel1_sticker_id"] = message.sticker.file_id
        save_data()
        bot.reply_to(message, "✅ Sticker Save செய்யப்பட்டது. இனி புதிய Movie / Web Series Post-களுக்குப் பிறகு இது வரும். Existing Post update ஆகும்போது மீண்டும் அனுப்பப்படாது.")
        try:
            backup_settings_to_channel()
        except Exception:
            log.exception("Backup after sticker update failed")
        return

    # Consume the next plain-text reply after an admin starts /addchannel.
    if (
        message.content_type == "text"
        and getattr(message.chat, "type", None) == "private"
        and message.from_user
        and message.from_user.id in pending_channel_setup
        and not (message.text or "").startswith("/")
    ):
        pending_channel_setup.discard(message.from_user.id)
        validate_and_save_channel(message)
        return

    if message.content_type == "text" and (message.text or "").startswith("/"):
        return

    # Group/supergroup posts may also be sources. They are collected into the
    # configured Channel 1 destination, never summarized back into the source group.
    if getattr(message.chat, "type", None) in {"group", "supergroup"}:
        destination_id = int(data.get("channel_ids", {}).get("gofile") or 0)
        if int(message.chat.id) != destination_id and extract_urls(message_body(message)):
            enqueue_channel1_message(message)
        return

    # Link collection in private bot chat remains available as in the original.
    body = message_body(message)
    if extract_urls(body):
        scope_id, added, status = add_message_to_collection(message)
        if status == "ok":
            bot.reply_to(message, f"✅ {added} புதிய link(s) collect ஆனது.")
            try:
                publish_or_update_live_post(scope_id, message.chat.id)
            except Exception:
                log.exception("Could not publish private-chat summary")
        return

    # Debug Telegram's Video metadata so we can verify whether Telegram
    # actually sends the original filename when the user uses "Send as Video".
    if getattr(message, "video", None):
        video = message.video
        log.info(
            "VIDEO DEBUG | file_name=%r | mime_type=%r | file_size=%r | duration=%r",
            getattr(video, "file_name", None),
            getattr(video, "mime_type", None),
            getattr(video, "file_size", None),
            getattr(video, "duration", None),
        )

    original = get_media_original_filename(message)
    raw = original if original else (message.text or "")
    if raw.strip() and message.content_type == "text":
        bot.reply_to(message, clean_filename(raw))

@bot.channel_post_handler(content_types=["text", "photo", "document", "video", "audio"])
def handle_private_channel_post(message):
    """Read source posts from channels where the bot is admin; publish only to configured targets."""
    chat_id = int(message.chat.id)
    ids = data.get("channel_ids", {})
    gofile_destination = int(ids.get("gofile") or 0)
    caption_destination = int(ids.get("caption") or 0)
    hidden_destination = int(ids.get("hidden_name") or 0)
    mega_destination = int(ids.get("mega_size") or 0)

    # Channel 4: convert only Bypassed MEGA URLs and publish the clean result
    # back into the same configured channel. The clean output has no Bypassed
    # label, so it will not be processed again.
    if mega_destination and chat_id == mega_destination:
        process_mega_size_channel(message)
        return

    # Channel 1 is both the GoFile source and the summary destination.
    # Process URL posts from Channel 1 instead of ignoring the whole channel.
    if gofile_destination and chat_id == gofile_destination:
        if extract_urls(message_body(message)):
            enqueue_channel1_message(message)
        return
    if caption_destination and chat_id == caption_destination:
        process_caption_channel(message)
        return
    if hidden_destination and chat_id == hidden_destination:
        process_hidden_name_channel(message)
        return

    # Any other channel where this bot is an administrator can act as a source.
    if extract_urls(message_body(message)):
        enqueue_channel1_message(message)
        return

    # Keep the legacy cleaner behavior for its explicitly configured legacy channel.
    legacy = data.get("channel_id")
    if not legacy or chat_id != int(legacy):
        return
    body = message_body(message)
    if getattr(message, "caption", None) and any(
        getattr(message, kind, None) for kind in ("photo", "document", "video", "audio")
    ):
        cleaned_caption = clean_caption_text(message.caption)
        if cleaned_caption and cleaned_caption != message.caption:
            try:
                bot.edit_message_caption(chat_id=message.chat.id, message_id=message.message_id, caption=cleaned_caption)
            except Exception:
                log.exception("Could not edit legacy channel caption")


# ---------------------------------------------------------------------------
# Render health endpoint
# ---------------------------------------------------------------------------
class HealthHandler(BaseHTTPRequestHandler):
    def _send_health_response(self, include_body=True):
        # UptimeRobot's free HTTP monitor may use HEAD. Return the same status
        # and headers as GET, but never write a response body for HEAD.
        if self.path not in ("/", "/health"):
            body = b"Not Found"
            self.send_response(404)
        else:
            body = b"OK - MY CINI SPOT 4-Channel Processor is running"
            self.send_response(200)

        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        if include_body:
            self.wfile.write(body)

    def do_GET(self):
        self._send_health_response(include_body=True)

    def do_HEAD(self):
        self._send_health_response(include_body=False)

    def log_message(self, fmt, *args):
        return

def start_render_web_server():
    port = int(os.getenv("PORT", "10000"))
    server = ThreadingHTTPServer(("0.0.0.0", port), HealthHandler)
    Thread(target=server.serve_forever, daemon=True, name="render-health-server").start()
    log.info("Render health server listening on 0.0.0.0:%s", port)
    return server

def publish_bot_live_status(chat_id, status_key, label):
    """Publish one heartbeat and keep only the newest Bot Live message per target."""
    with data_lock:
        old_message_id = data.setdefault("bot_status_posts", {}).get(status_key)

    sent = bot.send_message(int(chat_id), "💚 Bot Live")
    with data_lock:
        data.setdefault("bot_status_posts", {})[status_key] = int(sent.message_id)
        data.setdefault("bot_status_last_sent", {})[status_key] = time.time()
        save_data()

    if old_message_id and int(old_message_id) != int(sent.message_id):
        try:
            bot.delete_message(int(chat_id), int(old_message_id))
        except Exception:
            log.warning("Could not delete previous Bot Live message for %s (%s)",
                        label, chat_id, exc_info=True)
    log.info("Bot Live heartbeat sent: target=%s chat_id=%s message_id=%s",
             label, chat_id, sent.message_id)


def bot_live_status_worker():
    """Send Bot Live every 15 minutes to admin private chats and all four channels."""
    interval = 15 * 60
    while not shutdown_event.is_set():
        targets = []
        for admin_chat_id in sorted(ADMIN_IDS):
            targets.append((int(admin_chat_id), f"admin:{int(admin_chat_id)}",
                            f"Admin {admin_chat_id}"))

        channel_targets = {}
        with data_lock:
            channel_ids = dict(data.get("channel_ids", {}))
        for number, key in CHANNEL_KEYS.items():
            channel_id = channel_ids.get(key)
            if not channel_id:
                log.warning("Bot Live skipped: Channel %s is not configured", number)
                continue
            try:
                channel_id = int(channel_id)
            except (TypeError, ValueError):
                log.warning("Bot Live skipped: Channel %s has invalid ID %r", number, channel_id)
                continue
            channel_targets.setdefault(channel_id, []).append(f"Channel {number}")

        for channel_id, labels in channel_targets.items():
            targets.append((channel_id, f"channel:{channel_id}", " + ".join(labels)))

        for chat_id, status_key, label in targets:
            if shutdown_event.is_set():
                break
            try:
                publish_bot_live_status(chat_id, status_key, label)
            except Exception:
                log.exception("Could not publish Bot Live status to %s (chat_id=%s)",
                              label, chat_id)

        if shutdown_event.wait(interval):
            break


def start_bot_live_status_worker():
    if not ADMIN_IDS and not any(data.get("channel_ids", {}).values()):
        log.warning("Bot Live status is disabled: no admin IDs or configured channels")
        return None
    worker = Thread(
        target=bot_live_status_worker,
        daemon=True,
        name="bot-live-status-worker",
    )
    worker.start()
    log.info("Bot Live status worker started (15-minute interval; admins + configured Channels 1-4)")
    return worker

def handle_shutdown(signum, frame):
    """Stop this instance cleanly when Render replaces or stops it."""
    log.info("Received shutdown signal %s; stopping Telegram polling", signum)
    shutdown_event.set()
    try:
        bot.stop_polling()
    except Exception:
        log.exception("Error while requesting Telegram polling shutdown")


if __name__ == "__main__":
    # Start the HTTP health endpoint immediately so Render can mark this
    # deployment healthy while Telegram polling remains paused.
    start_render_web_server()
    start_channel1_queue_worker()
    signal.signal(signal.SIGTERM, handle_shutdown)
    signal.signal(signal.SIGINT, handle_shutdown)

    log.info("MY CINI SPOT 4-channel bot process started; DELETE_SOURCE_AFTER_COLLECTION=%s", DELETE_SOURCE_AFTER_COLLECTION)
    log.info(
        "Render deployment safety: waiting %s seconds before Telegram polling "
        "so the previous zero-downtime deployment instance can stop",
        RENDER_POLLING_START_DELAY,
    )

    # The old Render instance is normally terminated during this grace period.
    # If this instance itself is stopped while waiting, do not start polling.
    if not shutdown_event.wait(RENDER_POLLING_START_DELAY):
        log.info("Startup grace period complete; restoring settings before Telegram polling")
        restore_settings_from_backup()
        start_bot_live_status_worker()
        try:
            # infinity_polling handles transient polling errors internally.
            # The startup delay is the important protection against Render's
            # old/new instance overlap during zero-downtime deployments.
            bot.infinity_polling(skip_pending=True, timeout=30, long_polling_timeout=30)
        except Exception:
            if not shutdown_event.is_set():
                log.exception("Telegram polling stopped unexpectedly")
                raise
    else:
        log.info("Shutdown requested before polling started; exiting safely")
