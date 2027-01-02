import os
import base64
import re
import json
import copy
import time
import html
import logging
import threading
import secrets
import unicodedata
from datetime import datetime, timedelta, timezone
from io import BytesIO
from urllib.parse import urlparse, quote, unquote

import requests
from bs4 import BeautifulSoup
import telebot
from telebot import types
from flask import Flask, jsonify, send_file, abort

try:
    from PIL import Image, ImageDraw, ImageFont, ImageFilter, ImageOps
except Exception:
    Image = ImageDraw = ImageFont = ImageFilter = None

# =========================================================
# My Cini Spot - Preview / Edit / Approve Auto Post Bot
# =========================================================

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s %(levelname)s %(message)s"
)
log = logging.getLogger("MyCiniSpot")

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
TMDB_API_KEY = os.getenv("TMDB_API_KEY", "").strip()
CHANNEL_ID = os.getenv("CHANNEL_ID", "").strip()
CHANNEL_IDS = [x.strip() for x in os.getenv("CHANNEL_IDS", "").split(",") if x.strip()]
ADMIN_ID = int(os.getenv("ADMIN_ID", "0") or "0")
# Daily release report destination: channel/group ID or admin chat ID.
DAILY_RELEASE_REPORT_CHAT_ID = os.getenv("DAILY_RELEASE_REPORT_CHAT_ID", "").strip() or str(ADMIN_ID)
PORT = int(os.getenv("PORT", "10000"))
# Private Telegram channel used for automatic full backups.
BACKUP_CHANNEL_ID = -1006097186660  # Fixed Telegram channel for automatic backup + startup restore
# Instagram publishing is opt-in per post. Keep credentials in Render Environment only.
INSTAGRAM_ACCESS_TOKEN = os.getenv("INSTAGRAM_ACCESS_TOKEN", "").strip()
INSTAGRAM_USER_ID = os.getenv("INSTAGRAM_USER_ID", "").strip()
INSTAGRAM_GRAPH_API_VERSION = os.getenv("INSTAGRAM_GRAPH_API_VERSION", "v27.0").strip() or "v27.0"
PUBLIC_BASE_URL = os.getenv("PUBLIC_BASE_URL", "https://mycini-auto-post-bot.onrender.com").strip().rstrip("/")
INSTAGRAM_MEDIA_DIR = "instagram_media"
os.makedirs(INSTAGRAM_MEDIA_DIR, exist_ok=True)
AUTO_BACKUP_INTERVAL_SECONDS = 30 * 60
AUTO_BACKUP_DIRTY = threading.Event()  # Trigger a fresh cloud backup after any saved post-state change.
DATA_FILE = "pending_posts.json"
CONFIG_FILE = "bot_config.json"
POSTER_DIR = "posters"
os.makedirs(POSTER_DIR, exist_ok=True)

if not BOT_TOKEN:
    raise RuntimeError("BOT_TOKEN is missing")
if not ADMIN_ID:
    raise RuntimeError("ADMIN_ID is missing")

bot = telebot.TeleBot(BOT_TOKEN, parse_mode="HTML")
app = Flask(__name__)
LOCK = threading.RLock()

HOW_TO_URL = os.getenv("HOW_TO_URL", "").strip()  # Guide destinations are selected from the actual download-link domain.
DOWNLOAD_GUIDE_BY_DOMAIN = {
    "arolinks.com": "https://t.me/+G9AfOfU4B2AyMzk1",
    "vplink.in": "https://t.me/how_to_fast_download",
    "liteshort.com": "https://t.me/how_to_get_filess",
}
HOW_TO_URLS = list(DOWNLOAD_GUIDE_BY_DOMAIN.values())
GUIDE_URL_SET = set(HOW_TO_URLS)
WHATSAPP_URL = ""  # Extracted separately from each submitted post
TARGETS = list(dict.fromkeys(CHANNEL_IDS + ([CHANNEL_ID] if CHANNEL_ID else [])))
TARGET_NAME_CACHE = {}
STICKER_FILE_ID = ""
SAVED_CUSTOM_BUTTONS = []  # Reusable /post URL buttons, stored in bot_config.json
WELCOME_MESSAGE = ""  # Optional message automatically sent to users when they start the bot
DIRECT_FILES_BOT_USERNAME = ""  # Optional Direct Files bot username, stored without @.
WAITING_WELCOME_ADMINS = set()
WAITING_STICKER_ADMINS = set()
BRAND = "@My_Cine_Spots_1"
IST = timezone(timedelta(hours=5, minutes=30))
FIXED_URLS = set()

# JSON fallback storage. Render Free filesystem is ephemeral across redeploys/replacements.
PENDING = {}
PUBLISHED = {}
USER_DRAFT = {}
USER_REGISTRY = {}
BLOCKED_USERS = set()
WAITING_RESTORE = set()
TMDB_CACHE = {}
IMAGE_CACHE = {}
PUBLISH_TASKS = set()  # One in-flight publish worker per pending post


def save_config():
    try:
        with open(CONFIG_FILE + ".tmp", "w", encoding="utf-8") as f:
            json.dump({"targets": TARGETS, "sticker_file_id": STICKER_FILE_ID, "user_registry": USER_REGISTRY, "blocked_users": sorted(BLOCKED_USERS), "saved_custom_buttons": SAVED_CUSTOM_BUTTONS, "welcome_message": WELCOME_MESSAGE, "direct_files_bot_username": DIRECT_FILES_BOT_USERNAME}, f, ensure_ascii=False, indent=2)
        os.replace(CONFIG_FILE + ".tmp", CONFIG_FILE)
        if "AUTO_BACKUP_DIRTY" in globals():
            AUTO_BACKUP_DIRTY.set()
    except Exception:
        log.exception("Could not save bot config")


def load_config():
    global TARGETS, STICKER_FILE_ID, USER_REGISTRY, BLOCKED_USERS, SAVED_CUSTOM_BUTTONS, WELCOME_MESSAGE, DIRECT_FILES_BOT_USERNAME
    try:
        with open(CONFIG_FILE, "r", encoding="utf-8") as f:
            cfg = json.load(f)
        TARGETS = list(dict.fromkeys((cfg.get("targets") or []) + TARGETS))
        STICKER_FILE_ID = cfg.get("sticker_file_id", "")
        USER_REGISTRY = cfg.get("user_registry", {}) if isinstance(cfg.get("user_registry", {}), dict) else {}
        BLOCKED_USERS = set(str(x) for x in cfg.get("blocked_users", []))
        saved = cfg.get("saved_custom_buttons", [])
        SAVED_CUSTOM_BUTTONS = [x for x in saved if isinstance(x, dict) and valid_http_url(x.get("url", ""))][:48]
        WELCOME_MESSAGE = str(cfg.get("welcome_message", "") or "")[:4096]
        DIRECT_FILES_BOT_USERNAME = re.sub(r"^@", "", str(cfg.get("direct_files_bot_username", "") or "").strip())
    except FileNotFoundError:
        pass
    except Exception:
        log.exception("Could not load bot config")


def is_admin_user(user):
    return bool(user and user.id == ADMIN_ID)


def save_pending():
    """Atomically persist bot state and keep one last-known-good local recovery copy."""
    tmp = DATA_FILE + ".tmp"
    try:
        # LOCK is an RLock, so callers already inside a publish/edit transaction are safe.
        with LOCK:
            snapshot = {
                "pending": copy.deepcopy(PENDING),
                "published": copy.deepcopy(PUBLISHED),
                "poster_cache": copy.deepcopy(POSTER_FILE_CACHE) if "POSTER_FILE_CACHE" in globals() else {},
            }
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(snapshot, f, ensure_ascii=False, indent=2)
                f.flush()
                os.fsync(f.fileno())
            # Preserve the previous valid database before replacing it.
            if os.path.exists(DATA_FILE):
                # Never overwrite a known-good .bak with a corrupt primary file.
                primary_is_valid = False
                try:
                    with open(DATA_FILE, "r", encoding="utf-8") as check:
                        old_data = json.load(check)
                    primary_is_valid = isinstance(old_data, dict)
                except Exception:
                    log.warning("Primary database is invalid; preserving existing recovery backup")
                if primary_is_valid:
                    backup_tmp = DATA_FILE + ".bak.tmp"
                    with open(DATA_FILE, "rb") as src, open(backup_tmp, "wb") as dst:
                        while True:
                            chunk = src.read(1024 * 1024)
                            if not chunk:
                                break
                            dst.write(chunk)
                        dst.flush()
                        os.fsync(dst.fileno())
                    os.replace(backup_tmp, DATA_FILE + ".bak")
            os.replace(tmp, DATA_FILE)
            # The cloud backup worker coalesces rapid edits and uploads the latest state.
            if "AUTO_BACKUP_DIRTY" in globals():
                AUTO_BACKUP_DIRTY.set()
    except Exception:
        log.exception("Could not save pending posts")
        try:
            if os.path.exists(tmp):
                os.remove(tmp)
        except OSError:
            pass


def load_pending():
    """Load current database, falling back to the last-known-good copy on corruption."""
    global PENDING, PUBLISHED
    errors = []
    for candidate in (DATA_FILE, DATA_FILE + ".bak"):
        try:
            with open(candidate, "r", encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                raise ValueError("Database root must be a JSON object")
            if "pending" in data or "published" in data:
                pending = data.get("pending", {})
                published = data.get("published", {})
                if not isinstance(pending, dict) or not isinstance(published, dict):
                    raise ValueError("Pending / published records must be objects")
                PENDING, PUBLISHED = pending, published
                if "POSTER_FILE_CACHE" in globals() and isinstance(data.get("poster_cache"), dict):
                    POSTER_FILE_CACHE.update(data.get("poster_cache", {}))
            else:  # Backward compatibility with the earlier pending-only JSON format.
                PENDING, PUBLISHED = data, {}
            if candidate != DATA_FILE:
                log.error("Primary database was unreadable; recovered state from %s", candidate)
            return
        except FileNotFoundError:
            continue
        except Exception as exc:
            errors.append(f"{candidate}: {exc}")
            log.exception("Could not load database candidate %s", candidate)
    PENDING, PUBLISHED = {}, {}
    if errors:
        log.critical("No valid database copy could be loaded: %s", " | ".join(errors))


def esc(value):
    return html.escape(str(value or ""), quote=False)


def valid_http_url(url):
    try:
        p = urlparse(url)
        return p.scheme in ("http", "https") and bool(p.netloc)
    except Exception:
        return False


CUSTOM_BUTTON_EMOJI_BASE = [
    "🎬", "🍿", "⚡", "🔥", "🌟", "💎", "🚀", "🎯", "🦋", "🌈",
    "🎧", "📀", "🎁", "🪄", "👑", "💫", "🧡", "💚", "💙", "💜",
    "🌸", "🪐", "🧿", "🏆", "🎵",
]
CUSTOM_BUTTON_EMOJI_ACCENTS = ["✨", "🌟", "💫", "⚡"]


def custom_button_emoji(index):
    """Return one of 100 distinct emoji combinations for custom URL buttons."""
    index = max(0, int(index)) % (len(CUSTOM_BUTTON_EMOJI_BASE) * len(CUSTOM_BUTTON_EMOJI_ACCENTS))
    base = CUSTOM_BUTTON_EMOJI_BASE[index % len(CUSTOM_BUTTON_EMOJI_BASE)]
    accent = CUSTOM_BUTTON_EMOJI_ACCENTS[index // len(CUSTOM_BUTTON_EMOJI_BASE)]
    return base + accent


def episode_number(label):
    """Return an episode number from common EP / S01E02 label formats."""
    value = str(label or "")
    for pattern in (r"\bEP(?:ISODE)?\s*\(?\s*(\d+)\b",
                    r"\bS\d{1,2}\s*E(\d{1,3})\b",
                    r"\bEP\s*(\d{1,3})\b"):
        match = re.search(pattern, value, re.I)
        if match:
            return int(match.group(1))
    return None


def normalize_quality_display(value, allow_theater=True):
    """Collapse source/resolution tags; optionally suppress theatrical labels for series."""
    raw = str(value or "").strip()
    if not raw:
        return ""
    text = re.sub(r"[_]+", " ", raw).lower()
    # Resolution-only values are intentionally ignored.
    if re.search(r"\b(?:blu\s*[- ]?ray|bluray|bdrip|bdremux)\b", text):
        return "BluRay"
    if re.search(r"\b(?:web\s*[- ]?dl|web\s*[- ]?rip|webrip)\b", text):
        return "WEB-DL"
    # Prefer a definitive digital rip tag over a generic TS/CAM token when
    # captions contain mixed tags (for example: "ts, HQ, HDRip, 720p").
    if re.search(r"\b(?:hd\s*rip|hdrip|hq\s*hdrip)\b", text):
        return "HDRip"
    if allow_theater and re.search(r"\b(?:hdts|telesync|cam|hdcam|hdcamrip|telecine|tc)\b", text):
        return "Theater Print"
    if re.search(r"\bdvdrip\b", text):
        return "DVDRip"
    # If no recognized source is present, keep a clean non-resolution label.
    parts = [x.strip() for x in re.split(r"[,|/]+", raw) if x.strip()]
    # TS is intentionally ignored everywhere in quality display; it must not
    # fall through as a literal quality label when it is the only source tag.
    parts = [x for x in parts if not re.fullmatch(r"(?i)ts", x)]
    parts = [x for x in parts if not re.fullmatch(r"(?i)(?:2160p|1440p|1080p|720p|540p|480p|360p|4k)", x)]
    return parts[0] if parts else ""


def quality_rank(item):
    label = str(item.get("label", "")).lower()
    match = re.search(r"(?<!\d)(2160p|1440p|1080p|720p|540p|480p|360p|4k)(?![a-z])", label)
    quality = match.group(1) if match else ""
    ranks = {"360p": 1, "480p": 2, "540p": 3, "720p": 4,
             "1080p": 5, "1440p": 6, "2160p": 7, "4k": 7}
    return ranks.get(quality, 99), quality


def select_latest_three_episodes(post):
    """Keep every unique download URL; for series retain only the newest 3 episode numbers."""
    links = post.get("links", []) or []
    if post.get("kind") != "tv" and not any(episode_number(item.get("label")) is not None for item in links):
        return post
    if any(episode_number(item.get("label")) is not None for item in links):
        post["kind"] = "tv"
        post["single_file"] = True
    kept = []
    seen_urls = set()

    for item in links:
        url = str(item.get("url", "")).strip()
        if not url or url in seen_urls:
            continue
        number = episode_number(item.get("label"))
        # Different files/URLs for the same episode are valid (e.g. multiple sizes).
        # Only an identical URL is a duplicate.
        seen_urls.add(url)
        kept.append((number, len(kept), item))

    episode_ids = sorted({number for number, _, _ in kept if number is not None})
    if len(episode_ids) > 3:
        keep_ids = set(episode_ids[-3:])
        kept = [row for row in kept if row[0] is None or row[0] in keep_ids]
        episode_ids = episode_ids[-3:]

    kept.sort(key=lambda row: (
        row[0] is None,
        row[0] if row[0] is not None else 10**9,
        quality_rank(row[2])[0],
        row[1]
    ))
    post["links"] = [item for _, _, item in kept]
    if episode_ids:
        post["latest_episode_numbers"] = episode_ids
    else:
        post.pop("latest_episode_numbers", None)
    return post


def clean_caption_value(value, field=""):
    value = str(value or "").strip()
    patterns = {
        "title": r"^(?:🎬\s*)?TITLE\s*:\s*",
        "year": r"^(?:📅\s*)?YEAR\s*:\s*",
        "audio": r"^(?:🔊\s*)?AUDIO\s*:\s*",
        "quality": r"^(?:💿\s*)?QUALITY\s*:\s*",
    }
    pattern = patterns.get(field)
    if pattern:
        while re.match(pattern, value, re.I):
            value = re.sub(pattern, "", value, count=1, flags=re.I).strip()
    return value


def fix_duplicate_caption(post):
    for key in ("title", "year", "audio", "quality"):
        post[key] = clean_caption_value(post.get(key, ""), key)
    custom = str(post.get("custom_caption", "") or "")
    custom = re.sub(r"(?i)(🎬\s*TITLE\s*:\s*){2,}", "🎬 TITLE : ", custom)
    post["custom_caption"] = custom.strip()
    return post

def parse_message(text):
    lines = [x.strip() for x in (text or "").splitlines() if x.strip()]
    p = {
        "title": "", "year": "", "audio": "", "quality": "",
        "links": [], "how_to_url": "", "whatsapp_url": "", "kind": "movie", "single_file": False,
        "poster": "", "tmdb_id": None, "tmdb_title": "", "season": "", "episode": "",
        "file_size": "", "duration": "", "subtitles": "", "single_file": False,
        "genres": [], "story": "", "runtime": "", "studio": "", "tagline": ""
    }

    section = "download"
    for line in lines:
        low = line.lower()
        # Normalize decorative Unicode bold/italic alphabets so headings such as
        # 𝐇𝐎𝐖 𝐓𝐎 𝐃𝐎𝐖𝐍𝐋𝐎𝐀𝐃 are recognized as ordinary text.
        normalized = unicodedata.normalize("NFKD", line).encode("ascii", "ignore").decode("ascii").lower()
        if re.search(r"HOW\s*TO\s*DOWNLOAD|DOWNLOAD\s*GUIDE", normalized):
            section = "guide"
        if "#fastdownload" in normalized:
            section = "download"
        if low.startswith(("🎬 title", "title")):
            p["title"] = clean_caption_value(line.split(":", 1)[-1].strip(), "title")
            continue
        if low.startswith(("📅 year", "year")):
            p["year"] = clean_caption_value(line.split(":", 1)[-1].strip(), "year")
            continue
        if low.startswith(("🔊 audio", "audio")):
            p["audio"] = clean_caption_value(line.split(":", 1)[-1].strip(), "audio")
            continue
        if low.startswith(("💿 quality", "quality")):
            p["quality"] = clean_caption_value(line.split(":", 1)[-1].strip(), "quality")
            continue
        if low.startswith(("⭐ rating", "rating", "imdb")):
            p["imdb_rating"] = clean_caption_value(line.split(":", 1)[-1].strip(), "rating")
            continue
        if low.startswith(("🎭 genre", "genre", "genres")):
            p["genres"] = [x.strip() for x in re.split(r"[,/|]", line.split(":", 1)[-1]) if x.strip()]
            continue
        if low.startswith(("📖 story", "story", "about")):
            p["story"] = clean_caption_value(line.split(":", 1)[-1].strip(), "story")
            continue
        if low.startswith(("⏱ runtime", "runtime", "duration")):
            p["runtime"] = clean_caption_value(line.split(":", 1)[-1].strip(), "runtime")
            continue
        if low.startswith(("🏢 studio", "studio", "production")):
            p["studio"] = clean_caption_value(line.split(":", 1)[-1].strip(), "studio")
            continue

        if re.search(r"#webseries|#web_series|web\s*series|#tvseries", low):
            p["kind"] = "tv"
        if re.search(r"#single_file|#singlefile", low):
            p["single_file"] = True

        for raw in re.findall(r"https?://[^\s<>]+", line, flags=re.I):
            url = raw.rstrip("),].}>\"'")
            if not valid_http_url(url):
                continue
            # If one of the known guide URLs appears in this submitted post,
            # use ONLY that URL for the HOW TO DOWNLOAD button. Do not add it
            # to the movie/series download-link list.
            if url in GUIDE_URL_SET:
                if not p["how_to_url"]:
                    p["how_to_url"] = url
                continue
            # Links inside an explicitly marked guide section are guide metadata only.
            if section == "guide" or re.search(r"HOW\s*TO\s*DOWNLOAD|DOWNLOAD\s*GUIDE", normalized):
                p["how_to_url"] = url
                continue
            if "whatsapp.com/" in url.lower() or "chat.whatsapp.com/" in url.lower():
                p["whatsapp_url"] = url
                continue
            if any(x["url"] == url for x in p["links"]):
                continue
            label = line.split(raw, 1)[0].strip()
            label = label.strip(" -|🔗👇🏽👇🏻")
            label = re.sub(r"\s+", " ", label).strip()
            if not label:
                # Infer a useful label from the URL/path when the source has no name.
                path_name = unquote(urlparse(url).path.rsplit("/", 1)[-1])
                quality_match = re.search(r"(?i)(2160p|1080p|720p|480p|4k)", path_name)
                label = quality_match.group(1).upper() if quality_match else f"Download {len(p['links']) + 1}"
            p["links"].append({"label": label[:60], "url": url})

    if not p["title"]:
        for line in lines:
            if (not re.search(r"https?://", line, re.I)
                and not line.startswith("#")
                and not line.startswith("━━━━━━━━")
                and not line.startswith("🔗")
                and not line.startswith(("📅", "🔊", "💿"))):
                p["title"] = line
                break
    if not p["title"]:
        p["title"] = "Untitled"

    if not p["year"]:
        m = re.search(r"\b(?:19|20)\d{2}\b", p["title"])
        if m:
            p["year"] = m.group(0)

    # Episode/season notation is a useful TV-series hint.
    if re.search(r"\bS\d{1,2}(?:\s*E\d{1,3})?\b|\bSeason\s+\d+\b|\bEpisode\s+\d+\b", p["title"], re.I):
        p["kind"] = "tv"

    # Episode range / single-file marker. Season/episode titles are series posts too.
    if re.search(r"EP\s*\(\s*\d+\s*[-–]\s*\d+", text or "", re.I):
        p["single_file"] = True
    if p["kind"] == "tv":
        p["single_file"] = True
    # Select guide links from the domains of this post's download URLs.
    # Preserve first-seen order and show each matching guide only once.
    matched_guides = []
    for item in p.get("links", []):
        try:
            host = (urlparse(item.get("url", "")).hostname or "").lower().rstrip(".")
        except Exception:
            host = ""
        for domain, guide_url in DOWNLOAD_GUIDE_BY_DOMAIN.items():
            if host == domain or host.endswith("." + domain):
                if guide_url not in matched_guides:
                    matched_guides.append(guide_url)
                break
    p["how_to_urls"] = matched_guides
    # Ignore any old guide URL explicitly copied into the source post: the
    # destination is determined only by the download-link domain above.
    p["how_to_url"] = matched_guides[0] if matched_guides else ""
    p = select_latest_three_episodes(p)

    return p


def normalized_title(title):
    return re.sub(r"\W+", " ", clean_search_title(title)).strip().casefold()


def normalized_audio(audio):
    """Stable language identity: order/case differences do not create new posts."""
    value = unicodedata.normalize("NFKC", str(audio or "")).casefold()
    aliases = {
        "தமிழ்": "tamil", "tam": "tamil", "tamil": "tamil",
        "தெலுங்கு": "telugu", "tel": "telugu", "telugu": "telugu",
        "ஹிந்தி": "hindi", "hin": "hindi", "hindi": "hindi",
        "மலையாளம்": "malayalam", "mal": "malayalam", "malayalam": "malayalam",
        "கன்னடம்": "kannada", "kan": "kannada", "kannada": "kannada",
        "english": "english", "eng": "english",
    }
    parts = re.split(r"[,/|+&]+", value)
    languages = []
    for part in parts:
        token = re.sub(r"[^a-z0-9஀-௿]+", "", part).strip()
        if token:
            languages.append(aliases.get(token, token))
    return tuple(sorted(set(languages)))


def find_existing_post(post):
    """Match title + year + exact audio-language set, pending first."""
    title = normalized_title(post.get("title", ""))
    year = str(post.get("year", "")).strip()
    audio = normalized_audio(post.get("audio", ""))
    if not title:
        return None

    def matches(old_post):
        other = normalized_title(old_post.get("title", ""))
        other_year = str(old_post.get("year", "")).strip()
        other_audio = normalized_audio(old_post.get("audio", ""))
        # A post is the same release only when title, year and audio-language
        # identity all match. Missing years match only other missing years.
        return title == other and year == other_year and audio == other_audio

    for pid, record in PENDING.items():
        if matches(record):
            return "pending", pid
    for pid, record in PUBLISHED.items():
        if matches(record.get("post", {})):
            return "published", pid
    return None


def merge_download_links(existing_post, incoming_post):
    """Append only new URLs, then enforce the episode/quality de-duplication rules."""
    links = existing_post.setdefault("links", [])
    known_urls = {str(item.get("url", "")).strip() for item in links if item.get("url")}
    incoming_urls = []
    skipped = 0
    for item in incoming_post.get("links", []):
        url = str(item.get("url", "")).strip()
        if not url or url in known_urls:
            skipped += 1
            continue
        links.append({"label": str(item.get("label") or "Download")[:60], "url": url})
        known_urls.add(url)
        incoming_urls.append(url)

    if incoming_post.get("kind") == "tv":
        existing_post["kind"] = "tv"
        existing_post["single_file"] = True
    select_latest_three_episodes(existing_post)
    retained_urls = {str(item.get("url", "")).strip() for item in existing_post.get("links", [])}
    added = sum(1 for url in incoming_urls if url in retained_urls)
    skipped += len(incoming_urls) - added
    for key in ("how_to_url", "how_to_urls", "whatsapp_url"):
        if not existing_post.get(key) and incoming_post.get(key):
            existing_post[key] = incoming_post[key]
    return added, skipped


def duplicate_post_exists(post):
    # Compatibility helper retained for existing callers.
    return find_existing_post(post) is not None

def clean_search_title(title):
    title = re.sub(r"\s+S\d{1,2}\s*E\d{1,3}.*$", "", title, flags=re.I)
    title = re.sub(r"\s+Season\s+\d+.*$", "", title, flags=re.I)
    title = re.sub(r"\s+Episode\s+\d+.*$", "", title, flags=re.I)
    title = re.sub(r"\s+EP(?:ISODE)?\s*\(?\s*\d+.*$", "", title, flags=re.I)
    return title.strip()

def tmdb_search(query, kind, page=1):
    if not TMDB_API_KEY:
        log.info("TMDB API key is not configured; automatic poster lookup will use free image search")
        return [], 0
    media = "tv" if kind == "tv" else "movie"
    params = {"api_key": TMDB_API_KEY, "query": query, "page": page}
    try:
        response = requests.get(
            f"https://api.themoviedb.org/3/search/{media}",
            params=params, timeout=(5, 15), allow_redirects=True
        )
        response.raise_for_status()
        data = response.json()
        results = []
        for item in data.get("results", []):
            name = item.get("name") if media == "tv" else item.get("title")
            date = item.get("first_air_date") if media == "tv" else item.get("release_date")
            results.append({
                "id": item.get("id"),
                "title": name or query,
                "year": (date or "")[:4],
                "poster": ("https://image.tmdb.org/t/p/w780" + item["poster_path"])
                          if item.get("poster_path") else "",
                "overview": item.get("overview", "")
            })
        return results, int(data.get("total_pages", 0))
    except Exception as exc:
        log.exception("TMDB search failed")
        if "notify_admin_error" in globals():
            notify_admin_error("Poster Search", exc, "TMDB")
        return [], 0


# Legal OTT metadata sources only. These pages provide release/platform information,
# not movie files or download mirrors.
OTT_SOURCES = [
    ("Cinebuds", "https://cinebuds.com/tamil-movies-digital-release-dates/"),
    ("TamilURL", "https://tamilurl.com/tamil-ott-releases/"),
    ("Tamil OTT Guide", "https://tamil.jagccontent.com/ott"),
    ("SearchOTT", "https://searchott.com/ott-releases-this-week/tamil"),
]


def ott_search(title):
    """Find matching Tamil OTT metadata in public release-list pages.

    This is best-effort on-demand scraping: sites may change markup or block
    automated requests. Results always link back to the source page.
    """
    query = re.sub(r"\s+", " ", clean_search_title(title)).strip().casefold()
    if not query:
        return []
    headers = {"User-Agent": "Mozilla/5.0 (compatible; MyCiniSpotBot/1.0; +https://t.me/My_Cine_Spots_1)"}
    found = []
    for source, url in OTT_SOURCES:
        try:
            response = requests.get(url, headers=headers, timeout=12)
            response.raise_for_status()
            soup = BeautifulSoup(response.text, "html.parser")
            matches = []
            # Prefer a table row/list item/article so platform/date context stays attached.
            for node in soup.find_all(["tr", "li", "article"]):
                text = re.sub(r"\s+", " ", node.get_text(" ", strip=True)).strip()
                if query in text.casefold() and len(text) <= 900:
                    if text not in matches:
                        matches.append(text)
            # Fallback for pages whose rows are rendered as divs.
            if not matches:
                for node in soup.find_all(["div", "p"]):
                    text = re.sub(r"\s+", " ", node.get_text(" ", strip=True)).strip()
                    if query in text.casefold() and 15 <= len(text) <= 500:
                        if text not in matches:
                            matches.append(text)
                        if len(matches) >= 3:
                            break
            for item in matches[:3]:
                found.append({"source": source, "text": item[:700], "url": url})
        except Exception as exc:
            log.warning("OTT source %s unavailable: %s", source, exc)
    return found


def free_image_search(query, limit=8):
    """Search images without a paid API key (DuckDuckGo Images endpoint)."""
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124 Safari/537.36",
        "Accept": "application/json, text/javascript, */*; q=0.01",
        "Referer": "https://duckduckgo.com/"
    }
    try:
        home = requests.get(
            "https://duckduckgo.com/",
            params={"q": query, "iax": "images", "ia": "images"},
            headers=headers, timeout=15
        )
        home.raise_for_status()
        # DuckDuckGo exposes vqd in quoted or unquoted form.
        # The previous regex had an over-escaped backreference and could miss valid tokens.
        match = re.search(r"""vqd\s*=\s*[\"']([^\"']+)[\"']""", home.text)
        if not match:
            match = re.search(r"""vqd\s*=\s*([0-9A-Za-z-]+)""", home.text)
        if not match:
            match = re.search(r"""[\"']vqd[\"']\s*:\s*[\"']([^\"']+)[\"']""", home.text)
        if not match:
            log.warning("Free image search: DDG token not found; response may be rate-limited or changed")
            return []
        vqd = match.group(1)
        response = requests.get(
            "https://duckduckgo.com/i.js",
            params={"l": "us-en", "o": "json", "q": query, "vqd": vqd, "f": ",,,", "p": "1"},
            headers=headers, timeout=20
        )
        response.raise_for_status()
        data = response.json()
        results, seen = [], set()
        for item in data.get("results", []):
            image_url = item.get("image") or item.get("thumbnail")
            if not image_url or not valid_http_url(image_url) or image_url in seen:
                continue
            seen.add(image_url)
            results.append({
                "image": image_url,
                "title": (item.get("title") or item.get("source") or "Poster")[:70],
                "source": (item.get("source") or "Image search")[:50]
            })
            if len(results) >= limit:
                break
        return results
    except Exception:
        log.exception("Free image search failed")
        return []


def detect_image_format(content):
    """Identify common image formats from their actual binary signatures."""
    if content.startswith(b"\xff\xd8\xff"):
        return "jpeg"
    if content.startswith(b"\x89PNG\r\n\x1a\n"):
        return "png"
    if content.startswith((b"GIF87a", b"GIF89a")):
        return "gif"
    if len(content) >= 12 and content[:4] == b"RIFF" and content[8:12] == b"WEBP":
        return "webp"
    return ""


def download_image_as_file_id(image_url, chat_id):
    """Safely download a real image, upload it to Telegram, and return its file_id."""
    if not valid_http_url(image_url):
        raise ValueError("Invalid image URL")

    max_bytes = 9 * 1024 * 1024
    headers = {
        "User-Agent": "Mozilla/5.0 (compatible; MyCiniSpotBot/1.0)",
        "Accept": "image/avif,image/webp,image/apng,image/svg+xml,image/*,*/*;q=0.8",
    }
    response = None
    try:
        response = requests.get(
            image_url,
            headers=headers,
            timeout=(5, 20),
            stream=True,
            allow_redirects=True,
        )
        response.raise_for_status()

        final_url = getattr(response, "url", "") or image_url
        if not valid_http_url(final_url):
            raise ValueError("Image redirect ended at an invalid URL")

        content_length = response.headers.get("Content-Length")
        if content_length:
            try:
                if int(content_length) > max_bytes:
                    raise ValueError("Image exceeds the 9 MB download limit")
            except ValueError as exc:
                if "limit" in str(exc):
                    raise
                raise ValueError("Invalid image Content-Length header") from exc

        chunks = []
        total = 0
        for chunk in response.iter_content(chunk_size=64 * 1024):
            if not chunk:
                continue
            total += len(chunk)
            if total > max_bytes:
                raise ValueError("Image exceeds the 9 MB download limit")
            chunks.append(chunk)
        content = b"".join(chunks)
        if not content:
            raise ValueError("Downloaded image is empty")

        image_format = detect_image_format(content)
        if image_format not in ("jpeg", "png", "gif", "webp"):
            content_type = (response.headers.get("Content-Type") or "").split(";", 1)[0].strip().lower()
            raise ValueError(
                "Downloaded content is not a supported JPEG/PNG/GIF/WEBP image "
                f"(Content-Type: {content_type or 'unknown'})"
            )

        # Require a minimally complete file signature/container, not just a MIME label.
        if image_format == "jpeg" and (len(content) < 4 or not content.endswith(b"\xff\xd9")):
            raise ValueError("JPEG image is incomplete or corrupted")
        if image_format == "png" and (len(content) < 33 or b"IHDR" not in content[:32] or not content.endswith(b"IEND\xaeB`\x82")):
            raise ValueError("PNG image is incomplete or corrupted")
        if image_format == "gif" and len(content) < 14:
            raise ValueError("GIF image is incomplete or corrupted")
        if image_format == "webp" and len(content) < 16:
            raise ValueError("WEBP image is incomplete or corrupted")

        # Decode the image rather than trusting the file signature alone. Convert
        # GIF/WEBP/PNG to JPEG for reliable Telegram photo preview compatibility.
        try:
            from PIL import Image
            image = Image.open(BytesIO(content))
            image.verify()
            image = Image.open(BytesIO(content))
            image.seek(0)
            image.load()
            if image.width * image.height > 40_000_000:
                raise ValueError("Image dimensions exceed 40 megapixels")
            if image.mode not in ("RGB", "L"):
                image = image.convert("RGB")
            photo_file = BytesIO()
            image.save(photo_file, format="JPEG", quality=92, optimize=True)
            photo_file.seek(0)
            photo_file.name = "movie_poster.jpg"
        except ImportError as exc:
            raise RuntimeError("Pillow is required for full image validation; install Pillow") from exc
        except Exception as exc:
            raise ValueError(f"Image decode/validation failed: {exc}") from exc
        if photo_file.getbuffer().nbytes > max_bytes:
            raise ValueError("Validated JPEG exceeds Telegram upload limit")
        photo = bot.send_photo(chat_id, photo_file, caption="✅ Poster image selected")
        if not getattr(photo, "photo", None):
            raise RuntimeError("Telegram accepted the upload but returned no photo sizes")
        file_id = photo.photo[-1].file_id
        if not file_id:
            raise RuntimeError("Telegram did not return a usable photo file_id")
        # The temporary upload exists only to obtain a reusable Telegram file_id.
        # Remove it from the admin chat so automatic poster lookup stays tidy.
        try:
            bot.delete_message(chat_id, photo.message_id)
        except Exception as cleanup_exc:
            log.info("Temporary poster upload cleanup skipped: %s", cleanup_exc)
        return file_id
    finally:
        if response is not None:
            response.close()



def tmdb_detail(tmdb_id, kind):
    if not TMDB_API_KEY or not tmdb_id:
        return {}
    media = "tv" if kind == "tv" else "movie"
    try:
        r = requests.get(
            f"https://api.themoviedb.org/3/{media}/{tmdb_id}",
            params={"api_key": TMDB_API_KEY}, timeout=15
        )
        r.raise_for_status()
        d = r.json()
        poster = d.get("poster_path")
        date = d.get("first_air_date") if media == "tv" else d.get("release_date")
        return {
            "poster": "https://image.tmdb.org/t/p/w780" + poster if poster else "",
            "backdrop": ("https://image.tmdb.org/t/p/w1280" + d["backdrop_path"])
                         if d.get("backdrop_path") else "",
            "title": d.get("name") if media == "tv" else d.get("title"),
            "year": (date or "")[:4]
        }
    except Exception as exc:
        log.exception("TMDB detail failed")
        if "notify_admin_error" in globals():
            notify_admin_error("TMDB API", exc, "TMDB detail")
        return {}


def auto_find_poster(post, chat_id):
    """Find a title/year-matched poster: TMDB first, then free image search."""
    if post.get("poster"):
        return True
    query = clean_search_title(post.get("title", "")).strip()
    if not query or query == "Untitled":
        log.warning("Poster not searched: movie/series title is empty")
        return False

    wanted_year = str(post.get("year", "")).strip()
    kind = post.get("kind", "movie")
    search_query = f"{query} {wanted_year}".strip() if wanted_year else query

    # TMDB is the preferred source when an API key is configured.
    if TMDB_API_KEY:
        try:
            results, _ = tmdb_search(search_query, kind, 1)
            title_key = normalized_title(query)
            exact_title = [item for item in results if normalized_title(item.get("title", "")) == title_key]
            # Avoid attaching a poster for a different film returned by a fuzzy search.
            candidates = exact_title
            if wanted_year:
                exact_year = [item for item in candidates if str(item.get("year", "")) == wanted_year]
                # Do not silently attach a poster for a different release year.
                candidates = exact_year
            for item in candidates:
                poster_url = item.get("poster", "")
                if not poster_url:
                    continue
                try:
                    post["poster"] = download_image_as_file_id(poster_url, chat_id)
                    post["poster_type"] = "telegram"
                except Exception:
                    log.exception("TMDB poster download/upload failed for %s (%s)", query, wanted_year or "year N/A")
                    continue
                post["tmdb_id"] = item.get("id")
                post["tmdb_title"] = item.get("title", "")
                if not post.get("year") and item.get("year"):
                    post["year"] = item["year"]
                log.info("TMDB poster uploaded successfully: %s (%s)", query, wanted_year or item.get("year", "year N/A"))
                return True
            log.warning("TMDB returned no exact poster match for %s (%s)", query, wanted_year or "year N/A")
        except Exception:
            log.exception("TMDB automatic poster lookup failed for %s", query)
    else:
        log.info("TMDB_API_KEY is missing; using free image search for %s", query)

    # Free image search fallback is also used when TMDB has no exact match or its image fails.
    try:
        suffix = " web series poster" if kind == "tv" else " movie poster"
        fallback_query = f"{query} {wanted_year}{suffix}".strip()
        image_results = free_image_search(fallback_query, 5)
        for item in image_results:
            try:
                post["poster"] = download_image_as_file_id(item["image"], chat_id)
                post["poster_type"] = "telegram"
                log.info("Free image-search poster uploaded: %s (%s)", query, wanted_year or "year N/A")
                return True
            except Exception:
                log.exception("Free image candidate upload failed; trying next candidate")
    except Exception:
        log.exception("Free automatic poster lookup failed for %s", query)

    log.warning("No poster found for %s (%s, %s)", query, wanted_year or "year N/A", kind)
    return False



def caption(p):
    """Build a safe, de-duplicated caption with optional admin customisation."""
    # Daily release reports are generated internally with escaped HTML fields.
    # Preserve their designed formatting when publishing as a normal pending post.
    report_html = str(p.get("report_html", "") or "").strip()
    if p.get("is_daily_release_report") and report_html:
        return report_html[:3900]
    if p.get("is_custom_message_post"):
        custom = str(p.get("custom_caption", "") or "").strip()
        note = str(p.get("notes", "") or "").strip()
        # Telegram allows 1024 chars for photo captions and 4096 for text.
        limit = 1024 if p.get("poster") else 4096
        result = esc(custom)
        if note:
            result = (result + "\n" if result else "") + esc(note)
        return result[:limit]
    custom = str(p.get("custom_caption", "") or "").strip()
    if custom:
        result = esc(custom)
        note = str(p.get("notes", "") or "").strip()
        if note:
            result += "\n\n" + esc(note)
        return result[:1024]

    lines = [f"🎬 <b>TITLE : {esc(clean_caption_value(p.get('title'), 'title'))}</b>"]
    fields = [
        ("year", "📅 <b>YEAR : {}</b>"),
        ("imdb_rating", "⭐ <b>IMDb : {}</b>"),
        ("audio", "🔊 <b>AUDIO : {}</b>"),
        ("quality", "💿 <b>QUALITY : {}</b>"),
        ("season", "📺 <b>SEASON : {}</b>"),
        ("episode", "🎞️ <b>EPISODE : {}</b>"),
        ("file_size", "📦 <b>SIZE : {}</b>"),
        ("duration", "⏱️ <b>DURATION : {}</b>"),
        ("subtitles", "💬 <b>SUBTITLE : {}</b>"),
    ]
    for key, template in fields:
        value = str(p.get(key, "") or "").strip()
        if key == "quality":
            value = normalize_quality_display(value)
        if value:
            lines.append(template.format(esc(value)))

    footer = p.get("footer_text")
    if footer is not None and not str(footer).strip():
        footer = None
    uploaded = p.get("uploaded_by") or BRAND
    hashtags = p.get("hashtags")
    default_footer = [
        "━━━━━━━━━━━━━━",
        f"ᴜᴩʟᴏᴀᴅᴇᴅ ʙʏ {esc(uploaded)}",
        "ᴅɪʀᴇᴄᴛ ғɪʟᴇs • ᴏɴʟɪɴᴇ • ꜰᴀsᴛ ᴅᴏᴡɴʟᴏᴀᴅ",
        "🏮 sʜᴀʀᴇ ᴡɪᴛʜ ғʀɪᴇɴᴅs...",
        "━━━━━━━━━━━━━━",
        "<b>#FastDownload ⚡</b>",
    ]
    if footer is None:
        lines.extend(default_footer)
    else:
        lines.extend(["━━━━━━━━━━━━━━", esc(footer)])
        if uploaded:
            lines.append("ᴜᴩʟᴏᴀᴅᴇᴅ ʙʏ " + esc(uploaded))
        if hashtags:
            lines.append(esc(hashtags))
    if hashtags and footer is None:
        lines.append(esc(hashtags))
    note = str(p.get("notes", "") or "").strip()
    if note:
        lines.append(esc(note))
    return "\n".join(lines)[:1024]


def download_keyboard(p):
    # Telegram does not expose custom background colours for URL buttons.
    # Custom /post URL buttons use a distinct emoji and heart framing instead.
    kb = types.InlineKeyboardMarkup(row_width=2)
    buttons = []
    is_series = p.get("kind") == "tv"
    for i, item in enumerate(p.get("links", [])):
        label = (item.get("label") or f"Download {i+1}").strip()
        if p.get("is_custom_message_post") and item.get("custom_url_button"):
            emoji = item.get("emoji") or custom_button_emoji(i)
            label = f"❤️ {emoji} {label[:24]} {emoji} ❤️"
        else:
            if not label.startswith(("📥", "⬇️", "🎬")):
                label = f"📥 {label}"
            if p.get("single_file") and "#single_file" not in label.lower():
                label = f"{label} [ #single_file ]"
        buttons.append(types.InlineKeyboardButton(label[:64], url=item["url"]))

    if is_series:
        for button in buttons:
            kb.row(button)
    else:
        for i in range(0, len(buttons), 2):
            kb.row(*buttons[i:i + 2])

    guide_urls = p.get("how_to_urls") or ([p.get("how_to_url")] if p.get("how_to_url") else [])
    for guide_url in guide_urls:
        if valid_http_url(guide_url):
            kb.row(types.InlineKeyboardButton("🎬 HOW TO DOWNLOAD 🎬", url=guide_url))
    if DIRECT_FILES_BOT_USERNAME:
        direct_url = "https://t.me/" + DIRECT_FILES_BOT_USERNAME
        kb.row(types.InlineKeyboardButton("✨ DIRECT FILES HERE ✨", url=direct_url))
    if valid_http_url(p.get("whatsapp_url", "")):
        kb.row(types.InlineKeyboardButton("💗 WHATSAPP CHANNEL 💗", url=p["whatsapp_url"]))
    return kb






def preview_keyboard(pid):
    # Load the pending post locally; avoid NameError when building preview buttons.
    p = PENDING.get(pid) or {}
    kb = types.InlineKeyboardMarkup(row_width=2)
    if p.get("is_custom_message_post"):
        kb.row(
            types.InlineKeyboardButton("✏️ Edit Text", callback_data=f"features:{pid}"),
            types.InlineKeyboardButton("🖼 Change Image", callback_data=f"poster:{pid}")
        )
        kb.row(
            types.InlineKeyboardButton("➕ Add URL Button", callback_data=f"customurladd:{pid}"),
            types.InlineKeyboardButton(f"🧩 Edit Buttons ({len(p.get('links', []))})", callback_data=f"customurlmanage:{pid}")
        )
        kb.row(
            types.InlineKeyboardButton("💾 Save Buttons", callback_data=f"customurlsave:{pid}"),
            types.InlineKeyboardButton("📚 Saved Buttons", callback_data=f"customsavedmanage:{pid}")
        )
        ig_on = bool(p.get("instagram_enabled", False))
        kb.add(types.InlineKeyboardButton(
            "📸 Instagram: ON ✅" if ig_on else "📸 Instagram: OFF ❌",
            callback_data=f"instagramtoggle:{pid}"
        ))
        if ig_on:
            kb.add(types.InlineKeyboardButton(
                "🎞️ Replace Reel Video" if p.get("instagram_video_file_id") else "🎞️ Add Reel Video",
                callback_data=f"instagramvideo:{pid}"
            ))
        kb.add(types.InlineKeyboardButton("❌ Cancel Post", callback_data=f"reject:{pid}"))
        kb.add(types.InlineKeyboardButton("🚀 Publish Now", callback_data=f"approve:{pid}"))
        kb.add(types.InlineKeyboardButton("⬅️ Back to Pending Posts", callback_data="pendinglist"))
        return kb

    kb.row(
        types.InlineKeyboardButton("✏️ Edit All", callback_data=f"features:{pid}"),
        types.InlineKeyboardButton("🔗 Edit Buttons", callback_data=f"links:{pid}")
    )
    kb.row(
        types.InlineKeyboardButton("🔎 Search Movie", callback_data=f"search:{pid}:movie:1"),
        types.InlineKeyboardButton("📺 Search Series", callback_data=f"search:{pid}:tv:1")
    )
    kb.row(types.InlineKeyboardButton("📡 Tamil OTT Update Search", callback_data=f"ott:{pid}"))
    kb.row(
        types.InlineKeyboardButton("⬅️ Previous Post", callback_data=f"nav:{pid}:prev"),
        types.InlineKeyboardButton("⏭ Next Post", callback_data=f"nav:{pid}:next")
    )
    poster_options = p.get("poster_options") or []
    if len(poster_options) > 1:
        kb.row(
            types.InlineKeyboardButton("⬅️ Previous Image", callback_data=f"posterprev:{pid}"),
            types.InlineKeyboardButton("Next Image ➡️", callback_data=f"posternext:{pid}")
        )
        kb.row(types.InlineKeyboardButton("✅ Select This Poster", callback_data=f"posterselect:{pid}"))
    kb.row(
        types.InlineKeyboardButton("🖼 Change Poster", callback_data=f"poster:{pid}"),
        types.InlineKeyboardButton("👁 Preview Again", callback_data=f"preview:{pid}")
    )
    ig_on = bool(p.get("instagram_enabled", False))
    kb.add(types.InlineKeyboardButton(
        "📸 Instagram: ON ✅" if ig_on else "📸 Instagram: OFF ❌",
        callback_data=f"instagramtoggle:{pid}"
    ))
    if ig_on:
        kb.add(types.InlineKeyboardButton(
            "🎞️ Replace Reel Video" if p.get("instagram_video_file_id") else "🎞️ Add Reel Video",
            callback_data=f"instagramvideo:{pid}"
        ))
    kb.add(types.InlineKeyboardButton("❌ Reject Post", callback_data=f"reject:{pid}"))
    kb.add(types.InlineKeyboardButton("🚀 Publish Now", callback_data=f"approve:{pid}"))
    kb.add(types.InlineKeyboardButton("⬅️ Back to Pending Posts", callback_data="pendinglist"))
    return kb


def _edit_ui(chat_id, message_id, text, reply_markup=None, has_photo=False):
    """Edit an existing text/media UI safely; replace it if Telegram cannot edit it."""
    if has_photo:
        return bot.edit_message_caption(
            caption=text,
            chat_id=chat_id,
            message_id=message_id,
            reply_markup=reply_markup,
            parse_mode="HTML",
        )

    try:
        return bot.edit_message_text(
            text=text,
            chat_id=chat_id,
            message_id=message_id,
            reply_markup=reply_markup,
            parse_mode="HTML",
            disable_web_page_preview=True,
        )
    except telebot.apihelper.ApiTelegramException as exc:
        # Some callback screens are attached to a photo/media message. Telegram
        # rejects edit_message_text for those with:
        # "Bad Request: there is no text in the message to edit".
        error_text = str(exc).lower()
        if "there is no text in the message to edit" not in error_text:
            raise

        try:
            return bot.edit_message_caption(
                caption=text,
                chat_id=chat_id,
                message_id=message_id,
                reply_markup=reply_markup,
                parse_mode="HTML",
            )
        except telebot.apihelper.ApiTelegramException as caption_exc:
            # If the old message has no editable caption (or is no longer
            # editable), keep the callback usable by sending a fresh text UI.
            log.warning(
                "Could not edit UI as text or caption; sending replacement: %s",
                caption_exc,
            )
            return bot.send_message(
                chat_id,
                text,
                reply_markup=reply_markup,
                parse_mode="HTML",
                disable_web_page_preview=True,
            )


def render_screen(chat_id, pid, text, keyboard):
    p = PENDING.get(pid)
    if not p:
        return
    message_id = p.get("ui_message_id")
    if message_id:
        try:
            poster = p.get("ui_poster_override") or p.get("poster", "")
            poster_changed = bool(poster and poster != p.get("ui_poster", ""))
            if poster and (not p.get("ui_has_photo") or poster_changed):
                media = types.InputMediaPhoto(media=poster, caption=text, parse_mode="HTML")
                bot.edit_message_media(media, chat_id, int(message_id), reply_markup=keyboard)
                p["ui_has_photo"] = True
                p["ui_poster"] = poster
            else:
                _edit_ui(chat_id, int(message_id), text, keyboard, has_photo=bool(p.get("ui_has_photo")))
            return
        except Exception:
            log.exception("Inline screen edit failed; sending replacement screen")
    # First screen, or Telegram no longer allows editing the previous message.
    poster = p.get("ui_poster_override") or p.get("poster", "")
    try:
        if poster:
            msg = bot.send_photo(chat_id, poster, caption=text, reply_markup=keyboard)
            p["ui_has_photo"] = True
            p["ui_poster"] = poster
        else:
            msg = bot.send_message(chat_id, text, reply_markup=keyboard, disable_web_page_preview=True)
            p["ui_has_photo"] = False
    except Exception:
        log.exception("Preview media send failed")
        msg = bot.send_message(chat_id, text, reply_markup=keyboard, disable_web_page_preview=True)
    p["ui_message_id"] = msg.message_id
    p["ui_chat_id"] = chat_id
    save_pending()


def send_preview(chat_id, pid, reply_to=None):
    p = PENDING.get(pid)
    if not p:
        bot.send_message(chat_id, "Draft கிடைக்கவில்லை. மீண்டும் Post அனுப்பவும்.")
        return
    render_screen(chat_id, pid, caption(p), preview_keyboard(pid))


def _thumb_font(size, bold=False):
    if ImageFont is None:
        return None
    candidates = [
        "/usr/share/fonts/truetype/noto/NotoSans-SemiBold.ttf" if bold else "/usr/share/fonts/truetype/noto/NotoSans-Regular.ttf",
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation2/LiberationSans-Bold.ttf" if bold else "/usr/share/fonts/truetype/liberation2/LiberationSans-Regular.ttf",
    ]
    for path in candidates:
        if os.path.exists(path):
            try: return ImageFont.truetype(path, size=size)
            except Exception: pass
    return ImageFont.load_default()


def _thumbnail_metadata(post):
    """Fetch only exact-title/year TMDB metadata; missing fields remain blank."""
    info = {}
    if not TMDB_API_KEY:
        return info
    title = clean_search_title(post.get("title", "")).strip()
    year = str(post.get("year", "")).strip()
    if not title:
        return info
    try:
        media = "tv" if post.get("kind") == "tv" else "movie"
        results, _ = tmdb_search(f"{title} {year}".strip(), post.get("kind", "movie"), 1)
        exact = [x for x in results if normalized_title(x.get("title", "")) == normalized_title(title)]
        if year:
            exact = [x for x in exact if str(x.get("year", "")) == year]
        if not exact:
            return info
        item = exact[0]
        r = requests.get(
            f"https://api.themoviedb.org/3/{media}/{item['id']}?api_key={quote(TMDB_API_KEY)}",
            timeout=(5, 12)
        )
        r.raise_for_status()
        d = r.json()
        info["overview"] = str(d.get("overview") or "").strip()
        info["rating"] = str(d.get("vote_average")) if d.get("vote_average") else ""
        info["genres"] = [x.get("name", "") for x in d.get("genres", []) if x.get("name")]
        runtime = d.get("runtime")
        if not runtime and d.get("episode_run_time"):
            runtime = d["episode_run_time"][0]
        if runtime:
            info["runtime"] = f"{int(runtime)//60}h {int(runtime)%60}m" if int(runtime) >= 60 else f"{int(runtime)}m"
        companies = d.get("production_companies") or []
        if companies:
            info["studio"] = str(companies[0].get("name") or "")
        info["year"] = str(item.get("year") or year)
    except Exception as exc:
        log.warning("Premium thumbnail metadata lookup failed; continuing with supplied caption: %s", exc)
    return info


def _telegram_photo_bytes(file_id):
    if not file_id:
        raise ValueError("Original poster is missing")
    if valid_http_url(str(file_id)):
        response = requests.get(str(file_id), timeout=(5, 15))
        response.raise_for_status()
        if len(response.content) > 12 * 1024 * 1024:
            raise ValueError("Poster image is larger than 12 MB")
        return response.content
    file_info = bot.get_file(file_id)
    raw = bot.download_file(file_info.file_path)
    if not raw:
        raise ValueError("Could not download original poster from Telegram")
    return raw


def _fit_text(draw, text, font, max_width):
    text = str(text or "").strip()
    if not text: return ""
    while text and draw.textbbox((0, 0), text, font=font)[2] > max_width:
        text = text[:-2].rstrip() + "…"
    return text


def _wrap_text(draw, text, font, max_width, max_lines=7):
    words = str(text or "").split()
    lines, current = [], ""
    for word in words:
        test = (current + " " + word).strip()
        if draw.textbbox((0, 0), test, font=font)[2] <= max_width:
            current = test
        else:
            if current: lines.append(current)
            current = word
            if len(lines) >= max_lines: break
    if current and len(lines) < max_lines: lines.append(current)
    if len(lines) == max_lines and words and len(" ".join(lines)) < len(" ".join(words)):
        lines[-1] = _fit_text(draw, lines[-1] + "…", font, max_width)
    return lines



# Bundled premium water-splash background. Embedded so Render/GitHub needs only bot.py.
_WATER_GLASS_BG_B64 = (
    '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'
    'vP6vrvnnXXH06162gvqaeV3HFnug3pfGMkHR5aEwSOquK8+oKqoylqjrWVSWq1UtiAqWKFaWKFSWoUqspaV2oJFKjWu1WUq6jVXW'
    'aRHU0UMo6VdAVXQayQtFdZ1COrdauqdYZRqjKAV0WigidAjoqUEKxJC4VcyLo6ksGtFgVlHVrzchqbsrJMyupLq7glWeZYOBaERc'
    'MSzq7I6kzZlsecsVxlldjOrIZ1dqMGJZlcRdXclo4R1dAsDoQWtG7NGrIWFJb+R9g068juB0VuTTXz/pEx7fif2H5vwvL+59j5/3'
    'vgnnnvo5u/B9z4fwf7Zpw8fv+htvDz2Hq+1XNydeXh6ZaOT3NOmHP0dCGPJ19K2NuadlbMo6C1ni6+S3DsbxnTz8X0fRw7PL6c+H'
    'd9J52vIOryVrn38zZfePD1dRaxwbUjmrbRXD7acnTj3Oj6Vth8p9A8dvx9fHaMurkNx/YacvETr93bHw3Y1eKy6smHmed5/Y995T'
    'xPsJ24vY9j0XPnm6nnA5/Xyehz6eH9L1r2/NrXpr6fGrpuZaoXFctKvHNQsVqtLFbqW1QrWxQrS2sVa2KypLkCpLUGqupdaWqFSW'
    'IytXrBFYNorLNIHBpUrqnWltYVpYhShlLCtJtEsV1WtiS6g6uq1ZQVWVWAQtVR0mlDKqWSGkYwyLq5BZWpMQxlLEa4Zg4y6sk7K5'
    'EdWcRgzhnVwZgxJYMJ2BYSGeUsW4kNGbjx0oxZkdSJmV3DEkBYruXcPFlsW+diwauaOHHHFmXUDRe83dbHlGjFRo7cjGH5P579n+'
    'T8/0HJqrHn/U+c7uGub6XAwRr7t6j84tr5v6ox830XV85zeh1eY8uD3tXTnTLofPz99eCvRvw5za95KF4ca9n5V6DZn6vO93dzFH'
    'MxWi8vd5NmeuLHa50xktE7WdHmV49XWzY1KnP6POvAi22+bP06ts71830HmM9rLNGLXm387uYM+vnVeU+Z1r7X53z+jj7Hgvedj3'
    '9R4n13b4d8XX5WTm0Z8lGZdHY+q/PPSZ8/s8ebV3/L1pcmmNQdRUWWLN1CxXlWjrcolyjpW1ArW1ArS1AqWxGkDoCV2oOtXBSKyF'
    'VJbW0iWIytbFCtLK1SqwNEBE1WjgKlsUdaWKUsInRUZXaKwTRHQaKyjVZFShgtkR0mlECoSA0tkJkXV6iGFpiCYl1ekzqwFgyTOr'
    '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'
    'KAmxEsQlFdWlRwJFcJVJfWytWWkqWKCV2VgiOrVaOgKrBlddtaaI61QpurV1JZWSiOjESysFVljWtXQtFZQRHUqtHUayA1VWEtFZ'
    'VdSsoIrKUqMi1KOitFZZtVZTS4oxizK7hmVnEYGsnet6drVsixkZQ71uSSHeTOruWsrYdhVqmyypxMys8ntptUvZU47HrsBnVmiw'
    'Zyzq5LWV2ku6uUXDIZ1sRLFdOPGSliOaO6Oh3VpZcMqaQzUYOUCYWIUh/MvO8rq8f13BXp/Qef1fF5elyNcuHz+vk34+t1OV38un'
    'i+58P2K5+f1F5vT5/B9PXm14fYa/HZhfRfJ4sk31PS5/Gycjs805el3/AEnz5mvb+EHGZ+juV8YWvP8A0Dh+Nddn0XlcehV1q/F8'
    'tX7zu/FeotPtfF+e8aNfpV3zSzXm+g+C5+Qrv81WW3RQc5aL6HyG7Tn+v8D5j9Aw29bg+dYeb0/W+T7HnqXS4nb5tz0t/nd86et5'
    '2evK/rvtfj32H0PjkDZ9fNtQO5VXWkAYCJalRXGAIrBJUdGq0sSkiuoItiNVJYgV12oFauoV13VDqDBtUdC66raxIroxEsrBFdYt'
    'EsQ0qVlBEdXVSuiYV0WoBUpFZFaCBCIyDVWC2FdlZaCSKVWU1sYQydkclmU1DkGs2ZGc2NXYDsjKbGRnLsjPJrK3IeytwsKtSsYM'
    'kXR6ya2u1SWVxtbXaS7KwywZy7K7k2paSzq5TstsOWBhs6uBaOEcPLjh1ZaOmWBiowcqSQppAkfP934hzej67Jzerwfb8LjdPpuu'
    'Vz93nujlGDN7Ey6+PXdj0eV18T1muXlM+Lub8l/j/Z+Pi83c5eDbH3HK8z3oOwefdWX0Ts2NXL5z0PI8E4+j8j5ZzXr9c8x4tZ2+'
    'id/41Un9V1fIXD7CPIeKi/0N5b5PoR9V8357mWvb9n5dmqPrXL+c1Rt9Q81meNb+fv5U6Wc6n15eb6hzLeffzOPndujNycvfqbef'
    'l9ZR803PhU+jGS3Lbr/of8ufR+jyvt2d07PkVjTTJVtRiQwEWxGlDKFa2q5rS5CakuRqkWqOpLUapruQVSXIFKWqOqu1ApW1addd'
    'qqqa7q2VJbWhK7KlSggpUdC60sVOtLFHUllZSqwLVXQtEdVVaWVJorqNAyTqEdVpXGWWgYPSqcwxt1G5Tqeo3Jeo6p5RI6zcp3HV'
    'fkuzqtymc9ZuS5PUbkms+s3IcnsPxyT2X4xcdp+GzXcfguT3n4LOe8/AIegbzxI9G3nWU+jPnpR6Wzy8H6x/HBHtW8OE/eP4F0e/'
    'bwN1L3b+Geo9y/h7CPbt4mxHsb/FMP2reHI/cHwwT96fBBP38+fqH0JfA4517Hyvh6PO+x93ycnl+f1PX8/ynpRXDs9wnt+q896z'
    'LT5B5a1dJ8z6GrBS63L7fV0zx+X9Bj0w87X7LxQ6h73tzfhu8PAi9Fzk5jX0YeJ6z5+TV6by71LW5QtmclaK2rSdQQavZTKayp6n'
    'R0ZyG1q2d1HlF9Jw3XSPM6Uvje3x6Zv3fzT6/wDI89rPTfOuzWf0/j+b3RpZVR59T7LwPrsE68LR5a2ydjFXpz/ob2P5T+kdfzf2'
    'UfK8/R5H1xfktbPro+PqX9iT42gvso+NQPsi/H2D62vyexx9TT5lYL6Mvz1qPe1eIjn2iePKXrE8uW/R1+fjfdTiAOyvFUfZr5Na'
    'rr18lCusnJRV1146uuuvKSL6ycpC+svIBXWHKVPqpzQn0RzlV9Feeo964FK3LgEVvXngvoJgVXvTEpW1cYmti4g63NxmzrsNxg57'
    'jcI0u6eFYHYbk2PPotzrRbWxWOdC1sTYag1dZhqZ1rePe467Y9+nMr7tbw4zd2xx56ehrS4C+hZPzFXqld+Tq9fROnkqPXVRt4+n'
    '2Oed/IU+wyx0eXr9FRO/Ebqya5ujXXUi/PHHR1cRry9Bd5prx9NPOhz6U+XpVews8RSq9+3zrYj3NnGDjr+HGLD0TXRMfQD59U3p'
    '9h4vsze3gbMJXv8AtfO/XZ32aeJ5qa+m+B8znpex8hTNM/T+6+V9yYfgez4NPX6HxXAF7Hw91VFl1mK42fVvjrpfefm3lb3DW9IV'
    'nw09ElxwNXQifLt31S+T9C8T1o0z8/1uiXxV7flrjD7Dy11HtPAX4h9jBUzU7fA1Kvpvi+mMOjxR9Jy9M83o+Z3s9PM9zV5zPRr/'
    'AEXMl+bp9D1yvm17aNsVmXTWPf7XmL9+Lo59gvDIKjDc5cjOpONCuyOVZS6ZwXPPSBfedLbLXlju121lns1F45W615HEv6y3nz7N'
    'WhLBZu13nyT18Is5w8LPq9TX4Dm59n0uj5msb/Rk+cla/RT850Ne5r8jqcd9eXa52pmIrUrCqyUBO5UIOBe1nmphYl6CKudN4Kwz'
    'Tmm1CUTp0bMr3hpi6HNB01k51vrVVLaE6xcSs00keNdyjxV66FdJRDW98SzXY6fkkMvofS+Si8PslnxfU8PrqfMN9x7+75+DP6U/'
    'zW2p9/k83uefSozaqddfRuHwh3qprkTfUzJVpyzpRm0vGvKz9WuOjkZ/QFaeeX06Neet71Qccd3NGlN2Pqxty9/T4DL8Fmas66Wp'
    'y6bL8IjbsauBnjX0mbhxltLoD20QdcsUqoxIbpsoZZdlGmfa6Hj+rleziNntViwsFxtayarbay73b8wFOC7T2h8L0m/x2nN2ubVX'
    'WQ9J5X6Blt4r21vqo36Pkfb+Rz3+XdhPdbcvzHme68gzG7VMv6XNqDf2+b1ctcEsyRb5hqZx+n0/Ty6fW/PM2XR7fg8d2uLyPTcr'
    'WMGXZRrjVV0995cHX1rKzz9SrRrzdnmXQy5iXtGou4uGb9fPHUE+4HkaXPudHz97y+hJ4rRePtt/z6Vj9Hb5hQ5+tV/Hs0afY8ny'
    'OTr9O5nh2W/pOXgeOkVXmdci7gnz16IKwNsgsj6iRQ73VFB2WVlgPT1Xnxj3XM+C/XjnnXawymyyVEtEMi1cbtty0qevVyKCulkx'
    'JHRpxxY36K+eKv0L+dYPQP54vL0J4DC7aclmui3OCfTPNjXUflNU9NuWxPUfkwOyeNGu0vHIdSvA6WkVxjU3srx19B2+SncM358e'
    'gguBO+EuLO0Uca3pqzFbapLmsVTvkpH2rPOUqvXL4+tL2A8cFXqm8gqr1c8mFfq55MzftB4uNexr8ja59O3ndBHZyVa7jmT6f5vD'
    't83p6GVVKuj2Zrxln0TS6+S5fqvBF4Ke2eo8XT7Olz5ev3vJJ4fb6uZX53H3sNLl1drQLz+vuXVPDbt1E8W30aNcbXptqcdW7Sp5'
    'S/RPGI5vs/OXMz+58Z6nHo28D0nnsevgaNOzbn8VX2Dpzca7qi88tPbry2q7fC1qnnq+ry9/z2v6zyE/L651aPJ09O6p5ObV2KXi'
    '5qqrPnmpdeb0N3JF8nYfzeVnq6vJZ419ZR5SR0+ko5+nLWV+q+erXszkYQ9JX54h6FvOwXpG81GvTN5gEeqs8k1T69vH2VPrn8jZ'
    'pn66zyTvL1VvlDWXq7/IO49g3j2cetnk3c+mXz1lz3DxIPurxIztJyJJ1hylK6qc0yb0yOU6G1FCayGGboPnr0gznDoqnzp0FVYU'
    '6KhhO1FWeMVVcsiKpcQzi9HdUdYAUUq5skFss55a6NvKYXVbku46jcyys+o/Mdx1rOVe8ug2O28rUt0C5ydm5z5ur11gvEp7wh4E'
    'fQFDwM98BeDnulL8OfcSp8RZ7JmvH2+uYjyVnqiLy7eqcjyjetcnx1Xt3DwNP0Vy/l9X1iLT5GfrZl/JD9ddr5FZ9aLXyan65mNP'
    'M8z6J4Pg+j5nWTS509nkd6NsWbv65Pnmb0PO1y4l/Rovn5GXr57z9b5rrZSH5Hp+U45+L0eYPK099Y041nbOscfR2OlWeVe7pJ8R'
    'Z6U1l5i30lIvPVekRPzh9BnV8L6b4r0GXV9H+fei81yehlz9PidXBwd27Vtx8/L6Clrj327lXGo7Umr9fS5/N3bz520c5fqaGvKn'
    't3ufIV+oob8ZX7As8j2Ot2r5OQ3rH28zxz+sUnys9SjnzA9CjrhL3ALhztCjgV+iWL86noKyuIetXN8qdJR82dGseZ7I0tily5Rh'
    'GAtCPBK0jCREQEEkKoMK0buSsK3aiTVgpQq9c9U6aEzVq76q0WliIi0KFZ0VLFLpjqmoiqikWbiMiaDfGc8dII5y9IS+cnRBfMTr'
    'CK4w66lcidcK+QvXBXJnWZPkDrwnkTrkfInXYnjP1nc8l+q7jlWdE1OG3U15UXxnFtmZ6z1Xc+XHVfkEz7VnCap9A/nS8/THzDOf'
    'UN5Uh60+Pin2b+HUPdP4FWfQm+coq+lr8zrh/T1+XoV9Qb5VB/V58ruZ9PPzbQ8vfr4jVUdzPkK3Z6XnbTt5hmvQ6fMuq7ebA1Tt'
    'mW4zVbF0xvzNBTL3MY+SelQZUvY1zTL4Kka0m8i7LHXOHbZVw6+7zQwh1mgxZulr7kV65aTYRLzIfQJZZkJudNbXPp04ZvRj7erD'
    'u87l+g8Mfla+hlZzF6Firkr3xa4ezetZCdzbfF5seuesPH2erBn5ez0hU+aX1DC8pPYM14ue2I/Cz29QvFD2YdeLnsYjx6ewQrx4'
    '9fSq8qPUVD87O/G+Ae7A4Z7kDinsKHJbpqLnzcrMk0VpUx63YrZJta3RbJVYi1qrvVXnTUJrIm1SsU2SVz16INObN8T5w6QK5s6S'
    'j5g6iquZOkEc9OkpWmNNOVY8QkeIqS9Ssyaq50y16ZOmNNsVYZujMR2wWNtjixHe1Rgbe7XPt22meC3dbWWB+hZWPPs6FtZ823oW'
    'PPn277LzwzpMs+ZOqWcw9GBgfYwsdumys6LL2c5auhWLnU9SudOWvUZXyberqFwp63W48NV9CrmvnFP0ah188r+h0qvBT3Kh4g+1'
    'rp+NX1XGz6+e+rRn2crRb1J0wXeyzxp4vP1+VeC7E0VitWuqsqjZnubq0iZsqvJt0VaHBvz6idmXbkKiW0uNkzVD10ZqxaXwMPbX'
    'mql6HwoPdnqqNDMlK06x5MldRMEZv0cuy43V01p9Dq+csz19Xi86J03VZlp9yjAZuu3C1TtTLHn6fr+Mbbz/AG2fyFSz9TR5isv0'
    'y+YRX6o+TgvYW+KjXuT4Z0e2q8fCfXnyBD1s8na16ceaLPRjz8b7icUI7M4sF115MDrTlBnUXmxPpDngN6YoVrXKg9iZlK0nIs3q'
    'GVCti40VbhgUvemBU9689R9FeckV0V5tZp1V5KTp2E46q+wnGSdOyOLFfXXkRPqry1K9SUbbzmikRgjgyQRIZqQsJS7iqNzOaWsY'
    'K2sYSOxpRoTNmR3BdHeb3UFzqfIznS2WE7GxRrdMURtmKBqXKg9kxxVsOEs3HDGt8xQe2ZIGxsbzO3byrnPb2eftfP6E8J2dccgO'
    'ew3HsF1UxqPRmqzFJ5/bzMfU0bON1+T29lfd42e9mXLk0zMfU8ehyN/P05Tro2acjc7qV3GM9N0+PrvtQLDcnz8fTyFVtV01WXP0'
    '8dRddrvrPBl7tKXm6uxiCadl81z16Fqu3L6LmJ8rl+i494znem5KefL6DEViu010JWQ4bdi68a8vP2aI6fMLqoTtNlbuvNroHzku'
    'ys7nc8/6zXysdXTR83JTqVl8yvqIPljpKnz5vU0yNfYPJXfmVKj1hJFHCsbaLAMWDMWCeIEPKoFgqAXikDtFYHaKoW6qqbJEHEYD'
    'rS5JdCaVW2JdoV4K+iFpzU6gVcpOuFXIXrhVyJ1YnyF7AT5I61Y+avUCfMnQgb2rOvJdK4K2IaHiwlmrhN0qgrWojnQ2aC1TMWtT'
    'ZIGyZFS2vgIug/KLOrOXA685JF1jyHc9WcuE9U8oi6k5rM6E58S3zDGbphg9pxRrdMUS3zBBdCc6D6b8mNdq3gML0DedLn0jebIe'
    'knmo59K/lwHrl8nA9RRwIq3Y6M+fbq1cp8uz1lXAk10MdNd579HIvc9O3m2Vz7rOfZpz7Luba8+zbybhbDjYNVVNQ7VqZMbsbM6A'
    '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'
    'frJf0/l/Q9Hmdp8OnTgupeisHFccQ1s6Kmsdr0lN61qdWIgJZJWDIFCJEKIKlRYs2oilBCicWIOCBaBSpcSJNFRCyQCghQYBCQVk'
    'LCMkVFKjWRSoJI0EkVySFLW6AJIAggxJAqat50JEc2GthMVYTNXGrYhBoC2SsE0UikIE0UsMDEiMCYSSQxlRDC0WDtRxYKMHcxoz'
    'gPGMwXZwrGxxW5dpbC4CwMSHWxwWDOY9bEWsjku1NjGUwK6rK1VObVz+b1fOep8p9D4/du+afVflkbTTVs6eDD016enFXoNWmG2O'
    'zlNK67520KxneFWoqz6qRV4+hzFsyUPj3tSuRT6Cq2vTGXDXpxy5HrIwQh2rCbVkp0Z9VU9FO/Huno5vL7HJnV+d1eaq0+i4HVnT'
    'BztHPvPR1ePvHfjuyObOhyds19I+d+38Tw+35xtNHZ51F2a6Xr73A3Vj2tHLs15etSkviYVV1lc+Rx31V1s0111DvlVioCtSXWtW'
    'WLWqq1K0LuSpSrVqWXYtaDtRUTda4aOFRVYqqW6hVRNaJ21hBuqxMoAqZApRUJLsVAUygLQmuKnErVOKoNlgCRQNokVNKo3U9Tw7'
    'GpdjlS1YUJLEFy0EEz1sDEEJDAkkYZIQbK7XJV0ecYsSrFhK0apDFqI4sFGAcWFHeZZS5d6nIeyqx5vZXYJ2VgYpGrGocm5qmcll'
    'Lmx67BI1JHYaoNhXVnuePt5HN7GP2flvQZdWzxfoOI02ttXT5mbo5N14jLroc9EyQ305btuPUaXIsFaOLRVEWYtdC0511gx9PFj3'
    '5nn6So11notzPpyWzOHOmZYGmZ4noOZpdyHOXds5tk6NzNec0tw78wzdTWtc+e8iz7sGst8evGIb+fqh/QPGeh85zetiya8/T52C'
    'wxU0rpK7N/NsI71/O6JKZny6ct7Y69MenTSFWisZg228/QrVM1QtIxxzqShS9KUIPQlKJ6FzBXpXOirWuZR6BnUvStCS9C0KVetA'
    'T0LmirQtKp3CglWimKrAilWGiJ3LWpVq11p3SgFaBTBOKgFook1ZKSOxUVU4WASJU2Gsisal0WNU1FxqYiw1kTvUwM9RE7VODiAT'
    'wFqX0ly6rHFkSCsaoOb3zOy+UlzofKwtDZmJ0vkdrU2VybznepvfO5nqfLZWeq3JaBlKovbK1TrsxWOdT43FqsxsnacYdbJjK02Y'
    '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'
    '/BBpSTSal3tGVmoVpmNcjzHox6sGDAng3fTDYZdfP8Qx9vUm7iv72V246YMGOuPTgwY646r1X6SNdz/svoRByY9KoR7YT7+jHXBj'
    '2sdF8EtqKNG3GSlalPaVK1KolirG+NWbb8bZ26pA3ZHZ4NSc7ToHWJqksPuY9h68if0Ce8nrx0je6NZrciutpZ1Gxp9Ls4fRJljK'
    'FSVzLFZunur243I5m5XQq1v2OF+yjGtWNtvYkeoMUsXErmpaZVvVtM1N1ew3Dk6J6cGPVdrxwlfT3P02NcH39eOmDBgwYMenBj0Y'
    '9leuOj2bmw1WxC+Tmc+xtVPRjo0cnqx6MC+29yRo69vOwt2446LVn0+z280mtRaS9fi+OUj1WW43V9LvSNr2HcOnWLlRs9aa9Spx'
    'TVlqTytWV/I714/rE9OPZT2vKomE646Ij3yalEtKrR1mFa0lvuXrE15TrPUs3IK8Udmr3CudK/mdFFI9yyR7e21Cu9X6dK/m+INO'
    'TTrGivdLT9vHSfPHPFJClWdHRZyIbHKIrndMGDH4uDHXHTz6MCtMGCemkjoIOBn4GBHqxZ7POYPsRWVpHhYcdcDWq5bNfkjqXoKy'
    'RVquoxV4p9PK9Tt7WoUXanb/AMfZmvy6XZbqM8i3rnNAq2nV2SLG93lyrkwY95fdwY9zH5CenHXHVPHpwYTc9XPOCKVY9M2z3YW0'
    'EsWrNea9oj5GR6HsbYZZRtapkYkfJLpc0MywSulrTorPjD9Sn8PqstZfpX7p7bmZFdmNjdqdMeynuLLbsXIHOf7Tm7mxZV3SxGta'
    'NJUcvtr6VMZRrke1PRgVi4T7Y89URVJ7OHXLFe7Ql0+a5HPo1h0SRrXhe9XL0Y7YJqcjYmshVa0aVqlWrYnVsMcZMxrHvXannHuL'
    '/bNjVWp+Agv1NlSu+NHO40M9P5mY6O/h8DoXyqmpxdxV+Fnt0+o57Z5PYijdMkzeATyY6bTHqxjq57WJFYt3EqXO5kxjrgwY68K4'
    '6yVWSLDGkLPawYMH704mJ0sXI64upxMGStkTPsqnVVQ3PkLdxIY+rXI9z2K0X9NOjvtLbhgSNZbj1sJTjfJ4lnfUtSyTyJHbtXI8'
    'YYqelJlrtb8SuefOZnPmsd1Xaxd6RoyGUX3V/rk9aZE9aejHrx6WtXEvFZmbyQOq2Uaayzmr6HSfXmT1J5JlbCXp2y2mpC5moaK2'
    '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'
    'pyxKZTPNHuwqEsp20aNS1E6StqbJi7qyUyb4zRip8WXbDkj1+0VNA1R5F8MR5d8N6a5zdJ0mA/8Az2EjaF1stKtIN0JWyuttqpLf'
    'WmtKVr7LUkeWbSU2N+J9Ocrde09wut0WkvxXRRzdWt2xnw9Z1B1WtHE/VKqVm0IVllkc6aVqN3St814IWDNynHvI4diul2HaSvfH'
    'E5pOwgndXfOk5I9lF0borMckD+SCOOKNPQ9273l9S9V/t0/HT1bFQx6I0yuoVG3kkodi6CR1mtK/uNPnTilqT9tE1d0UabU2rIqN'
    'ah+4/j/W2OKTV5tUp1YrT44kZS0STtpNKhcyL4d02AbomlsdHbrVk+bHzJm5dSjJpKcq/LaiIxi1kr2rEialRr3nVtB06o52k6dc'
    'c74Z01Sx8NMqMrrZvvs/C7IoK9u7o1iTU5LI1/dJLfcx0XzK7aX4St6g+L4Z0mgkS1oDksSiRqp270fPHPGST3GNm1awxa+s8rrF'
    'OZ1v5vPYdVoROHaGrpb9G3BAkeoRQ0Y68ozT9Jej/hbSJCHStDjIaOnxJCtfMssbGPr701Cs6y2Sy2Bth0VeBNbVWwfECLNPPAsV'
    'KVVvb980LXTuSqxoiYHIY3CQNabXZsabG9YKL9vLvhfTiiZEsj5Mepw5E6L7C+yv9Cnvp609lPdT1YFXPpTxWjairqFXdLC/5LZb'
    'Y2LYvJWs6hafA3RNcbNFlVjiGIIOTJO7vrk1itoGlwdzqtmxp0cTopt1WNY4xK0ciR01SN1VzF79iSd7UenJWaTcB2bJoV0tNkVS'
    'aNle5YZIlqN4tes8sUHoaoliOhotiNkXJCqX4kbJ28LpotM02NI2RQsZbe5O6ZmXU4oXu1iZ5JauvK77CFWVyywXI22JIeY7FskM'
    '+mNZL3aRtSVvI27XYkuoVHTRaxMiWL6STTV69iJdIQZpjNzaEML5ke4k/SJdkjeaapXs3Z9SVjoKRLM61OiwucsXcWNNqbKzopHG'
    'n0nyvbGkaYMGBHuRgu3A+JqqnhM9V9jHvL1X3V/qcepPeTpjqjV9WNqQpDMsVhe8x4b+xPpMGrwvtFO1JA65CyZZtNkljhpz6dJR'
    '1dGV67myMZ01jUkow1JWVIqTV1iTUdYfTjjt2LBp1paj26rTnJNYqVx2vvnHTTyqtfcixbU41JPpdJactKC3LC2tqG9jXosskCTT'
    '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'
    '3NNjeQaQyGazeZUWXV0tQTX98rZ8ujXKSqnPTe+Fm7/jQ7LGm0LPdVvVj2lT0r6F9C+lRfYX8Jeq+4ntp0T0J6E9xBPSnowYMCe/'
    '8YWTSKiSKlvNm3Xba1GWJtSKV7nRTbVc2R8ZWtPtRSVed1iH/kLTTgradxXNXZXRjJHRpT1JlYb8QslZDPVlR1arOl34XV66dO7T'
    'Xz3VtV4o31Z2IyMngq2pNLgrafDrXDs0/VVpyJYy3u3NclmCNr/iGlGs3xFVjRfims4k1uvs+erI2OW46WrFZrI2WNjrVdJJ36jL'
    'VbF8Qu2zfFD2pPqUliebUuUdMjnJp0cDZdKdWhb9UjLisZX20Kmo23TyxV14bMHCmoL9UsSQWp6zIVduZIje6jha5kdN/Ek0L6rv'
    'hawkmm/gKL6V6r6F9Ki+hfYX3l6r+Unoz1T0J7Ke8nuKuE1q0uoapDZV8Oh6ey5e1arRgu1UmV6t2uuM3NjwyrTV23t909zLnLf4'
    'bNzUoZoYaCXY2VWWyw2OAq1opWLWaySSBa7KfxVJUlW/pt5s2sNqXJNZmmVKtlY2xqxrbkED71+e4Vv+C5LOoXXtgvKva6jOVdEm'
    'cr9FhhP8fR5a0Z9aSbc0fXkdJGt6sXbzrFd1dZkd3dZnPKjHOWQRGKrZ48yeH6fbZVs3L62ZV3Rkdjji7uws8mYD/Irldr9fuPSv'
    'Zltw3c91u7qtlssbbKlO1tljsNklS3zQ/BdnZN9zBI9WjHb/AHV9a+2oovVRfZX3F/DT2k9aehPZT1J6U9/WrvZUPhzRmS6ToFSq'
    '2lp+ux0X6rPJeeiI9ZF3OtOc2Ci1bcl2erA173SVO62H+2vJda1k8yNi0OWvK2Z6ufzOYQ605hY1qOVjYUsth0ZHs7KFSh8MRcd1'
    'Yqbo4I9UZX0SjClp1HkdFXU+c1GVf0VKzlic7Voo2u16NJU+KE3P+K41jZqsMqWVqW63y+ostqKnTnki095WSBqxzVs2Y9MYxuo1'
    '0G1m6nMiPrWpZWI63JyjtjavnFHTJrjYeCSPU0pMp6fpjZK7tUZXtToqrse1dYprWsZ8wuy5GJsgw7UNKtObYo2m3a3Gopj8hfWv'
    'Reqi+yv56etPaT0J7qejHVPe/j4r1bvLdm3qE2i13cNNrI7c/dxkUViVL1h8Fm5K+Vul0rCadQrpyt+vT5ncUnBU7aStxuqV67oL'
    'FqLT4Ve1RZInG9iucqMILPMyS4ja9O418ul2K1uF1uo+bVpHafJPrtyVH6krBbO4c5rFSdMvmXPJkyRS7ZbcNF1flwNtSCXcE2ry'
    '2mcuB0+RZXHcOUc5TTddm05L+sd6mm6ZJq5arz10Yiue34V1BY6dSvUp3J2abWilfql7vY9NfU0+xesa7UmrPS05zm5nq266sWNV'
    'VKm/MsiskjsRNPhnV+CfcuPdX1r7K+hRTHRRfWvRRfw+ZDmQ5EORDlQ5UOU5TlOU5TlQ5kOZDlQ5kOZDmQ5kOdBJkOZDmQ50OdDn'
    'Q50OdDuEO4Q7hDuEO5Q7pDukO6QS0glpDukO6QS007pp3TTu2ndtO8ad6071p3rDvmHesO9YJdYLbaqR2tqd4w7xh3jDvWHfMO9Y'
    'd8w75h3zDvmHzCNT4j+IUrQUa7rE0brVanb1Sw8fddHC6/Lmlq1mODT6TtRtf45WcVa89duv3VsRXJXFeSOB1K4xbNuJLcUCTQFb'
    'V5qyLAsxJErJLEbGORrXCbt3yqWKvUlbptN7JVfFdkiWl8YWoGyfEkTR/wCoIh4yiJjCCYUVMdFXPRU2O+yQu2K525WReVWrxcWR'
    'ybVU8qUdRm01bWpusMZ+7Q3zb0Vjob3+/THxUZWVqklml2mnmrvis2odFhU7l2izq2K+21G2siSrLHO5Iod2XVrCxLoXxKlmHv0x'
    '37Tv2nftO/afMWnzJp8yYfMWHzFh8xafMWHzFh8xafMGnzBp37T5gh8wafMGnzJp8xafMWnzFp8xQXUEPmKHzBD5gh36HfoLfQ+Y'
    'IfMEF1BD5gd+h36HfId6h3p3p3p3qHeHeId4h3aC20O7Q7o7o7pDukO6O6Q7lDukO5Q7lDuUO6Q7pDujujujujBgwYPJ5MGBEUwp'
    'gwYMenBj0eTyYUwp5MKYUwphTHq3IcrTuGndMO7Yd9Gd9GJcjO7jEnaoj0XomBENptQwiG5qG9hyRnLEc8JzwncQnPCc8Ik0Sl29'
    'FRrzTPsTpcfUnn1aStpUNxIXTTZXR9El1QtaZp9Wxpd6GtF8Oa22WxrMiSQT2ZmWL7O1k0zQLltbuZLcEj5SwrdDko6bLbIdOV0b'
    'qneVXIufheiltPkqWF16pXiqo5d0910rGkMTrD2aPO90nw3e4Vy0bK1sKr9I37vTYuerJGsYjkFGuwr9TkmhfGrCCR0bq1F+rkug'
    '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'
    'qZ9GTJkz+Ln8JfzsmTJkybjJkyZM+4noQT2s9cm43G8c4zkt/u0R2yPV3f8AFcR/df2qRL+lC/8ATTyJ0UgQVpAwVhsGswNTC5Hv'
    'wRvJnbXsf9O/y3yqu8q7xnIxDBg2idMCt6IpuI1J1+tV+p4x+EjXKweUld9UjvNeT6uTKyPN2XbzTHf8qZEkj1BP1HDfMCfeFSPw'
    '6H7KviNfDl9KC9cmRVM+zkz6s+vPoz+Gv9Wnsp6U9CetF9C9Hr4Yviyv6mkNV0est21FI08qn07cqjMMhb9LFx0wbSFptI06YEQw'
    'YJE8sd5sL5Y/6GyZWMkX6hGjE8GDHoVDBjpEni1/s/7v+zV8Qfesv0zO+uRxCuHI/wCp7hHfVuNOfi1I/DL/AJfIgz/S0hX6m/vh'
    'dgeviF30qpkyZMiL4VTJkVxuFMmTJkyZMmTJkyZMmeuTPTJn3M9M+1kz7WfbT3cGPYRPRgx6UQwYMGDBjpgx6EE9Ki9Jf2xr4n8y'
    '/Drf0viL9ip5YnlEGt+rb4YmGN+5gQj65M9MdJlGL9Vr7MX9ONfqh+0jfrRoiCdNxuMmTJkXrGn0Wk+rGHyJ9DUIUInYbK76nkJn'
    'y8UUpL+vKvi5/slb4Z/r/mIyRyjpfpikEdnoq4NxuNwqmTJnpkyZM9Mm4yZMm43G4yZMmTJkyZMmTJk3G4yZM9MmTJn0565MmemT'
    'JnpkyZMmeufTn8BU8uTC9MdMdMGOqGPbT20+y/bJkyZMiE7voavhyfXpMqxx65ZWSTHljBGiNwIL4az9yfcQb4MmTJkyZ6SIIn13'
    'U+mP/W3w+BExJ/sb0yZMmTJkyZFMn3GO+mby937n/sRoiYEXDXeVchF0epkyU1/XVfqu/wC6ZPCJ9OCMVRHCu+mBwiiKOXJkybjJ'
    'kyZEXorvKuN5uNxuMmTcZNxkyZMmTJuMiqZNxuMmTJuMmTJkyZMmeuemTJkz6M9Mmemfyn/ud9/Qn4SenIi+n+Hft9O4md9DXG3J'
    'TTDdTdmZvlzWm3xgb9nJ4Yn1J+4QQRemTJnq8Rv1ain0wp+mxPqiXDX+XIZMm43G4yZMiL5cZNxv+lyjh37E6OXCN8jkGjlwO+3S'
    'su2WWYuLl7vt/AweIorvphUaRJuP5kXC7jcNXJkyK4R4rvCu8q43G4yZNxuNxuNxuNxuNxuNxuNxuNxuNxuNxuMmTJkyZMmTJkyZ'
    'MmTJkyZMmTJkyZMmTPqz7OTJkz6v4k/e70ZMmTJkybjcbjJk3GTJkyZMiKZMifsybjJk3G43GTPhy/TkyZMmR7vM7vDBEKf21L/f'
    'Gn1MQx4wN6Nb9WcO3GTIjjebzkOQ5DkNw1fNz60ibhuzyiY6ZNxuNxuNxuNxuI1+qT7Z85Nxu6L+z+SQj+6i/d32cvjpF+58y7JH'
    '7hXeM+MiKOURRXeInDXFTyk8eySz+/cchXeZ6OUyOf4VRVNxuNxuN5vNxuNxuMmTJkybjcbjcZMmTJk3G4yZMmTcbjcbjcZMmTJk'
    'yZM+xkz7WfYT1Kvn15MmTJkyZMmTcbjPTJkyIpkR3hVMmTJuNxuNxuHO8bjechvEd4kf9crspH+1Co769QXM0f7kU3G43iSCPFf5'
    '3iPN5vFkOQ5DebjcbjcOfka/BvOU5DebjcbjJkyZMka/VK7xuMmeu4yZHDfA5RTJnxno1cK6Twqn8IvhTIq9P4YI8pSl12JLHkUU'
    'gdhEf9eSRfO835FUVTJkyZFUybjcZMm43G43G4yZMm43G43GTJuNxuNxuNxuMmemTJkyZ65MmemTJkyZMmfYT8Ffyl9lft6Zf3O/'
    'bH+1PvW/fd/3Rff1L9/QvqTqns/9esf75f2+w4QcO6fx0QcL0/heiiH/AFb9iAsLmSx+1wogn7sknoX0qKL/AF3/xAAwEQACAgEC'
    'BQMEAgMBAQADAAAAAQIRAxITBBAgITEUMFEiMkBBUmEFI0IVYiRQcf/aAAgBAwEBPwHosv8AAssft2WX7d9V+5ftX+DZfu37t+9f'
    's30eTx552WWWWXyvrrosv2F+U2Nl+7Zf4V+ziyaGZs0Zrx7tl+zZfXZf47H79jZfRfKy/ZsssvnfKyyyyy+myy+V9CZZfsWWWXys'
    'sv8AATL6bGU+tka/Y2v17l9dlmovqsssssvlfO+qy+q+Vll9d9F/kWa31X+PBanTKwSWjR3M+LadD5WWX+NfNPossvqsvnfK+a/F'
    'fuVZ4LL6r5XysUtLtEeOyIyZXk7sssv2MePWZYaHSK9yiuiyyxP20+q/fv376MbivJlca+n2n02VZVezdF87/DsvnfXZf4lj6UrG'
    'q9uMHLwS+kvovobF3P8ARo/svowZI4u7M+bHkx/30WX7V+xf4F9NmovoX59kMrgSm5vovpjw+SfhEk4un19uV9Flllll87LLLLLL'
    'LLLE+Vl9d8752X030r82+m+bZYqfkw1r7mGGmWuUzjZwyTuHXZZZZZfsX7lifXBW+5kjFfaLqsvpTL5osX4V+yoX++hqvfv8KudF'
    'dSf4NlXzXSmX+JpfRfTZZZft2X+FZfOy+iuaLL9uy+VmPKokpbsrGqErHjSjdll81+A30a2J6iXZ9N82Wdv2NJeOi+bfK+j9mOW2'
    '7Jz1yLLL/Jv8CEnElNy6FzX4N9CdEpan7HDxg/Ks4lQjL6emNX3JTxuPZHgssjFz7IhwM5d7MuGWF1LlftXzvosssssvrornZZfs'
    '2WVXkUHLwODj55VzvmvdftYkm+5kSvsLh242PsWOyOaUPBd+eiyxRlJ0jJjlj8jfLApJ6kQy4LuTONyxzS+k0tjg156L5X+FZfQp'
    'UX18MozlTNrD9rRlioSpdSddyWXWYpQcdLMkoKOlMRjj37mfHFLtzT5Iv379lZpRVF2+5lcH9puNKj+2Js2MmnVXRZqa8Dbl3k+S'
    'PHPhX9LcV3IxeTE3miPzQ+35KZfTaK5qTXg3pvs37N8kyy2zS+SF79+3ZZicb7mfJhhj+3uRyb3bSSzQh2UTDNTx90cZwTUtcB9v'
    'JfTwzhp7mbTfYvlGcoO0yfFZZqmxeR+fxMPBPKrbM/DPDyornTRfPA8Sj3MsouX09CZZfQu/Qua7Dk3z4dx1fUNLvb/Bvlhx7kqf'
    'gw7LntM4vhdruui+b7+TBkWKVs3eGyPVLsRz4dPkyVkh2MvA5U20R4fJLsoj4DPV6TRNOmjuWYcE8v2mTG8bqXK+hD7fhXRDiMM4'
    'aZnEZsbWnH1NyfLHFzdInilDyeTvyjHUZMKj4fNMvkvJLh5xjq6l0pif6ZZ4L9p83zTaMGbHj7vycVxTzOv1ysvr7mDO4P6mYs2O'
    'K+4jkgu5mzzi9UTIocWrqmZcUscu/LHxDxeDJklkdvqi6ZOes0P49mL0uzLmU12X4OKbxuyMpcVLSx/4+ce6Z4dC8mSafjnpZ4MW'
    'N5X2J4ZY+7Ex8RNrSY8M8vhGTDLF9yO5wuGf3UZdGnuPpQmIu/Zft37LY+5wuncSmcVk2Ma0IXFT1Wzgcqy90ZuGhmicRwOTCx8L'
    'JY9Y+eGr7mfTXbnh4WU1qJuWBUx+zsya1Iaa9rFlxxjUkNrVceUccpeCcHjffnGbg7RLicsv2amXzTIcRBY9LJ+exizPF4MnE7iq'
    'hC7ukcPjliX1GeeiX+zwS4j+KIcY4ruObfcvqRFN+CmuS9h82PovnfVGG46OH4bB/wBs47DjxSqHKDqaZW6laOIjwnDK5R7mHj5Y'
    'p2vBw/Gx4hdjI9ztI2NEHpMkWpO+i+fD8aox2mNbmP6ia0uuvFov6x+exuSqju/ZSvsODiRekbshllHwSnKb78tPOEtJJ2J9NWQx'
    'yb7IXDTvv4FGOGP0eTHjk1bM8ccvpkT4fR45XyXViyKJOerkvcvpsvrjLS7MXFRh3ruZcjyO3y4bFqmmzi8zhBSQuMxZo6c0T0nD'
    '5Pqi+xw2LHB6YIljhXklqx/b4OOxKS1rrxw1zGtnH9xkepih2vprlXt/b3NTfke3o52N9FkUn5JUjGlN0Siouj9mOLyy0owcBFd5'
    'EMcI+EcRHHLzIjijP7JGJuKqRxM4wfcnnvwXfNC5XzX5TL6F2NxkOPlBaZKyGfh5K6ofHRj9OJH/AKWXwjFxm7DS13NWvHQ8aeKp'
    'GeKi+3RDFOf2jxTh9yItxdonllPzytlWVRi4aeXwZMTxun0QxOfglGjE4L7jLpb+jlRRQp6V4LseSDhVGiUn9KHgyr9Hf9rps4Lh'
    'Vn+9HG8J6d+O3LQ6GtJGL8kOHlMw8LtxuPkjkeP7zieOio1ElllLyyE5Q+1nC8TJy+tnESxSX1k44n4M2PFCP0lifJclzQvcvrfU'
    '31XyqkLyUYZwxruYpLycQpQx3Eyfdzi4ryYJ3D/UhXl+mcSfAtPyTwRS7PnF0Sdsw8TPF9plySy95FCxSfeiqIuh1yxY1N9zJGMZ'
    'UunFjeWVIyY9HYi9L7GLiHJ6WcRGPz0aHpsj8mHjMahpZn3eMdLwYf8AFwq8hm4WK+mJHhYx+8xwxLwYsX/TM/E7S7Iz8Vkyst84'
    'ujU3+yMtJKesxcNw6x3kOI4N41rj45LkuhPmhfiPqvojDV2RPFOHaSFik/CODw1BKZUVHSziuCUu8SUHB0+eLNPC7ix/5LNLtZjk'
    '8mKzakNd+dWYdON3IzZIZPtXKHEVGmS7s0lFFGlsquXD8Os3lkuHadRIJ4ncSc9XnyP56YYsk/CMfAZpJEP8ZiUe/kj/AIvEvuIY'
    'o4/t5ShFjxQfYjixxXg4r/IrF9MTLxc8/nqT5w46LhtyRPiJTWn9clyXQiyyxe6+t+wzhuFjnj/ZwfBbOTVJmRYn3kSvJKkYsG2a'
    'TP8A6zjcXfUh4pLzzWhxpLucLlcew8yM1WLku3NKzTQo2bmmFD788U9sm9TsSsxxcSUIJWhJN9jNj0MkotdhJ88HD39TMEJ32Idl'
    'T55JNRuJj/yNS05Tfx6NaMf+QwZOxx/FZVKoslLV3fsX1oXQuhe4y+m/YxYXldIyYpY5VIw554XcR/5SemqJ8RkyeWa5L9nDf5Ge'
    'NpSZilHLHVEy49aM0P8AX3OJyuXKqMOPX4IR0ToeOmZMGvwPhsi/Q4tEMcpnpGLg/knwyUbQxX+h3XfnRGNixquxixKEbZix63Qu'
    'Cgo9zNBYn9JOTk+/LuaWcPwrfc2ZvsjBhcPI/JJuKNdnlHF/49zeqJh4PKo6JEuCnw71GXNLJ5L9lPqXUua5vm+l++pNPsNuXkXY'
    'fcp8vB/juJ2npmyLvujiIM43BKDtEFpJPsQ/ow8K9G4x+TT/AGRS/bHsvyKUI/ab+n9GuMiTj4Hw6m/pI8BfklwWh9iPDoXCx/Zt'
    'Y4GvEbkV4HmixTV9jXS8k4a32NiH7PT42LhsYuGhVj+mXYw47VncSszZViVyMn+UX/KMf+Wa+6Iv8vi/Zi4vHn+0zwjmVNnE4ljl'
    'SF2NTK1Mqn1LqQulc17D5vqb9vTLyItmHhpZvDMmF4X9Qvk/x/Eao6WTXYzQhmWkzcO8UyXk4PF/1IzZk1pN3vQ1Hy5E8sP0bjsj'
    'lHlRGSI6nLwRx07Knq+kk/p7k8tfaT4ifyOc5PyU/wBMWSa/RhSkvqRk+kwKM/uM/wD+P3ib+vyQl3LuyCySMHD9vqLjBCnaJ5Y4'
    '1bON4uXESqPg0MtrlCcod4m7k/bLvz7a6V1R5rpftvoXK+p5ZNUMp1Zjyyh4J5JZO8hSo4fMsc7OGzRyRM2H/qI1GfaaJcDCL1G4'
    '49kN6/LHkxxVIlJTXYiv0aEi0iXc4dtuhSUEblWyXGygT45yXY3JzXdmgS/VCk8b7EM8Z+UKUH4OJiYHcf7OIjkfeTIQ1nDYpEOF'
    'S7lRgPLYnY5rDH6jiuNhk7Ii6HNDZpfvLpQumPNdL5vk+p9L6IU33MkIL7XzxYdaJrS9PTwWfT2MWRTRKMX5NuD7HEcEn9pk4ecH'
    'UjapGDAv2NQSJSs2rIcLKf6I4I4F2JSI+HZk+BR+CvkhNQQ80WuyIxj5ZkVvsYMck+5njSI/TJE8e4+zMXAO+5FQwqh5XInJWIj2'
    'OKyfT3MtN9jwKVEpJluhe8n0IXTHmul9L6n0vk+VdFy+SMqXNcuHlpZhn3NSaH/Q8zRJxy/ch8Lq8E+DlHwLh8l9yGHFFdxzhF9k'
    'eoMs5S8F5LIan5JYiOJJGTtzjBs9MyHDzHwryKmR4SEF9Y8mPH2gjXlkXXkyZW12MON5HYsGkkoxicVlblQv7Jd32/CXSumPNdL6'
    'X+QheTA/pE3XYjKzOpRVohxmnszHxCZvJlpm1E2cZogj6Uf6/g04mLBjHgiS4VMXCRNiETx4Ja2YL8M8E22UieVI3LYlqZihoQ5k'
    'laOJg4zMOSONfUjNOMn9KMEITf1GfHCD+n8BdK6VzXS+l/j1yRwvfGRVRs1pk/qVGXFFd2R8dhSYsn9jyDzs3Wa2ajWLL/Zr/sUm'
    'bhuo3kh8QR4oWdGTP/EeRjlZDG5K0cPjpXIk+xFGV6Y2ZZub7mGMJfeZtCf0e1XurpQuUel9D9t8n7WOONx7jXfnwP20fqiqE7M+'
    'PUqZJZMUuxHLL/pCn/Q2ai7GR1v9ndFiZ35MuhzvlBSbJ9kS1MSt0QxSiuxBVGuUUZ/sZLyRi5+Cq7dMnq58PijldSZxOCGHtF37'
    'KF0IXQuceh9T6X0P2VyXVwC+ixRMkexBdySMqvwfa+5uxXk1Rl4JQX6O7MfD6vuI4FAnqj+iU7IS7jyRLt9jTY4iS5QlKJKcmOTM'
    'eP6rZDwUeCHclBOLszx0yaE2vHtXfSuldK5Lkuceh9D637q7exwUNOMijP2RGVH3IcYozY15iNWURv8A5FGVn3I238kl28jxf2Rx'
    '0zbiRxooaRtoUBRRoQ4EMDIxpcqEN9qOMhpyGlsa0/hrpXQua6GPpaK6H71cq6OEw7kiMUlSKMvgjj1ChSNFm39ROEY+EbUZfo2E'
    'hpoTlFjeRsWCcu7ZsM9OxcMbDFiZLE2LAxYaNAomhMjGvPQkUcdgU46ib70j/wDvsV10VyoXOihdFC6NETbibaNtG2jbRtoeNG2j'
    'bRtI20baNpG0jaRtI20bZsWemZ6WR6aXwenkPG0aRJncpnc+o+sxwlkdHC4VjirNRqKsSpF8mMSKNJpiPErKoorqXKyJJ9i+aLJU'
    '+zOL4Hvqxnpcp6bN8HpMvwekzfB6TN8Hpcvwely/B6bJ8GxP4NiZsSNhm0jbiaImiJtxNqJtxFiibUTZRso2UbKNtG3E2om3E24G'
    'iBogaIGxI2mbX9m0vk0L5NK+TSjSjQbTHiZJUOVG5/RvI3V8G4vgWVfAsqX6Fn/oWf8AoWdm6zVJ/oab/Q8Un/yenk/0eml8HpZH'
    'o5M9C/kXC/2YsKiJPnYjtycbKK5W/gouhuxyaN1o3bNaFJPlYny7isb7co9xJ8qQ42OJkxmmvJ2/kdv5Gn/6HFfyO38huv2Odfse'
    'VjyyHmmbs/2a2ObZGM5eER4fNL9EeAyvyL/Hy+T0D+T0TX7PTzRtzNEjSzS/g0vlaNSNcROHyLR8n1/JcuXY+k+kuJcS0LSVBj4a'
    'Ex/4+/A/8ZP5P/Oyn/nTPQTPSZkenyr9G1P4NE/gqfwRUxayOsuZrmbkhTm/2JN/sml+hRFEXLyULnfRfJo0lE42KAsaMeOKJRVG'
    'gca5qKNKNKFHuWWhjlRuWal8E1q8IUJ/AsLflHpWz0U2ehn8j4HJ8j4HKPgcwuAn+2L/ABz/AGz/AM+P7ZHgsMSOHDHwhKEf0a18'
    'Gr+jVI1Mc2a38m6zefwbjNbNTO5ps238m0v2yOPGKONfo2Jnp5j4aZ6eZsyNpm0aDQaUaDRP9M0Zfk/3o1Zzczm7xBvZ/g38vwb8'
    'zekbhuL5Ncf2z/W/2aIfyNEP5Gzj/kLDi/kbWL5NvH/I0R/kPt/0KUvkTl+xSNSNaNxm6zdZvM3WbjN5/BvP4N5m+zeNyxzaFmZj'
    'yOTJ2OTQ8zN2RvC4gi4tFxNY5mok+x9VDWd+BQ4j5FjzfyI48n8iOOf7kbf/ANmj/wCjbX8jbj8m3H5NuHybGN/s2I/yHgX8h4n/'
    'ACHCX8jan/I25/yNEv5Gl/yNP/0aV/I0x+TTD5Kh8lYj/UXjNUS4mo1f0Waj/YXkLyFzLyH+005WbeQ25/A8Uvg2pfBtT+BwmaZo'
    'vKjdyo9VlR6yZ6yfwesfwes/o9V/R6r+j1P9G+vg9R/Rv/0eofwLi/6Fxq/ievX8T18fg9dH4MfGxcu6Lg4/SKjsfSOhs1IeSJuI'
    '3Im5iHlxm7EeaI8xvG4xTZhy6X3J8QqJZ2PIazWKYsjo3marLLN0yZx55m/mN7iPk3uI+Tc4j5N3Ob2U3spu5BZMheQvIXk+S8h/'
    'sLyFz+S5lyO5RRRRRpFEUUaUaUaUUikUjWjWjcRuRNxCyo3UbqN5G6jeRuo3IfBuQ+DcxfA3h+B7HwVgHHAaMDNrCPFiPT4z0+M9'
    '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'
    'pr+HC/hmr+Gav4cL1AXqV6pbiss/mt53zW+75re+qut5by3lvLeWS7q3mhesat8LfC3gt8K4Vwt4fJZL/wBrP5rP5q31Xq16sLCG'
    'Fbr3V1fq369lZbqt1bq63lvreKuVn1bLcXqwvVherC9Wtxbq3VuLdVujeW+t9esXrFdXV+mysrFWK3St0rcK3CvVlerW6t1WVlZZ'
    'q7ldy+1Piz0jwJkTa1ubVOCyhqxQaNzMIVUyC2gA3ihQcEbLFSkgGrFbLVU+6tgsIJKfRBkFhDktxbq3F6tbi3FZAzxWAVlZbq3V'
    'DiQ/Xm46b9BENxUQhxTYTYl0IbTtzRbFO2sW4r1a9UvVoPDLck5+rl8FOynPFNjOilkJ2YQDNMcPMIOGnNjTyktoiS1l00vYJoPb'
    'TIZKRdIKIdYSHc1S57Wgi5WGPkhgt1bqwms1crfK3it8reKxJREjNMiaQyuDmFC+waPqiN5YtWDVZWVlZWVlZWVlZWVlZWVlZWVi'
    's1ms1ms1ms1ms1n1r9F1dX6tlZWVvuCyst1WW6t1W7bNWPWsrLdW6txbi3FurcW6t1bpW6VurdW6t1bi3U2PiXu7gTy8ycO6iCm5'
    'p5IspgWQlNqzUlKSwCCsrJrnOyRpQU1KSkOm3UF5qY6LdcKISMVHEvJQ4kscU2I5u0Dii8CU+jadh5LZVlLBSGKARTIUV5EJihyE'
    'w2c0wPacJzXo2YoiX0UsVSJqclOklEOnPmpEYqyst1WVlZWW6rLdW6t1WWDVurdW4txerXql6peqXql6perW6txbqst1WVlbpsrK'
    'y3VZWVvvq6urq6ur9XJZdFupZWVlZWW6t1WVlZWC3Qt1WC3Qt0LdCsFYLJZLJYyQZB2ntWG70bLk4TupDNSUkSsVMKfS0Tl0BXV1'
    'NXWLlfox6LKyy7AKVlfZkoWOIJTyLK2PTZW6LKysm2mr9InLFGyyQTLKrCSLnSTsBisQsunJW62Sy62SyWXRksll2GXsl1f7purq'
    '/RfozWfRdX6bq6urq6ur9N+i/RdXV+i6urq6ur9F1dX6Lq6v1r9F/bbewAo9ndXV1dXKuVcq5V1creW8t4q5Vyrq6urq6ur/AIQt'
    '7Rn17q/Z3+6sUAE2X4ysrKysrKysrdvZWVlZWVu2n1j0y9mt03V1dX64Qx6D2t1dXV1fpv8Aje3YlRFLonJP6Cp9B7Y/cmHbZ/j4'
    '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'
    '/XsM3OPg8dm6rgJzP1Rkjo5mKWglH4rVzBkvczp5Ye39liKg7ft37J49ABY2T3Q/sFmWQXA2WJhj/g3rGNUGEqtuGcv1J7YQTqke'
    'hxK+bwhnNlEROVgdah3uz0BH2HvmOQK3hWhs9pk67r+2l/6qVBfp2NAg5FfiKePJQVBXmYo3WRjqRpvqfNGky+ruugpof380Opz1'
    'fqT3pTas+fELZdZOTR/aVD6jC8r5KU4wuZdOHebz6XSbqFcJHae4zQMJstKmOaTs5KvCfCiXGbJzpFTq6BkQoxruCNcpW+s6u309'
    'm4ULg/SgVuKjd04SNZ2cvpSCd62fRol6yKmNPsKbxuV+Lt1uEIcCl7dN0hT2LI1CFsrXrUPWg4zWWYvdENtcStr+COzwz17uPhc+'
    'YBpdpKduwojHDw0bj1hdO3EGx896JmkiO1ODDsVoDOnnxBFquyTa2xbc3uiRe6c5Fb31m6DrVS5/fqNKI+EnwJFMHfck1N1LIzkM'
    '12NUkZoyCLqDl0795qoBgrSh2bJDWJewpM9aAptFsID3H1erAjEQ2JUUyt3Rxnxj0z7aKV79V79ipa7arom4nRO7x5dwq7Wg3ZvV'
    'PyP5WJ1Y411NpfFBOFPfuJYWzB1g09ZnwZz7zYTo5Ctzcygy0FWT56NO6CNX0GDBI2ovugAS9Ygs1YoTT8h+56ACM3rPChjBsftJ'
    'qUYxLkQBO4JqjRy8Z30reNDOnsec+pfnrrZXkKANEismdHmIaQcXQyxgEszJP7D8iy3gUrSNRgj28yFhNMQewhSJ0Nb74yJBQ+Pv'
    'qLQPC68Pz0JRGNp0Jd3gFVTdeJN14/F604ElOcUUSMBR5PDAP/60Gvi7v1KY23P5fAo9wnFFShrs7ORvPoT1Xv6o8jQN0w4B2mEZ'
    'vhsQBYF9Hf8Aace8u68DM42REIRGPFTPXToFSdBj7MiCyc02oUTDA9L/AAbAylqZ+S6rI+KQkp5RXdjKVBDxn+pkt33doi6md/h8'
    '+FBIH/nUqWiGGX4WoEcU/vSwnuC+CTOYPJHEr71XUBUueWCsQt2/d+1QCZlKx5LwbZ2v2p6FfHjH75zZvJTS/FysEVj/AFf4EcJk'
    'mnrm4mBCnD6+seXOSlNfaq8ZgKr3n48ruBGppd1gThz+vB5eQ891g2i3Fe/CcMOlUobhGBfKPpll/JB2cY6J6TGGIb3hOl/vsyqO'
    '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'
)

_THUMB_EMOJI_PNG_B64 = {'movies': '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', 'tv': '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', 'newspaper': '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', 'magazine': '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', 'cinema': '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', 'cricket': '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', 'group': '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', 'daily': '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', 'popcorn': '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', 'calendar': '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', 'audio': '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', 'quality': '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', 'sparkles': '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'}


def create_premium_thumbnail(post, chat_id):
    """Create a premium water-splash glass thumbnail with fixed brand and dynamic movie details."""
    if Image is None:
        raise RuntimeError("Pillow is not installed; add Pillow>=10.0,<13 to requirements.txt")
    poster_id = post.get("poster")
    if not poster_id:
        raise ValueError("Original Movie Poster கிடைக்கவில்லை. Poster upload/select செய்யுங்கள்.")

    poster_bytes = _telegram_photo_bytes(poster_id)
    poster = Image.open(BytesIO(poster_bytes)).convert("RGB")
    W, H = 1600, 900

    # The water-splash photo is bundled inside bot.py: no extra Render asset is required.
    try:
        water_raw = base64.b64decode(_WATER_GLASS_BG_B64)
        bg = Image.open(BytesIO(water_raw)).convert("RGB")
        bg = ImageOps.fit(bg, (W, H), method=Image.Resampling.LANCZOS).convert("RGBA")
    except Exception as exc:
        log.warning("Bundled glass background could not be loaded; using fallback gradient: %s", exc)
        bg = Image.new("RGBA", (W, H), (0, 105, 145, 255))

    # Slight global colour/depth treatment while keeping the original splash visible.
    colour = Image.new("RGBA", (W, H), (0, 45, 75, 10))
    bg = Image.alpha_composite(bg, colour)

    # Frosted glass panels: blur only the pixels beneath each panel, then composite
    # a very low-opacity cyan tint. The background remains clearly visible through it.
    panel_boxes = [(18, 24, 410, 796), (1190, 24, 1582, 796)]
    for box in panel_boxes:
        blur = bg.filter(ImageFilter.GaussianBlur(13))
        mask = Image.new("L", (W, H), 0)
        ImageDraw.Draw(mask).rounded_rectangle(box, radius=38, fill=255)
        bg = Image.composite(blur, bg, mask)
        tint = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        ImageDraw.Draw(tint).rounded_rectangle(box, radius=38, fill=(0, 105, 150, 12))
        bg = Image.alpha_composite(bg, tint)

    # Neon edge glow and glass outlines.
    glow = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    gd = ImageDraw.Draw(glow)
    for box in panel_boxes:
        gd.rounded_rectangle(box, radius=38, outline=(0, 225, 255, 210), width=5)
        inner = (box[0]+7, box[1]+7, box[2]-7, box[3]-7)
        gd.rounded_rectangle(inner, radius=32, outline=(255, 255, 255, 150), width=2)
    glow = glow.filter(ImageFilter.GaussianBlur(12))
    bg = Image.alpha_composite(bg, glow)
    edges = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    ed = ImageDraw.Draw(edges)
    for box in panel_boxes:
        ed.rounded_rectangle(box, radius=38, fill=(0, 0, 0, 0), outline=(210, 250, 255, 245), width=3)
        ed.line((box[0]+42, box[1]+4, box[2]-42, box[1]+4), fill=(255,255,255,235), width=3)
    bg = Image.alpha_composite(bg, edges)
    draw = ImageDraw.Draw(bg)

    # Readable white typography with a dark cyan stroke, without opaque text cards.
    navy = (5, 42, 63, 255)
    # Warm pearl + aqua + coral accents: deliberately avoid plain white text.
    pearl = (255, 232, 190, 255)
    cyan = (105, 235, 245, 255)
    blue = (150, 211, 255, 255)
    purple = (218, 177, 255, 255)
    pink = (255, 166, 205, 255)
    mint = (170, 244, 220, 255)
    gold = (255, 211, 126, 255)
    f_heading = _thumb_font(27, True)
    f_service = _thumb_font(19, True)
    f_value = _thumb_font(27, True)
    f_small = _thumb_font(18, True)

    def glass_pill(box, edge=(140,245,255,230), fill=(0,120,175,48), radius=22, width=2):
        layer = Image.new("RGBA", (W,H), (0,0,0,0))
        ld = ImageDraw.Draw(layer)
        ld.rounded_rectangle(box, radius=radius, fill=fill, outline=edge, width=width)
        bg.alpha_composite(layer)

    _emoji_cache = {}
    def draw_emoji(key, x, y, size=32):
        """Draw a small embedded full-colour emoji PNG (works without system emoji fonts)."""
        try:
            if key not in _emoji_cache:
                raw = base64.b64decode(_THUMB_EMOJI_PNG_B64[key])
                _emoji_cache[key] = Image.open(BytesIO(raw)).convert("RGBA")
            icon = _emoji_cache[key].resize((size, size), Image.Resampling.LANCZOS)
            bg.alpha_composite(icon, (int(x), int(y)))
        except Exception:
            # Safe fallback: a small colourful glass badge if an icon asset fails.
            d = ImageDraw.Draw(bg)
            d.ellipse((x, y, x+size, y+size), fill=(255,211,126,220), outline=(255,245,220,255), width=2)

    def premium_text(x, y, text, font, fill=(255,232,190,255), anchor=None, max_width=None):
        text = str(text or "")
        if max_width:
            text = _fit_text(draw, text, font, max_width)
        # Fine dark-teal keyline and soft shadow keep pearl/colour text readable on water.
        draw.text((x+1, y+2), text, font=font, fill=(0,24,42,175), anchor=anchor)
        draw.text((x, y), text, font=font, fill=fill, anchor=anchor,
                  stroke_width=1, stroke_fill=(3,55,75,190))
        return text

    def centered_text(text, y, font, fill=pearl, cx=214, max_width=330, stroke=1):
        text = _fit_text(draw, text, font, max_width)
        bb = draw.textbbox((0,0), text, font=font)
        x = cx - (bb[2]-bb[0])//2
        premium_text(x, y, text, font, fill)

    def draw_service_icon(x, y, kind, accent=None):
        emoji_key = kind if kind in _THUMB_EMOJI_PNG_B64 else "daily"
        draw_emoji(emoji_key, x, y-1, 34)

    # LEFT PANEL — same branding/services on every thumbnail.
    glass_pill((34, 42, 394, 104), edge=(170,250,255,245), fill=(0,150,205,78), radius=25, width=2)
    draw_emoji("sparkles", 78, 55, 28)
    draw_emoji("sparkles", 322, 55, 28)
    centered_text("POWERED BY", 57, f_heading, gold, cx=214, max_width=330)
    glass_pill((34, 116, 394, 178), edge=(255,185,255,235), fill=(130,35,190,70), radius=25, width=2)
    centered_text("@My_Cine_Spots_1", 132, _thumb_font(24, True), pearl, cx=214, max_width=330)
    glass_pill((34, 190, 394, 244), edge=(145,235,255,230), fill=(0,115,175,68), radius=20, width=2)
    centered_text("YOUR ENTERTAINMENT HUB", 204, _thumb_font(18, True), mint, cx=214, max_width=330)

    services = [
        ("movies", "All Language Movies & Web Series"),
        ("tv", "Tamil TV Series"),
        ("newspaper", "Newspapers (PDF)"),
        ("magazine", "Magazines"),
        ("cinema", "Cinema News Updates"),
        ("cricket", "Cricket Highlights"),
        ("group", "24/7 Movies Search Group"),
        ("daily", "Daily Updates"),
    ]
    y = 270
    for i, (icon_kind, label) in enumerate(services):
        accent = cyan if i % 3 == 0 else purple if i % 3 == 1 else pink
        draw_service_icon(43, y, icon_kind, accent)
        lines = _wrap_text(draw, label, f_service, 292, 2)
        for j, line in enumerate(lines):
            premium_text(88, y+j*25, line, f_service, (255,235,202,255), max_width=292)
        y += 48 if len(lines) == 1 else 62
    draw.line((42, 727, 386, 727), fill=(155,245,255,205), width=2)
    centered_text("SHARE   •   SUPPORT", 750, _thumb_font(19, True), pink, cx=214, max_width=340)

    # CENTER: transparent open area; the frame hugs the poster's real aspect ratio.
    max_w, max_h = 700, 690
    poster.thumbnail((max_w, max_h), Image.Resampling.LANCZOS)
    px = W//2 - poster.width//2
    py = 405 - poster.height//2
    frame = (px-15, py-15, px+poster.width+15, py+poster.height+15)
    # Soft neon glow behind the poster frame; no large white/solid center card.
    frame_glow = Image.new("RGBA", (W,H), (0,0,0,0))
    fg = ImageDraw.Draw(frame_glow)
    fg.rounded_rectangle(frame, radius=25, outline=(0,230,255,245), width=7)
    frame_glow = frame_glow.filter(ImageFilter.GaussianBlur(15))
    bg = Image.alpha_composite(bg, frame_glow)
    frame_layer = Image.new("RGBA", (W,H), (0,0,0,0))
    fr = ImageDraw.Draw(frame_layer)
    fr.rounded_rectangle(frame, radius=23, fill=(0,80,125,32), outline=(225,255,255,245), width=4)
    fr.rounded_rectangle((frame[0]+6,frame[1]+6,frame[2]-6,frame[3]-6), radius=18, outline=(90,230,255,205), width=2)
    bg = Image.alpha_composite(bg, frame_layer)
    # Rounded poster crop, preserving original aspect ratio (no forced landscape crop).
    poster_rgba = poster.convert("RGBA")
    poster_mask = Image.new("L", poster.size, 0)
    ImageDraw.Draw(poster_mask).rounded_rectangle((0,0,poster.width-1,poster.height-1), radius=12, fill=255)
    poster_rgba.putalpha(poster_mask)
    bg.alpha_composite(poster_rgba, (px,py))
    draw = ImageDraw.Draw(bg)
    draw.rounded_rectangle(frame, radius=23, outline=(245,255,255,250), width=3)

    # RIGHT PANEL — dynamic title/year/audio/quality, no opaque white detail cards.
    glass_pill((1208, 46, 1564, 108), edge=(160,250,255,245), fill=(0,145,205,82), radius=25, width=2)
    # right-panel heading centered at x=1386
    head = "MOVIE DETAILS"; hb = draw.textbbox((0,0), head, font=f_heading, stroke_width=2)
    premium_text(1386-(hb[2]-hb[0])//2, 61, head, f_heading, mint)

    title = str(post.get("title") or "MOVIE").strip()
    title_font = _thumb_font(34, True)
    title_lines = _wrap_text(draw, title, title_font, 320, 5)
    if len(title_lines) > 3:
        title_font = _thumb_font(27, True)
        title_lines = _wrap_text(draw, title, title_font, 320, 5)
    ty = 145
    draw_emoji("popcorn", 1218, 142, 38)
    for line in title_lines:
        bb = draw.textbbox((0,0), line, font=title_font, stroke_width=2)
        premium_text(1390-(bb[2]-bb[0])//2, ty, line, title_font, gold)
        ty += title_font.size + 14
    sep_y = max(ty+18, 330)
    draw.line((1225, sep_y, 1547, sep_y), fill=(150,245,255,220), width=3)

    info_y = sep_y + 30
    for i, (icon_kind, label, value) in enumerate([
        ("calendar", "YEAR", str(post.get("year") or "—").strip()),
        ("audio", "AUDIO", str(post.get("audio") or "—").strip()),
        ("quality", "QUALITY", normalize_quality_display(post.get("quality") or "") or "—"),
    ]):
        accent = cyan if i == 0 else purple if i == 1 else pink
        ix, iy = 1232, info_y+4
        emoji_key = {"calendar":"calendar", "audio":"audio", "quality":"quality"}[icon_kind]
        draw_emoji(emoji_key, ix-1, iy-2, 34)
        premium_text(1280, info_y+1, label, f_small, (180,239,246,255))
        value_lines = _wrap_text(draw, value, f_value, 260, 2)
        for j, line in enumerate(value_lines):
            premium_text(1280, info_y+31+j*31, line, f_value, (255,225,173,255), max_width=260)
        info_y += 112
        if i < 2:
            draw.line((1225, info_y-7, 1547, info_y-7), fill=(185,240,250,150), width=1)

    # Bottom glass CTA, with the water background still visible through it.
    cta_layer = Image.new("RGBA", (W,H), (0,0,0,0))
    cd = ImageDraw.Draw(cta_layer)
    cta_box = (390, 802, 1210, 891)
    cd.rounded_rectangle(cta_box, radius=34, fill=(0,125,190,72), outline=(220,255,255,245), width=3)
    cd.rounded_rectangle((400,810,1200,883), radius=27, outline=(95,230,255,210), width=2)
    bg = Image.alpha_composite(bg, cta_layer)
    draw = ImageDraw.Draw(bg)
    cta = "JOIN NOW"; cf = _thumb_font(43, True)
    cb = draw.textbbox((0,0), cta, font=cf, stroke_width=2)
    premium_text(800-(cb[2]-cb[0])//2, 812, cta, cf, gold)
    footer = "STAY CONNECTED FOR MORE UPDATES"; ff = _thumb_font(15, True)
    fb = draw.textbbox((0,0), footer, font=ff)
    premium_text(800-(fb[2]-fb[0])//2, 870, footer, ff, mint)

    out = BytesIO()
    bg.convert("RGB").save(out, format="JPEG", quality=95, optimize=True)
    out.seek(0); out.name = "my_cini_spots_water_glass.jpg"
    sent = bot.send_photo(
        chat_id, out,
        caption=(f"✨ <b>WATER GLASS THUMBNAIL PREVIEW</b>\n🎬 {esc(post.get('title'))}\n\n"
                 "கீழே உள்ள Option தேர்வு செய்யுங்கள். Approve செய்த பிறகே Publish செய்யலாம்."),
        reply_markup=thumbnail_choice_keyboard(post.get("_pid", ""))
    )
    file_id = sent.photo[-1].file_id if sent.photo else ""
    if not file_id:
        raise RuntimeError("Telegram did not return thumbnail file_id")
    post["premium_thumbnail_file_id"] = file_id
    post["premium_thumbnail_created"] = int(time.time())
    post["premium_metadata"] = {}
    post["thumbnail_mode"] = "preview"
    post.pop("_pid", None)
    post["ui_message_id"] = sent.message_id
    post["ui_chat_id"] = chat_id
    post["ui_has_photo"] = True
    post["ui_poster"] = file_id
    save_pending()

def thumbnail_choice_keyboard(pid):
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.row(types.InlineKeyboardButton("🔄 Regenerate Thumbnail", callback_data=f"thumbregen:{pid}"))
    kb.row(types.InlineKeyboardButton("🖼 Use Original Poster", callback_data=f"thumboriginal:{pid}"),
           types.InlineKeyboardButton("📝 Use Old Post Design", callback_data=f"thumbold:{pid}"))
    kb.row(types.InlineKeyboardButton("🗒 Notes", callback_data=f"thumbnotes:{pid}"))
    kb.row(types.InlineKeyboardButton("✅ Approve Thumbnail", callback_data=f"thumbapprove:{pid}"),
           types.InlineKeyboardButton("❌ Cancel", callback_data=f"thumbcancel:{pid}"))
    return kb


def _thumbnail_worker(chat_id, pid):
    try:
        post = PENDING.get(pid)
        if not post: return
        post["_pid"] = pid
        create_premium_thumbnail(post, chat_id)
        post.pop("_pid", None)
    except Exception as exc:
        log.exception("Premium thumbnail generation failed for %s", pid)
        try:
            bot.send_message(chat_id, "⚠️ Premium Thumbnail உருவாக்க முடியவில்லை; பழைய Preview திறக்கப்படுகிறது.\n" + esc(str(exc)[:300]))
            send_preview(chat_id, pid)
        except Exception:
            log.exception("Legacy preview fallback failed")


def start_thumbnail_preview(chat_id, pid):
    post = PENDING.get(pid)
    if not post or not post.get("poster"):
        send_preview(chat_id, pid)
        return
    try:
        bot.send_message(chat_id, "🎨 <b>Premium Thumbnail உருவாக்கப்படுகிறது...</b>")
    except Exception: pass
    threading.Thread(target=_thumbnail_worker, args=(chat_id, pid), daemon=True,
                     name=f"thumbnail-{pid}").start()


def ask_text(chat_id, prompt):
    msg = bot.send_message(chat_id, prompt + "\n\n/cancel - Cancel edit")
    USER_DRAFT[str(chat_id)] = {"waiting": True, "prompt_message": msg.message_id}


def edit_menu(pid, chat_id):
    p = PENDING.get(pid)
    if not p:
        return
    kb = types.InlineKeyboardMarkup(row_width=2)
    for key, label in [
        ("title", "🎬 Title"), ("year", "📅 Year"),
        ("audio", "🔊 Audio"), ("quality", "💿 Quality")
    ]:
        kb.add(types.InlineKeyboardButton(label, callback_data=f"set:{pid}:{key}"))
    kb.add(types.InlineKeyboardButton("🎨 Complete Caption & Extra Editor", callback_data=f"features:{pid}"))
    kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
    render_screen(chat_id, pid, "✏️ <b>Edit Post Details</b>\nஎதை மாற்ற வேண்டும்?", kb)


def links_menu(pid, chat_id):
    p = PENDING.get(pid)
    if not p:
        return
    kb = types.InlineKeyboardMarkup(row_width=1)
    for i, item in enumerate(p.get("links", [])):
        label = (item.get("label") or "Download")[:35]
        kb.add(types.InlineKeyboardButton(f"✏️ {i+1}. {label}", callback_data=f"linkedit:{pid}:{i}"))
        kb.add(types.InlineKeyboardButton(f"🗑 Delete {i+1}", callback_data=f"linkdel:{pid}:{i}"))
    kb.add(types.InlineKeyboardButton("➕ Add Download Button", callback_data=f"linkadd:{pid}"))
    kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
    render_screen(chat_id, pid, "🔗 <b>Download Buttons Edit</b>\nButton-ஐ தேர்வு செய்யுங்கள்:", kb)


def prompt_in_screen(call, pid, prompt, action):
    USER_DRAFT[str(call.message.chat.id)] = {
        "waiting": True, "pid": pid, "action": action,
        "ui_message_id": call.message.message_id
    }
    kb = types.InlineKeyboardMarkup()
    kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"preview:{pid}"))
    _edit_ui(call.message.chat.id, call.message.message_id,
             "✏️ <b>தகவலை அனுப்புங்கள்</b>\n" + esc(prompt) + "\n\n/cancel - Cancel", kb,
             has_photo=bool(PENDING.get(pid, {}).get("ui_has_photo")))

def publish_to_channel(p, selected_targets=None, pid=None):
    """Publish only to the destinations explicitly selected by the admin."""
    targets = list(dict.fromkeys(selected_targets or []))
    if not targets:
        raise RuntimeError("ஒரு Target Channel-ஐயாவது தேர்வு செய்யுங்கள்.")
    cap = caption(p)
    results = []
    for target in targets:
        publish_post = copy.deepcopy(p)
        kb = download_keyboard(publish_post)
        publish_poster = (p.get("premium_thumbnail_file_id") if p.get("thumbnail_mode") == "premium" else None) or p.get("poster")
        if publish_poster:
            try:
                sent = telegram_api_retry(bot.send_photo, target, publish_poster, caption=cap, reply_markup=kb)
            except Exception:
                log.exception("Poster publish failed for %s; falling back to text", target)
                sent = telegram_api_retry(bot.send_message, target, cap, reply_markup=kb, disable_web_page_preview=True)
        else:
            sent = telegram_api_retry(bot.send_message, target, cap, reply_markup=kb, disable_web_page_preview=True)
        sticker_message_id = None
        if STICKER_FILE_ID:
            try:
                sticker_msg = telegram_api_retry(bot.send_sticker, target, STICKER_FILE_ID)
                sticker_message_id = sticker_msg.message_id
            except Exception:
                log.exception("Sticker send failed for %s", target)
        results.append({"chat_id": target, "message_id": sent.message_id,
                        "sticker_message_id": sticker_message_id})
    return results


def _instagram_caption(post):
    """Instagram-only short caption. Telegram caption and posting remain unchanged."""
    title = str(post.get("title") or "").strip()
    language = str(post.get("audio") or "").strip()
    kind = str(post.get("kind") or "movie").lower()
    is_series = kind in ("tv", "series", "webseries", "web_series")

    lines = []
    if is_series:
        # Keep the series name separate from its season marker where possible.
        season = str(post.get("season") or "").strip()
        if not season:
            season_match = re.search(r"\bS(\d{1,2})\b|\bSeason\s*(\d{1,2})\b", title, re.I)
            if season_match:
                season = "S" + (season_match.group(1) or season_match.group(2)).zfill(2)
        series_name = re.sub(r"\s*[-–:|]?\s*(?:S\d{1,2}(?:\s*E\d{1,3})?|Season\s*\d{1,2}).*$", "", title, flags=re.I).strip(" -–:|")
        if not series_name:
            series_name = title
        lines.append(f"🎬 {series_name}" if series_name else "🎬 Web Series")
        if language:
            lines.append(f"🔊 Language: {language}")
        if season:
            lines.append(f"📺 Season: {season}")

        episode = str(post.get("episode") or "").strip()
        if not episode:
            numbers = sorted({n for item in (post.get("links") or [])
                               if (n := episode_number(item.get("label"))) is not None})
            if numbers:
                if len(numbers) == 1:
                    episode = f"EP{numbers[0]:02d}"
                else:
                    episode = f"EP{numbers[0]:02d}–EP{numbers[-1]:02d}"
        if episode:
            if not re.search(r"EP|Episode", episode, re.I):
                episode = "EP" + episode
            lines.append(f"📀 Episodes: {episode}")
    else:
        year = str(post.get("year") or "").strip()
        if not year:
            year_match = re.search(r"\b(?:19|20)\d{2}\b", title)
            year = year_match.group(0) if year_match else ""
        if year:
            title = re.sub(r"\s*\(?" + re.escape(year) + r"\)?\s*$", "", title).strip()
        movie_title = f"{title} ({year})" if title and year else (title or year or "Movie")
        lines.append(f"🎬 {movie_title}")
        if language:
            lines.append(f"🔊 Language: {language}")

    lines.extend(["", "📲 Join Telegram Channel 👇", "🔥 @My_Cine_Spots_1 🔥", "", "🔗 Link in Bio"])
    return "\n".join(lines)[:2200]


def _prepare_instagram_image(post):
    """Create a public JPEG file from the selected Telegram poster."""
    poster_id = post.get("poster")
    if not poster_id:
        raise ValueError("Instagram post செய்ய Poster image தேவை.")
    if Image is None:
        raise RuntimeError("Instagram image conversionக்கு Pillow தேவை.")
    raw = _telegram_photo_bytes(poster_id)
    image = Image.open(BytesIO(raw)).convert("RGB")
    image.thumbnail((1440, 1440))
    token = secrets.token_urlsafe(24).replace("-", "").replace("_", "")
    file_path = os.path.join(INSTAGRAM_MEDIA_DIR, token + ".jpg")
    image.save(file_path, format="JPEG", quality=88, optimize=True)
    # Keep recent media URLs available for Meta's fetch; clean files older than 48h.
    cutoff = time.time() - 48 * 3600
    for name in os.listdir(INSTAGRAM_MEDIA_DIR):
        old_path = os.path.join(INSTAGRAM_MEDIA_DIR, name)
        try:
            if os.path.isfile(old_path) and os.path.getmtime(old_path) < cutoff:
                os.remove(old_path)
        except OSError:
            pass
    return token


def _prepare_instagram_video(post):
    """Download an admin-selected Telegram MP4 and expose it for Meta to fetch."""
    file_id = post.get("instagram_video_file_id")
    if not file_id:
        raise ValueError("Instagram Reel video தேர்வு செய்யப்படவில்லை. Preview-ல் Add Reel Video அழுத்தி MP4 upload செய்யுங்கள்.")
    info = bot.get_file(file_id)
    raw = bot.download_file(info.file_path)
    if not raw:
        raise RuntimeError("Telegram-ல் இருந்து Reel video download செய்ய முடியவில்லை.")
    if len(raw) > 100 * 1024 * 1024:
        raise ValueError("Reel video 100 MB-க்குள் இருக்க வேண்டும்.")
    if not raw[:64].find(b"ftyp") >= 0:
        raise ValueError("Instagram Reel-க்கு MP4 video மட்டும் upload செய்யுங்கள்.")
    token = secrets.token_urlsafe(24).replace("-", "").replace("_", "")
    file_path = os.path.join(INSTAGRAM_MEDIA_DIR, token + ".mp4")
    with open(file_path, "wb") as f:
        f.write(raw)
    return token



def _instagram_response_error(response, stage):
    """Return a readable Meta Graph API error without exposing access tokens."""
    try:
        payload = response.json()
    except Exception:
        payload = {}
    error = payload.get("error", {}) if isinstance(payload, dict) else {}
    if isinstance(error, dict) and error:
        message = str(error.get("message") or "Unknown Graph API error")
        details = [
            f"Stage: {stage}",
            f"HTTP: {response.status_code}",
            f"Message: {message}",
        ]
        if error.get("type"):
            details.append(f"Type: {error['type']}")
        if error.get("code") is not None:
            details.append(f"Code: {error['code']}")
        if error.get("error_subcode") is not None:
            details.append(f"Subcode: {error['error_subcode']}")
        if error.get("error_user_title"):
            details.append(f"Title: {error['error_user_title']}")
        if error.get("error_user_msg"):
            details.append(f"Details: {error['error_user_msg']}")
        if error.get("fbtrace_id"):
            details.append(f"Trace: {error['fbtrace_id']}")
        return " | ".join(details)[:1400]
    body = (getattr(response, "text", "") or "").strip()
    # Avoid echoing query strings or tokens if a proxy returns a URL.
    body = re.sub(r"access_token=[^&\\s]+", "access_token=[hidden]", body, flags=re.I)
    return f"Stage: {stage} | HTTP: {response.status_code} | Response: {body[:900] or 'No response body'}"


def _instagram_check_response(response, stage):
    if not response.ok:
        raise RuntimeError(_instagram_response_error(response, stage))
    try:
        return response.json()
    except Exception as exc:
        raise RuntimeError(f"Instagram {stage}: Meta returned invalid JSON ({exc})") from exc


def publish_instagram_once(pid, post):
    """Publish one opted-in poster to Instagram, independently of Telegram targets."""
    if not post.get("instagram_enabled"):
        return None
    if not INSTAGRAM_ACCESS_TOKEN or not INSTAGRAM_USER_ID:
        raise RuntimeError("Render-ல் INSTAGRAM_ACCESS_TOKEN மற்றும் INSTAGRAM_USER_ID சேர்க்கப்படவில்லை.")
    rec = PUBLISHED.setdefault(pid, {"post": copy.deepcopy(post), "messages": []})
    stored_post = rec.setdefault("post", copy.deepcopy(post))
    if stored_post.get("instagram_media_id"):
        return stored_post["instagram_media_id"]
    if stored_post.get("instagram_status") == "publishing" and int(stored_post.get("instagram_started_at", 0)) > int(time.time()) - 1200:
        return None
    stored_post["instagram_status"] = "publishing"
    stored_post["instagram_started_at"] = int(time.time())
    save_pending()
    try:
        base = f"https://graph.facebook.com/{INSTAGRAM_GRAPH_API_VERSION}/{INSTAGRAM_USER_ID}"
        common = {"access_token": INSTAGRAM_ACCESS_TOKEN}
        if post.get("instagram_video_file_id"):
            token = _prepare_instagram_video(post)
            media_url = f"{PUBLIC_BASE_URL}/instagram-media/{token}.mp4"
            media_data = {**common, "media_type": "REELS", "video_url": media_url,
                          "caption": _instagram_caption(post), "share_to_feed": "true"}
        else:
            token = _prepare_instagram_image(post)
            media_url = f"{PUBLIC_BASE_URL}/instagram-media/{token}.jpg"
            media_data = {**common, "image_url": media_url, "caption": _instagram_caption(post)}
        log.info("Instagram media container request: pid=%s type=%s url=%s",
                 pid, "REELS" if post.get("instagram_video_file_id") else "IMAGE", media_url)
        created = requests.post(f"{base}/media", data=media_data, timeout=(15, 90))
        created_data = _instagram_check_response(created, "Create media container")
        creation_id = (created_data or {}).get("id")
        if not creation_id:
            raise RuntimeError("Meta media container ID கிடைக்கவில்லை.")
        if post.get("instagram_video_file_id"):
            # Meta must finish transcoding a Reel before media_publish is called.
            deadline = time.time() + 600
            while time.time() < deadline:
                status = requests.get(
                    f"https://graph.facebook.com/{INSTAGRAM_GRAPH_API_VERSION}/{creation_id}",
                    params={**common, "fields": "status_code"}, timeout=(10, 30)
                )
                status_data = _instagram_check_response(status, "Check Reel processing")
                status_code = (status_data or {}).get("status_code")
                if status_code == "FINISHED":
                    break
                if status_code == "ERROR":
                    raise RuntimeError(
                        "Meta Reel video processing failed. "
                        + json.dumps(status_data, ensure_ascii=False)[:900]
                    )
                time.sleep(10)
            else:
                raise TimeoutError("Meta Reel video processing 10 நிமிடத்திற்குள் முடிவடையவில்லை.")
        published = requests.post(
            f"{base}/media_publish",
            data={**common, "creation_id": creation_id},
            timeout=(10, 60)
        )
        published_data = _instagram_check_response(published, "Publish media")
        media_id = (published_data or {}).get("id")
        if not media_id:
            raise RuntimeError("Instagram published media ID கிடைக்கவில்லை.")
        stored_post["instagram_media_id"] = str(media_id)
        stored_post["instagram_status"] = "published"
        stored_post.pop("instagram_error", None)
        save_pending()
        log.info("Instagram post published for %s: %s", pid, media_id)
        return str(media_id)
    except Exception as exc:
        stored_post["instagram_status"] = "failed"
        stored_post["instagram_error"] = str(exc)[:500]
        save_pending()
        log.exception("Instagram publishing failed for %s", pid)
        raise


EDIT_FIELDS = {
    "title": "🎬 Title", "year": "📅 Year", "audio": "🔊 Audio", "quality": "💿 Quality",
    "footer_text": "📝 Footer Text", "uploaded_by": "👤 Uploaded By", "hashtags": "#️⃣ Hashtags",
    "custom_caption": "🧾 Full Caption", "season": "📺 Season", "episode": "🎞️ Episode",
    "file_size": "📦 File Size", "duration": "⏱️ Duration", "subtitles": "💬 Subtitle Details",
}


def feature_keyboard(pid, target="pending"):
    kb = types.InlineKeyboardMarkup(row_width=2)
    for key, label in EDIT_FIELDS.items():
        kb.add(types.InlineKeyboardButton(label, callback_data=f"fedit:{target}:{pid}:{key}"))
    post = PENDING.get(pid, {}) if target == "pending" else PUBLISHED.get(pid, {}).get("post", {})
    single = bool(post.get("single_file"))
    kb.row(types.InlineKeyboardButton("✅ #Single_File ON" if single else "➕ #Single_File OFF", callback_data=f"ftoggle:{target}:{pid}:single_file"))
    kb.row(types.InlineKeyboardButton("🔃 Sort Quality", callback_data=f"faction:{target}:{pid}:sort"),
           types.InlineKeyboardButton("🧹 Remove Duplicates", callback_data=f"faction:{target}:{pid}:dedup"))
    kb.row(types.InlineKeyboardButton("♻️ Reset Default Caption", callback_data=f"faction:{target}:{pid}:resetcaption"),
           types.InlineKeyboardButton("🧽 Fix Duplicate Caption", callback_data=f"faction:{target}:{pid}:fixcaption"))
    kb.add(types.InlineKeyboardButton("🔗 Edit Links", callback_data=(f"links:{pid}" if target == "pending" else f"publinks:{pid}")))
    kb.add(types.InlineKeyboardButton("🔍 Check Dead Links", callback_data=f"deadcheck:{pid}"))
    kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=(f"preview:{pid}" if target == "pending" else f"pubopen:{pid}")))
    return kb


def normalize_links(post):
    seen = set(); kept = []
    for item in post.get("links", []) or []:
        url = str(item.get("url", "")).strip()
        if not url or url in seen or not valid_http_url(url):
            continue
        seen.add(url)
        kept.append(item)
    post["links"] = kept
    return post


def sort_post_qualities(post):
    normalize_links(post)
    post["links"].sort(key=lambda item: (episode_number(item.get("label")) or 0, quality_rank(item)[0]))
    return post


def published_edit_preview(chat_id, pid, working_post):
    rec = PUBLISHED.get(pid)
    if not rec:
        return
    rec["edit_draft"] = working_post
    save_pending()
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.row(types.InlineKeyboardButton("✅ Confirm & Update", callback_data=f"pubeditconfirm:{pid}"),
           types.InlineKeyboardButton("❌ Discard", callback_data=f"pubeditdiscard:{pid}"))
    preview = "👁️ <b>UPDATED POST PREVIEW</b>\n\n" + caption(working_post)
    if working_post.get("poster"):
        try:
            bot.send_photo(chat_id, working_post["poster"], caption=preview, reply_markup=kb)
            return
        except Exception:
            log.exception("Could not render staged edit preview with poster")
    bot.send_message(chat_id, preview, reply_markup=kb, disable_web_page_preview=True)


def commit_published_edit(pid):
    rec = PUBLISHED.get(pid)
    if not rec or not rec.get("edit_draft"):
        raise ValueError("No staged edit found")
    old_post = copy.deepcopy(rec.get("post", {}))
    new_post = copy.deepcopy(rec["edit_draft"])
    rec["post"] = new_post
    try:
        updated = edit_published_message(pid)
    except Exception:
        rec["post"] = old_post
        save_pending()
        raise
    rec.pop("edit_draft", None)
    rec["updated_at"] = int(time.time())
    save_pending()
    return updated

def ist_now():
    return datetime.now(IST)


def parse_ist_datetime(value):
    """Accept friendly AM/PM and legacy 24-hour date/time formats."""
    value = (value or "").strip()
    for fmt in ("%Y-%m-%d %I:%M %p", "%d-%m-%Y %I:%M %p", "%Y-%m-%d %H:%M", "%d-%m-%Y %H:%M"):
        try:
            return datetime.strptime(value, fmt).replace(tzinfo=IST)
        except ValueError:
            pass
    raise ValueError("Use YYYY-MM-DD 11:00 AM format")


def pending_delete_timestamp(post, published_at):
    """Resolve pending draft's selected auto-delete rule from actual publish time."""
    mode = post.get("auto_delete_mode")
    if not mode:
        return post.get("auto_delete_at")
    published_dt = datetime.fromtimestamp(int(published_at), IST)
    if mode == "delay":
        return int(published_at) + int(post.get("auto_delete_delay_seconds", 0))
    if mode == "next_day":
        clock = datetime.strptime(post.get("auto_delete_clock", "11:00 PM"), "%I:%M %p").time()
        next_date = published_dt.date() + timedelta(days=1)
        return int(datetime.combine(next_date, clock, tzinfo=IST).timestamp())
    if mode == "custom":
        dt = parse_ist_datetime(post.get("auto_delete_custom_datetime", ""))
        return int(dt.timestamp())
    return None


def post_schedule_keyboard(pid):
    rec = PUBLISHED.get(pid, {})
    now = ist_now()
    delete_at = rec.get("auto_delete_at")
    reminder_at = rec.get("repost_reminder_at")
    delete_status = (datetime.fromtimestamp(delete_at, IST).strftime("%d-%m %I:%M %p") if delete_at else "OFF")
    reminder_status = (datetime.fromtimestamp(reminder_at, IST).strftime("%d-%m %I:%M %p") if reminder_at else "OFF")
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.row(types.InlineKeyboardButton("🗑 Delete: 6 Hours", callback_data=f"autodel:{pid}:6"),
           types.InlineKeyboardButton("🗑 Delete: 12 Hours", callback_data=f"autodel:{pid}:12"))
    kb.row(types.InlineKeyboardButton("🗑 Delete: 24 Hours", callback_data=f"autodel:{pid}:24"),
           types.InlineKeyboardButton("🗑 Delete: 48 Hours", callback_data=f"autodel:{pid}:48"))
    kb.add(types.InlineKeyboardButton("✏️ Custom Delete Hours", callback_data=f"autodelcustom:{pid}"))
    kb.row(types.InlineKeyboardButton("🔔 Repost Reminder ON" if reminder_at else "🔕 Repost Reminder OFF", callback_data=f"remindtoggle:{pid}"),
           types.InlineKeyboardButton("⏰ Set Reminder Time", callback_data=f"remindtime:{pid}"))
    kb.add(types.InlineKeyboardButton("❌ Turn Auto Delete OFF", callback_data=f"autodeloff:{pid}"))
    kb.add(types.InlineKeyboardButton("⬅️ Back to Post", callback_data=f"pubopen:{pid}"))
    text = ("⏱ <b>POST AUTO DELETE & REMINDER</b>\n\n"
            f"🕒 Current India Time: <b>{now.strftime('%d-%m-%Y %I:%M:%S %p')}</b>\n"
            f"🗑 Auto Delete: <b>{delete_status}</b>\n"
            f"🔔 Repost Reminder: <b>{reminder_status}</b>\n\n"
            "🤖 Automatic Repost: <b>OFF</b> (Bot repost செய்யாது)\n"
            "📢 Reminder வந்தால் நீங்களே Repost செய்யலாம்.\n\n"
            "Delete நேரத்தைத் தேர்வு செய்யுங்கள் அல்லது Custom Hours அமைக்கவும்.")
    return text, kb


def delete_published_copies(pid):
    rec = PUBLISHED.get(pid)
    if not rec:
        return 0
    destinations = rec.get("messages") or [{"chat_id": rec.get("channel_id"), "message_id": rec.get("message_id")}]
    failures = []
    deleted = 0
    for dest in destinations:
        for key in ("message_id", "sticker_message_id"):
            mid = dest.get(key)
            if not mid:
                continue
            try:
                bot.delete_message(dest.get("chat_id"), int(mid))
                deleted += 1
            except Exception as exc:
                log.warning("Auto-delete failed for %s/%s: %s", pid, mid, exc)
                failures.append(str(exc))
    if failures:
        # Keep the message references and retry later; channel permissions may be fixed.
        rec["auto_delete_at"] = int(time.time()) + 300
        rec["auto_delete_last_error"] = failures[-1][:500]
        save_pending()
        return -1
    rec["auto_deleted"] = True
    rec["auto_deleted_at"] = int(time.time())
    rec["auto_delete_at"] = None
    rec["messages"] = []
    save_pending()
    return deleted


def daily_decision_keyboard(day):
    kb = types.InlineKeyboardMarkup(row_width=2)
    rows = [(pid, rec) for pid, rec in PUBLISHED.items()
            if rec.get("daily_delete_date") == day and rec.get("daily_cycle")
            and rec.get("daily_deleted_channels") and rec.get("daily_no_date") != day]
    rows.sort(key=lambda x: str((x[1].get("post") or {}).get("title") or "").lower())
    for pid, rec in rows[:45]:
        title = str((rec.get("post") or {}).get("title") or "Post")[:34]
        selected = rec.get("daily_repost_date") == day
        kb.row(
            types.InlineKeyboardButton(("✅ YES " if selected else "☑️ YES ") + title, callback_data=f"dailyyes:{pid}:{day}"),
            types.InlineKeyboardButton("❌ NO", callback_data=f"dailydelete:{pid}:{day}")
        )
    kb.row(types.InlineKeyboardButton("👁 View Old Posts", callback_data=f"dailyview:{day}"),
           types.InlineKeyboardButton("🔄 Re-Check", callback_data=f"dailyrecheck:{day}"))
    kb.row(types.InlineKeyboardButton("✅ Confirm Publish", callback_data=f"dailyconfirmall:{day}"),
           types.InlineKeyboardButton("❌ Cancel", callback_data=f"dailycancel:{day}"))
    return kb


def send_daily_drops_to_active_channels(day):
    """Send DAILY CINEMA DROPS separately to every active channel with channel-specific links."""
    state_path = "daily_drops_state.json"
    try:
        with open(state_path, "r", encoding="utf-8") as f:
            state = json.load(f)
        if not isinstance(state, dict):
            state = {}
    except Exception:
        state = {}
    sent_for_day = state.setdefault(day, [])
    failures = []
    for target in list(dict.fromkeys(TARGETS)):
        if str(target) in {str(x) for x in sent_for_day}:
            continue
        report_text = _daily_release_report_text(target_chat_id=target)
        if not report_text:
            continue
        try:
            bot.send_message(target, report_text, disable_web_page_preview=True)
            sent_for_day.append(target)
            with open(state_path + ".tmp", "w", encoding="utf-8") as f:
                json.dump(state, f, ensure_ascii=False, indent=2)
            os.replace(state_path + ".tmp", state_path)
        except Exception as exc:
            failures.append(f"{target}: {exc}")
            log.exception("11 PM DAILY CINEMA DROPS failed for %s", target)
    if failures:
        try:
            bot.send_message(ADMIN_ID, "⚠️ DAILY CINEMA DROPS சில channel-களுக்கு அனுப்ப முடியவில்லை:\n" + "\n".join(failures)[:3000])
        except Exception:
            log.exception("Could not send DAILY DROPS failure report")


def schedule_worker():
    """Rolling 3-day channel cycle: blackout 19:00-23:00, publish at 23:00."""
    state_file = "daily_cycle_state.json"
    while True:
        try:
            now_dt = ist_now()
            today = now_dt.strftime("%Y-%m-%d")
            cutoff = (now_dt.date() - timedelta(days=2)).strftime("%Y-%m-%d")

            # One-time migration: treat every already-saved published post as today's batch.
            # Keep the marker inside PUBLISHED so the normal Telegram backup preserves it.
            if not any(rec.get("_rolling_cycle_initialized") for rec in PUBLISHED.values()):
                for pid, rec in list(PUBLISHED.items()):
                    if rec.get("is_daily_release_report") or (rec.get("post") or {}).get("is_daily_release_report"):
                        continue
                    rec["daily_cycle"] = True
                    rec["daily_original_date"] = today
                    rec["daily_last_publish_date"] = today
                    rec["daily_repost_count"] = 0
                    rec["daily_11pm_done_date"] = None
                    rec["_rolling_cycle_initialized"] = True
                save_pending()

            # 7 PM: clear all bot-managed daily posts from every destination.
            if now_dt.hour == 19:
                for pid, rec in list(PUBLISHED.items()):
                    if not rec.get("daily_cycle") or rec.get("is_daily_release_report"):
                        continue
                    if rec.get("daily_7pm_processed_date") == today:
                        continue
                    destinations = list(rec.get("messages") or [])
                    if not destinations and rec.get("message_id") and rec.get("channel_id"):
                        destinations = [{"chat_id": rec.get("channel_id"), "message_id": rec.get("message_id")}]
                    remaining = []
                    deleted_channels = []
                    for dest in destinations:
                        failed = False
                        for key in ("message_id", "sticker_message_id"):
                            mid = dest.get(key)
                            if not mid:
                                continue
                            try:
                                bot.delete_message(dest.get("chat_id"), int(mid))
                            except Exception as exc:
                                msg = str(exc).lower()
                                if "message to delete not found" not in msg and "message_id_invalid" not in msg:
                                    failed = True
                                    log.warning("7 PM rolling delete failed for %s/%s: %s", pid, mid, exc)
                        if failed:
                            remaining.append(dest)
                        elif dest.get("chat_id") is not None:
                            deleted_channels.append(dest.get("chat_id"))
                    rec["messages"] = remaining
                    rec["daily_deleted_channels"] = list(dict.fromkeys(deleted_channels))
                    rec["daily_delete_date"] = today
                    rec["daily_7pm_processed_date"] = today
                    rec["daily_delete_retry"] = bool(remaining)
                    if not remaining:
                        rec["message_id"] = None
                        rec["channel_id"] = None
                    else:
                        rec["daily_retry_destinations"] = list(remaining)
                    save_pending()

            # Retry failed deletions during the 7-11 PM blackout.
            if 19 <= now_dt.hour < 23:
                for pid, rec in list(PUBLISHED.items()):
                    if not rec.get("daily_delete_retry"):
                        continue
                    remaining = []
                    for dest in list(rec.get("messages") or []):
                        failed = False
                        for key in ("message_id", "sticker_message_id"):
                            mid = dest.get(key)
                            if not mid:
                                continue
                            try:
                                bot.delete_message(dest.get("chat_id"), int(mid))
                            except Exception as exc:
                                msg = str(exc).lower()
                                if "message to delete not found" not in msg and "message_id_invalid" not in msg:
                                    failed = True
                        if failed:
                            remaining.append(dest)
                    rec["messages"] = remaining
                    already_deleted = list(rec.get("daily_deleted_channels") or [])
                    retry_source = list(rec.get("daily_retry_destinations") or [])
                    newly_deleted = [d.get("chat_id") for d in retry_source if d.get("chat_id") and d not in remaining]
                    rec["daily_deleted_channels"] = list(dict.fromkeys(already_deleted + newly_deleted))
                    rec["daily_delete_date"] = today
                    rec["daily_delete_retry"] = bool(remaining)
                    if not remaining:
                        rec["message_id"] = None
                        rec["channel_id"] = None
                        rec.pop("daily_retry_destinations", None)
                    else:
                        rec["daily_retry_destinations"] = list(remaining)
                    save_pending()

            # 11 PM: publish all saved posts from today and the previous two days.
            if now_dt.hour == 23:
                batch = []
                expired = []
                for pid, rec in list(PUBLISHED.items()):
                    if rec.get("is_daily_release_report") or (rec.get("post") or {}).get("is_daily_release_report"):
                        continue
                    original_day = str(rec.get("daily_original_date") or rec.get("daily_last_publish_date") or today)
                    if original_day < cutoff:
                        expired.append(pid)
                        continue
                    if rec.get("daily_11pm_done_date") == today:
                        continue
                    batch.append((pid, rec))

                for pid, rec in batch:
                    post = copy.deepcopy(rec.get("post") or {})
                    # Repost only to the exact destination channels where this post
                    # was cleared at 7 PM (or queued for that channel between 7-11 PM).
                    targets = list(dict.fromkeys(rec.get("daily_deleted_channels") or [])) if rec.get("daily_delete_date") == today else []
                    if not targets:
                        log.info("11 PM rolling batch %s skipped: no matching 7 PM deleted channel", pid)
                        continue
                    sent = list(rec.get("daily_partial_messages") or []) if rec.get("daily_partial_date") == today else []
                    completed = {str(x) for x in (rec.get("daily_partial_targets") or [])} if rec.get("daily_partial_date") == today else set()
                    completed.update(str(x.get("chat_id")) for x in sent if x.get("chat_id"))
                    failures = []
                    for target in targets:
                        if str(target) in completed:
                            continue
                        try:
                            result = publish_to_channel(post, [target], pid=pid)
                            if result:
                                sent.extend(result)
                                completed.add(str(target))
                                rec["daily_partial_date"] = today
                                rec["daily_partial_messages"] = sent
                                rec["daily_partial_targets"] = sorted(completed)
                                save_pending()
                        except Exception as exc:
                            failures.append(f"{target}: {exc}")
                            log.exception("11 PM rolling publish failed for %s to %s", pid, target)
                    if len(completed) == len(targets):
                        rec["messages"] = sent
                        rec["channel_id"] = sent[0]["chat_id"]
                        rec["message_id"] = sent[0]["message_id"]
                        rec["published_at"] = int(time.time())
                        rec["auto_deleted"] = False
                        rec["auto_delete_at"] = None
                        rec["daily_last_publish_date"] = today
                        rec["daily_repost_count"] = int(rec.get("daily_repost_count", 0) or 0) + 1
                        rec["daily_11pm_done_date"] = today
                        rec["daily_delete_retry"] = False
                        rec.pop("daily_partial_messages", None)
                        rec.pop("daily_partial_targets", None)
                        rec.pop("daily_partial_date", None)
                        save_pending()
                    else:
                        rec["daily_partial_date"] = today
                        rec["daily_partial_messages"] = sent
                        rec["daily_partial_targets"] = sorted(completed)
                        save_pending()
                        log.error("11 PM rolling publish pending for %s: %s", pid, failures)

                # Expire only the oldest day after the 3-day window has rolled forward.
                for pid in expired:
                    PUBLISHED.pop(pid, None)
                if expired:
                    save_pending()
                send_daily_drops_to_active_channels(today)
        except Exception:
            log.exception("Daily rolling routine worker error")
        time.sleep(20)

def published_keyboard(pid):
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.row(types.InlineKeyboardButton("✏️ Edit All", callback_data=f"pubfeatures:{pid}"),
           types.InlineKeyboardButton("🔗 Edit Links", callback_data=f"publinks:{pid}"))
    kb.row(types.InlineKeyboardButton("🖼 Change Poster", callback_data=f"pubposter:{pid}"),
           types.InlineKeyboardButton("🔄 Refresh Post", callback_data=f"pubrefresh:{pid}"))
    kb.add(types.InlineKeyboardButton("⬇️ Preview Download Links", callback_data=f"pubdownload:{pid}"))
    kb.row(types.InlineKeyboardButton("⏱ Auto Delete / Reminder", callback_data=f"postschedule:{pid}"))
    kb.row(types.InlineKeyboardButton("🎯 Change Targets", callback_data=f"pubtargets:{pid}"),
           types.InlineKeyboardButton("🗑 Delete Published", callback_data=f"pubdeleteask:{pid}"))
    kb.add(types.InlineKeyboardButton("🔁 REPOST AGAIN", callback_data=f"repostagain:{pid}"))
    kb.add(types.InlineKeyboardButton("⬅️ Published List", callback_data="publist"))
    return kb


def render_published_list(chat_id, page=0):
    items = sorted(PUBLISHED.items(), key=lambda x: x[1].get("published_at", 0), reverse=True)
    kb = types.InlineKeyboardMarkup(row_width=1)
    if not items:
        kb.add(types.InlineKeyboardButton("⬅️ Main Menu", callback_data="mainmenu"))
        bot.send_message(chat_id, "📤 <b>Published Posts</b>\nஇன்னும் Published Post இல்லை.", reply_markup=kb)
        return
    start = page * 10
    for pid, record in items[start:start + 10]:
        title = record.get("post", {}).get("title", "Untitled")
        kb.add(types.InlineKeyboardButton("📤 " + str(title)[:55], callback_data=f"pubopen:{pid}"))
    nav = []
    if page > 0:
        nav.append(types.InlineKeyboardButton("⬅️ Previous", callback_data=f"pubpage:{page-1}"))
    if start + 10 < len(items):
        nav.append(types.InlineKeyboardButton("Next ➡️", callback_data=f"pubpage:{page+1}"))
    if nav:
        kb.row(*nav)
    kb.add(types.InlineKeyboardButton("🔎 Search Published Posts", callback_data="pubsearch"))
    kb.add(types.InlineKeyboardButton("⬅️ Main Menu", callback_data="mainmenu"))
    bot.send_message(chat_id, f"📤 <b>Published Posts</b>\nTotal: {len(items)} | Page {page+1}", reply_markup=kb)


def _is_missing_telegram_message(exc):
    """Return True only when Telegram confirms the stored message no longer exists."""
    message = str(exc).lower()
    return ("message to edit not found" in message
            or "message_id_invalid" in message
            or "message not found" in message)


def _publish_replacement_for_missing_message(chat_id, post, cap, markup):
    """Publish the updated post when its old Telegram message was deleted/missing."""
    poster = ((post.get("premium_thumbnail_file_id")
               if post.get("thumbnail_mode") == "premium" else None)
              or post.get("poster"))
    if poster:
        try:
            return telegram_api_retry(bot.send_photo, chat_id, poster,
                                      caption=cap, reply_markup=markup)
        except Exception:
            log.exception("Replacement photo publish failed for %s; trying text", chat_id)
    return telegram_api_retry(bot.send_message, chat_id, cap,
                              reply_markup=markup, disable_web_page_preview=True)


def edit_published_message(pid):
    """Edit published messages; replace a destination post automatically if it is missing."""
    record = PUBLISHED.get(pid)
    if not record:
        raise ValueError("Published record not found")
    post = record.get("post", {})
    cap = caption(post)
    markup = download_keyboard(post)
    destinations = record.get("messages") or [{
        "chat_id": record.get("channel_id", CHANNEL_ID),
        "message_id": record.get("message_id")
    }]
    record["messages"] = destinations
    errors = []
    updated = 0
    auto_reposted = 0

    for destination in destinations:
        chat_id = destination.get("chat_id")
        message_id = destination.get("message_id")
        if not chat_id or not message_id:
            continue
        try:
            try:
                if post.get("poster"):
                    media_id = ((post.get("premium_thumbnail_file_id")
                                 if post.get("thumbnail_mode") == "premium" else None)
                                or post.get("poster"))
                    media = types.InputMediaPhoto(media=media_id, caption=cap, parse_mode="HTML")
                    bot.edit_message_media(media, chat_id, int(message_id), reply_markup=markup)
                else:
                    bot.edit_message_text(cap, chat_id=chat_id, message_id=int(message_id),
                                          reply_markup=markup, parse_mode="HTML",
                                          disable_web_page_preview=True)
                updated += 1
                continue
            except Exception as edit_exc:
                if _is_missing_telegram_message(edit_exc):
                    log.warning("Stored post %s/%s is missing; publishing replacement", chat_id, message_id)
                    replacement = _publish_replacement_for_missing_message(chat_id, post, cap, markup)
                    destination["chat_id"] = chat_id
                    destination["message_id"] = replacement.message_id
                    updated += 1
                    auto_reposted += 1
                    continue

                error_text = str(edit_exc).lower()
                # Retry the alternate edit API only for media/text format mismatches.
                if "there is no text in the message to edit" in error_text:
                    try:
                        bot.edit_message_caption(chat_id=chat_id, message_id=int(message_id),
                                                 caption=cap, reply_markup=markup, parse_mode="HTML")
                    except Exception as retry_exc:
                        if not _is_missing_telegram_message(retry_exc):
                            raise
                        replacement = _publish_replacement_for_missing_message(chat_id, post, cap, markup)
                        destination["chat_id"] = chat_id
                        destination["message_id"] = replacement.message_id
                        updated += 1
                        auto_reposted += 1
                        continue
                    updated += 1
                    continue
                if "message is not a media message" in error_text or "there is no media" in error_text:
                    try:
                        bot.edit_message_text(cap, chat_id=chat_id, message_id=int(message_id),
                                              reply_markup=markup, parse_mode="HTML",
                                              disable_web_page_preview=True)
                    except Exception as retry_exc:
                        if not _is_missing_telegram_message(retry_exc):
                            raise
                        replacement = _publish_replacement_for_missing_message(chat_id, post, cap, markup)
                        destination["chat_id"] = chat_id
                        destination["message_id"] = replacement.message_id
                        updated += 1
                        auto_reposted += 1
                        continue
                    updated += 1
                    continue
                raise
        except Exception as exc:
            errors.append(f"{chat_id}/{message_id}: {exc}")
            log.exception("Could not edit or replace published post %s in %s", pid, chat_id)

    if updated == 0:
        raise RuntimeError("Published post could not be edited or reposted: " + "; ".join(errors))
    record["last_edit_auto_reposted"] = auto_reposted
    record["updated_at"] = int(time.time())
    save_pending()
    if errors:
        log.warning("Published post %s updated/reposted in %s destination(s); failures: %s",
                    pid, updated, "; ".join(errors))
    if auto_reposted:
        log.info("Published post %s automatically reposted in %s missing destination(s)", pid, auto_reposted)
    return updated

def only_admin(call):
    return bool(call.from_user and call.from_user.id == ADMIN_ID)


@bot.message_handler(commands=["setdirectfiles"])
def set_direct_files_command(message):
    global DIRECT_FILES_BOT_USERNAME
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    parts = (message.text or "").split(maxsplit=1)
    if len(parts) == 1:
        current = ("@" + DIRECT_FILES_BOT_USERNAME) if DIRECT_FILES_BOT_USERNAME else "அமைக்கப்படவில்லை"
        return bot.reply_to(message, f"✨ <b>Direct Files Bot</b>: {esc(current)}\nஅமைக்க: <code>/setdirectfiles @BotUsername</code>")
    username = parts[1].strip().split()[0].lstrip("@")
    if not re.fullmatch(r"[A-Za-z0-9_]{5,32}", username):
        return bot.reply_to(message, "❌ சரியான Telegram Bot username கொடுக்கவும். உதா: <code>/setdirectfiles @MyFilesBot</code>")
    DIRECT_FILES_BOT_USERNAME = username
    save_config()
    return bot.reply_to(message, f"✅ Direct Files button அமைக்கப்பட்டது: <b>@{esc(username)}</b>\nபுதிய posts-ல் HOW TO DOWNLOAD-க்கு கீழே வரும்.")

@bot.message_handler(commands=["deldirectfiles"])
def delete_direct_files_command(message):
    global DIRECT_FILES_BOT_USERNAME
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    DIRECT_FILES_BOT_USERNAME = ""
    save_config()
    return bot.reply_to(message, "✅ Direct Files button நீக்கப்பட்டது.")

@bot.message_handler(regexp=r"^/setchannel\d*(?:@\w+)?(?:\s|$)")
def set_channel_slot(message):
    """Replace a configured publish target slot and detach the old target from future reposts."""
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    raw = (message.text or "").split(maxsplit=1)
    command = raw[0].split("@")[0]
    match = re.fullmatch(r"/setchannel(\d*)", command, re.I)
    if not match or len(raw) < 2:
        return bot.reply_to(message, "பயன்பாடு: /setchannel1 -1001234567890\nஅல்லது /setchannel 1 -1001234567890")
    slot_text = match.group(1)
    value_text = raw[1].strip()
    if not slot_text:
        parts = value_text.split(maxsplit=1)
        if len(parts) == 2 and parts[0].isdigit():
            slot_text, value_text = parts
        else:
            slot_text = "1"
    if not re.fullmatch(r"-100\d+|@[A-Za-z0-9_]+", value_text):
        return bot.reply_to(message, "❌ சரியான Channel ID (-100...) அல்லது @username அனுப்புங்கள்.")
    slot = int(slot_text)
    if slot < 1 or slot > 100:
        return bot.reply_to(message, "❌ Channel slot 1 முதல் 100 வரை இருக்க வேண்டும்.")
    old = TARGETS[slot-1] if slot <= len(TARGETS) else None
    if old and old in TARGETS:
        TARGETS.remove(old)
    TARGETS.insert(min(slot-1, len(TARGETS)), value_text)
    TARGETS = list(dict.fromkeys(TARGETS))
    # Future reposts must not use removed channels. Keep old message references
    # so existing posts can still be edited/deleted in their historical channels.
    for rec in PUBLISHED.values():
        rec["target_channels"] = [x for x in (rec.get("target_channels") or []) if str(x) != str(old)]
        rec["selected_targets"] = [x for x in (rec.get("selected_targets") or []) if str(x) != str(old)]
    for post in PENDING.values():
        post["selected_targets"] = [x for x in (post.get("selected_targets") or []) if str(x) != str(old)]
    save_config(); save_pending()
    bot.reply_to(message, f"✅ <b>Publish Channel Updated</b>\nSlot: {slot}\nOld: <code>{esc(old or 'Empty')}</code>\nNew: <code>{esc(value_text)}</code>\n\nஇனி புதிய Publish / Repost-ல் பழைய Channel பயன்படுத்தப்படாது.")


@bot.message_handler(commands=["addtarget"])
def add_target(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")

    # Accept multiple /addtarget commands or IDs in one message, one per line.
    raw = message.text or ""
    values = re.findall(r"-100\d+|@[A-Za-z0-9_]+", raw)
    # Also accept a single bare numeric chat ID after the command.
    if not values:
        tail = raw.partition(" ")[2].strip()
        if tail and re.fullmatch(r"-?\d+", tail):
            values = [tail]

    if not values:
        return bot.reply_to(
            message,
            "பயன்பாடு:\n/addtarget -1001234567890\n/addtarget -1002345678901\n/addtarget -1003456789012\n\nஒரே message-ல் பல ID-களை அனுப்பலாம்."
        )

    added, duplicates = [], []
    for value in values:
        value = value.strip()
        if value in TARGETS:
            duplicates.append(value)
            continue
        TARGETS.append(value)
        added.append(value)
        # Resolve and cache its display name for /targets and the publish picker.
        target_display_name(value)

    if added or duplicates:
        save_config()

    lines = ["✅ <b>Bulk Target Add Result</b>"]
    if added:
        lines.append(f"\n<b>Added: {len(added)}</b>")
        for value in added:
            lines.append(f"• {esc(target_display_name(value))} — <code>{esc(value)}</code>")
    if duplicates:
        lines.append(f"\n⏭ <b>Already Exists: {len(duplicates)}</b>")
        for value in duplicates:
            lines.append(f"• <code>{esc(value)}</code>")
    lines.append(f"\n📢 Total Targets: <b>{len(TARGETS)}</b>")
    lines.append("\nபெயர் கிடைக்கவில்லை என்றால் Bot-ஐ அந்த Channel-ல் Admin ஆக சேர்க்கவும்.")
    bot.reply_to(message, "\n".join(lines))


@bot.message_handler(commands=["removetarget"])
def remove_target(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    value = (message.text or "").partition(" ")[2].strip()
    if not value:
        return bot.reply_to(message, "பயன்பாடு: /removetarget @channel")
    if value in TARGETS:
        TARGETS.remove(value)
        save_config()
        return bot.reply_to(message, "✅ Destination நீக்கப்பட்டது: " + esc(value))
    bot.reply_to(message, "இந்த Destination பட்டியலில் இல்லை.")


@bot.message_handler(commands=["targets"])
def list_targets(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    target_rows = []
    for i, x in enumerate(TARGETS):
        d = check_target_diagnostic(x)
        target_rows.append(
            f"{i+1}. <b>{esc(d['name'] or 'பெயர் கிடைக்கவில்லை')}</b>\n"
            f"   <code>{esc(x)}</code> — {esc(d['error'] or 'OK')}"
        )
    lines = "\n".join(target_rows) or "இன்னும் Destination இல்லை."
    bot.reply_to(
        message,
        "📢 <b>Publish Destinations</b>\n" + lines +
        "\n\nBulk Add: ஒரே message-ல் பல /addtarget ID-களை அனுப்பலாம்.\n/removetarget -100xxxxxxxxxx"
    )


@bot.message_handler(commands=["setsticker"])
def set_sticker_prompt(message):
    global WAITING_STICKER_ADMINS
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    WAITING_STICKER_ADMINS.add(message.from_user.id)
    bot.reply_to(message, "🎟️ இப்போது ஒரு Sticker அனுப்புங்கள். அது அடுத்த Publish-களில் Post-க்கு உடனே வரும்.")


@bot.message_handler(commands=["delsticker"])
def delete_sticker(message):
    global STICKER_FILE_ID
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    STICKER_FILE_ID = ""
    save_config()
    bot.reply_to(message, "✅ Auto Sticker நீக்கப்பட்டது.")


@bot.message_handler(content_types=["sticker"])
def receive_sticker(message):
    global STICKER_FILE_ID
    if not is_admin_user(message.from_user) or message.from_user.id not in WAITING_STICKER_ADMINS:
        return
    STICKER_FILE_ID = message.sticker.file_id
    WAITING_STICKER_ADMINS.discard(message.from_user.id)
    save_config()
    bot.reply_to(message, "✅ Sticker சேமிக்கப்பட்டது! இனி ஒவ்வொரு successful publish-க்கும் அடுத்ததாக வரும்.\nமாற்ற /setsticker | நீக்க /delsticker")


@bot.message_handler(commands=["id"])
def show_chat_id(message):
    """Show the current chat ID so admins can verify group/channel destinations."""
    chat = message.chat
    chat_title = getattr(chat, "title", None) or getattr(chat, "username", None) or "Private Chat"
    chat_type = getattr(chat, "type", "unknown")
    response = (
        "🆔 <b>Chat Information</b>\n\n"
        f"📌 Chat ID: <code>{chat.id}</code>\n"
        f"💬 Type: <code>{esc(chat_type)}</code>\n"
        f"🏷️ Name: {esc(chat_title)}"
    )
    if message.from_user:
        response += f"\n👤 Your User ID: <code>{message.from_user.id}</code>"
    bot.reply_to(message, response)


@bot.message_handler(commands=["start", "help"])
def start(message):
    if message.from_user:
        USER_REGISTRY[str(message.from_user.id)] = {"id": message.from_user.id, "username": message.from_user.username or "", "first_name": message.from_user.first_name or "", "last_seen": int(time.time())}
        save_config()
        if str(message.from_user.id) in BLOCKED_USERS:
            return bot.reply_to(message, "⛔ இந்த Bot-ஐ பயன்படுத்த உங்களுக்கு அனுமதி இல்லை.")
    if WELCOME_MESSAGE != "":
        # Welcome text is user-authored: disable parsing so HTML-like text,
        # symbols, links and line breaks are delivered literally and unchanged.
        bot.send_message(message.chat.id, WELCOME_MESSAGE, parse_mode="", disable_web_page_preview=True)
    else:
        bot.send_message(
            message.chat.id,
            "🎬 <b>My Cini Spot Preview Bot Ready!</b>\n\n"
            "Movie / Web Series details + Download links அனுப்புங்கள்.\n"
            "முதலில் Preview வரும். Edit செய்து சரிபார்த்த பிறகு Approve கொடுக்கலாம்.\n\n"
            "Admin: /today /posts /stats /targets /checktargets /status /pendingids /schedulepost /unschedule /addtarget /removetarget /panel /backup /restore /checklinks /users /blockuser /unblockuser /setwelcome /setdirectfiles /deldirectfiles"
        )


@bot.message_handler(commands=["setwelcome"])
def set_welcome_command(message):
    global WELCOME_MESSAGE
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும் இந்த command பயன்படுத்தலாம்.")
    raw_command = message.text or ""
    # Remove only the command token and its first separator; preserve the
    # remainder exactly, including leading/trailing spaces and newlines.
    match = re.match(r"^/\S+(?:[ \t])?", raw_command)
    value = raw_command[match.end():] if match else ""
    if value != "":
        if len(value) > 4096:
            return bot.reply_to(message, "❌ Welcome message 4096 characters-க்குள் இருக்க வேண்டும்.")
        WELCOME_MESSAGE = value
        save_config()
        WAITING_WELCOME_ADMINS.discard(message.from_user.id)
        return bot.reply_to(message, "✅ Welcome message save செய்யப்பட்டது. இனி /start செய்யும் users-க்கு இந்த message வரும்.\nமாற்ற: /setwelcome\nநீக்க: /delwelcome")
    WAITING_WELCOME_ADMINS.add(message.from_user.id)
    bot.reply_to(message, "👋 புதிய users /start செய்யும்போது அனுப்ப வேண்டிய Welcome Message-ஐ இப்போது அனுப்புங்கள்.\nநீக்க: /delwelcome")


@bot.message_handler(commands=["delwelcome"])
def delete_welcome_command(message):
    global WELCOME_MESSAGE
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    WELCOME_MESSAGE = ""
    WAITING_WELCOME_ADMINS.discard(message.from_user.id)
    save_config()
    bot.reply_to(message, "✅ Custom Welcome Message நீக்கப்பட்டது. இனி default /start message வரும்.")


@bot.message_handler(commands=["stats"])
def stats(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    total_links = sum(len(x.get("links", [])) for x in PENDING.values()) + sum(len(x.get("post", {}).get("links", [])) for x in PUBLISHED.values())
    bot.reply_to(message,
        "📊 <b>My Cini Spot Bot Statistics</b>\n\n"
        f"📝 Pending Posts: <b>{len(PENDING)}</b>\n"
        f"📤 Published Posts: <b>{len(PUBLISHED)}</b>\n"
        f"📢 Configured Targets: <b>{len(TARGETS)}</b>\n"
        f"🔗 Stored Download Links: <b>{total_links}</b>")


@bot.message_handler(commands=["posts"])
def posts(message):
    if not message.from_user or message.from_user.id != ADMIN_ID:
        bot.reply_to(message, "❌ Admin மட்டும்.")
        return
    kb = types.InlineKeyboardMarkup(row_width=1)
    kb.add(types.InlineKeyboardButton(f"📝 Pending Posts ({len(PENDING)})", callback_data="pendinglist"))
    kb.add(types.InlineKeyboardButton(f"📤 Published Posts ({len(PUBLISHED)})", callback_data="publist"))
    bot.reply_to(message, "🎬 <b>My Cini Spot – Post Manager</b>\nஎந்த பட்டியலை திறக்க வேண்டும்?", reply_markup=kb)


@bot.message_handler(commands=["cancel"])
def cancel_edit(message):
    state = USER_DRAFT.pop(str(message.chat.id), None)
    if state and state.get("pid") in PENDING:
        send_preview(message.chat.id, state["pid"])
    elif state and state.get("target") == "published" and state.get("pid") in PUBLISHED:
        bot.reply_to(message, "↩️ Edit cancelled. பழைய Channel Post மாற்றப்படவில்லை.")
    else:
        bot.reply_to(message, "❎ Edit cancelled.")



def process_post_message(message, post_text, photo_file_id=""):
    if not message.from_user or message.from_user.is_bot:
        return
    try:
        uid = str(message.from_user.id)
        USER_REGISTRY[uid] = {"id": message.from_user.id, "username": message.from_user.username or "", "first_name": message.from_user.first_name or "", "last_seen": int(time.time())}
        if uid in BLOCKED_USERS:
            bot.reply_to(message, "⛔ இந்த Bot-ஐ பயன்படுத்த உங்களுக்கு அனுமதி இல்லை.")
            return
        # Search the complete Published archive by title (case-insensitive).
        state = USER_DRAFT.get(str(message.chat.id))
        if state and state.get("action") == "published_search" and message.from_user.id == ADMIN_ID:
            query = (post_text or "").strip().lower()
            USER_DRAFT.pop(str(message.chat.id), None)
            matches = [(pid, rec) for pid, rec in PUBLISHED.items()
                       if query in str((rec.get("post") or {}).get("title") or "").lower()]
            matches.sort(key=lambda x: int(x[1].get("published_at") or 0), reverse=True)
            kb = types.InlineKeyboardMarkup(row_width=1)
            for pid, rec in matches[:50]:
                kb.add(types.InlineKeyboardButton("📤 " + str((rec.get("post") or {}).get("title") or "Untitled")[:55], callback_data=f"pubopen:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Published List", callback_data="publist"))
            bot.reply_to(message, f"🔎 <b>Search Results</b> — {len(matches)} match(es)", reply_markup=kb)
            return

        # Admin can set the persistent /start welcome message by sending the next text.
        if message.from_user.id == ADMIN_ID and message.from_user.id in WAITING_WELCOME_ADMINS:
            # Preserve the admin's welcome message exactly as sent.
            value = post_text if post_text is not None else ""
            if value == "":
                bot.reply_to(message, "❌ காலியான message சேமிக்க முடியாது. Welcome text அனுப்புங்கள் அல்லது /delwelcome பயன்படுத்துங்கள்.")
                return
            if len(value) > 4096:
                bot.reply_to(message, "❌ Welcome message 4096 characters-க்குள் இருக்க வேண்டும்.")
                return
            global WELCOME_MESSAGE
            WELCOME_MESSAGE = value
            WAITING_WELCOME_ADMINS.discard(message.from_user.id)
            save_config()
            bot.reply_to(message, "✅ Welcome Message சேமிக்கப்பட்டது! இனி புதிய users /start செய்தால் இந்த message தானாக வரும்.\nமாற்ற: /setwelcome | நீக்க: /delwelcome")
            return
        # Handle manual poster upload requested from Change Poster.
        state = USER_DRAFT.get(str(message.chat.id))
        if state and state.get("waiting") and message.from_user.id == ADMIN_ID:
            pid = state.get("pid")
            action = state.get("action")

            # Optional Notes appended after #FastDownload in this post caption.
            if action == "thumbnail_notes":
                if pid not in PENDING:
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, "⚠️ Post draft கிடைக்கவில்லை. மீண்டும் Post அனுப்புங்கள்.")
                    return
                note = (post_text or "").strip()
                if not note:
                    bot.reply_to(message, "❌ Notes காலியாக இருக்கக்கூடாது. Text அனுப்புங்கள் அல்லது /cancel செய்யுங்கள்.")
                    return
                PENDING[pid]["notes"] = note
                USER_DRAFT.pop(str(message.chat.id), None)
                save_pending()
                try:
                    bot.delete_message(message.chat.id, message.message_id)
                except Exception:
                    pass
                send_preview(message.chat.id, pid)
                bot.send_message(message.chat.id, "✅ Notes சேமிக்கப்பட்டது. Publish செய்யும்போது #FastDownload ⚡-க்கு கீழே சேரும்.")
                return

            # Missing poster prompt for a normal movie/web-series post.
            if action == "post_image_upload":
                if pid not in PENDING:
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, "⚠️ Post draft கிடைக்கவில்லை. மீண்டும் Post அனுப்புங்கள்.")
                    return
                if not photo_file_id:
                    bot.reply_to(message, "🖼️ இந்த Post-க்கு Photo upload செய்யுங்கள். வேண்டாம் என்றால் கீழே உள்ள Cancel button-ஐ அழுத்துங்கள்.")
                    return
                PENDING[pid]["poster"] = photo_file_id
                PENDING[pid]["poster_type"] = "telegram"
                save_pending()
                USER_DRAFT.pop(str(message.chat.id), None)
                try:
                    bot.delete_message(message.chat.id, message.message_id)
                except Exception:
                    log.info("Could not auto-delete uploaded post image message %s", message.message_id)
                start_thumbnail_preview(message.chat.id, pid)
                return

            # /post wizard: accept either plain text or a photo with caption.
            if action == "custom_post_content":
                if pid not in PENDING:
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, "⚠️ Custom Post draft கிடைக்கவில்லை. மீண்டும் /post அனுப்புங்கள்.")
                    return
                body = (post_text or "").strip()
                if photo_file_id:
                    if len(esc(body)) > 1024:
                        bot.reply_to(message, "❌ Photo caption 1024 characters-க்குள் இருக்க வேண்டும். சுருக்கி மீண்டும் Photo அனுப்புங்கள்.")
                        return
                    PENDING[pid]["poster"] = photo_file_id
                    PENDING[pid]["poster_type"] = "telegram"
                elif len(esc(body)) > 4096:
                    bot.reply_to(message, "❌ Text 4096 characters-க்குள் இருக்க வேண்டும்.")
                    return
                PENDING[pid]["custom_caption"] = body
                USER_DRAFT.pop(str(message.chat.id), None)
                save_pending()
                send_preview(message.chat.id, pid)
                bot.send_message(message.chat.id, "✅ Content சேர்க்கப்பட்டது. கீழே உள்ள Add URL Button மூலம் எத்தனை URL button வேண்டுமானாலும் சேர்க்கலாம்.")
                return

            # Add / edit URL buttons for a /post custom message.
            if action in ("custom_url_add",) or (action or "").startswith("custom_url_edit:"):
                if pid not in PENDING or not PENDING[pid].get("is_custom_message_post"):
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, "⚠️ Custom Post கிடைக்கவில்லை.")
                    return
                parts = [x.strip() for x in (post_text or "").splitlines() if x.strip()]
                if len(parts) < 2 or not valid_http_url(parts[-1]):
                    bot.reply_to(message, "❌ இந்த format-ல் அனுப்புங்கள்:\n<code>Button Name</code>\n<code>https://example.com</code>\n\n/cancel - Cancel")
                    return
                links = PENDING[pid].setdefault("links", [])
                if action == "custom_url_add":
                    if len(links) >= 48:
                        bot.reply_to(message, "❌ இந்த Custom Post-க்கு அதிகபட்சம் 48 URL buttons சேர்க்கலாம். Telegram-ன் menu button வரம்பை மீறாமல் Manage செய்ய இதை வைத்துள்ளேன்.")
                        return
                    used = {x.get("emoji") for x in links if x.get("custom_url_button")}
                    emoji = next((custom_button_emoji(n) for n in range(100) if custom_button_emoji(n) not in used), custom_button_emoji(len(links)))
                    links.append({"label": parts[0][:24], "url": parts[-1], "emoji": emoji, "custom_url_button": True})
                else:
                    idx = int(action.split(":", 1)[1])
                    if not (0 <= idx < len(links)):
                        bot.reply_to(message, "⚠️ அந்த Button கிடைக்கவில்லை.")
                        return
                    old_item = links[idx]
                    old_item.update({"label": parts[0][:24], "url": parts[-1], "custom_url_button": True})
                    old_item.setdefault("emoji", "🔗")
                USER_DRAFT.pop(str(message.chat.id), None)
                save_pending()
                send_preview(message.chat.id, pid)
                bot.send_message(message.chat.id, "✅ URL Button சேமிக்கப்பட்டது.")
                return

            if (action or "").startswith("custom_saved_edit:"):
                parts = [x.strip() for x in (post_text or "").splitlines() if x.strip()]
                if len(parts) < 2 or not valid_http_url(parts[-1]):
                    bot.reply_to(message, "❌ இந்த format-ல் அனுப்புங்கள்:\n<code>Button Name</code>\n<code>https://example.com</code>\n\n/cancel - Cancel")
                    return
                idx = int(action.split(":", 1)[1])
                if not (0 <= idx < len(SAVED_CUSTOM_BUTTONS)):
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, "⚠️ Saved Button கிடைக்கவில்லை.")
                    return
                SAVED_CUSTOM_BUTTONS[idx].update({"label": parts[0][:24], "url": parts[-1], "custom_url_button": True})
                USER_DRAFT.pop(str(message.chat.id), None)
                save_config()
                bot.send_message(message.chat.id, "✅ Saved Button update செய்து சேமிக்கப்பட்டது.", reply_markup=saved_custom_buttons_keyboard(pid))
                return

            if action == "manual_poster_search":
                if photo_file_id or not (post_text or "").strip():
                    bot.reply_to(message, "Movie title + year அனுப்புங்கள். /cancel - Cancel")
                    return
                search_term = (post_text or "").strip()
                results = free_image_search(search_term + " movie poster", 10)
                if not results:
                    bot.reply_to(message, "❌ Manual poster search-ல் படம் கிடைக்கவில்லை.")
                    return
                IMAGE_CACHE[pid] = results
                USER_DRAFT.pop(str(message.chat.id), None)
                kb = types.InlineKeyboardMarkup(row_width=1)
                for idx, item in enumerate(results):
                    kb.add(types.InlineKeyboardButton(
                        f"🖼 {idx+1}. {item.get('source','Image')}"[:60],
                        callback_data=f"imgchoose:{pid}:{idx}"
                    ))
                kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"poster:{pid}"))
                if pid in PENDING:
                    render_screen(message.chat.id, pid,
                                  f"🔍 <b>Manual Poster Search</b>\n{esc(search_term)}\nபடத்தை தேர்வு செய்யுங்கள்:",
                                  kb)
                else:
                    bot.send_message(message.chat.id, "Draft not found; மீண்டும் முயற்சிக்கவும்.")
                return

            if action == "manual_poster" and state.get("target") != "published":
                if not photo_file_id:
                    bot.reply_to(message, "🖼 ஒரு Photo அனுப்புங்கள். /cancel - Cancel")
                    return
                if pid in PENDING and PENDING[pid].get("is_custom_message_post") and len(esc(PENDING[pid].get("custom_caption", ""))) > 1024:
                    bot.reply_to(message, "❌ இந்த Text Photo caption-க்கு அதிகமாக உள்ளது. முதலில் Edit Text மூலம் 1024 characters-க்குள் சுருக்குங்கள்.")
                    return
                if pid in PENDING:
                    PENDING[pid]["poster"] = photo_file_id
                    PENDING[pid]["poster_type"] = "telegram"
                    PENDING[pid].pop("poster_options", None)
                    PENDING[pid].pop("poster_index", None)
                    save_pending()
                    USER_DRAFT.pop(str(message.chat.id), None)
                    send_preview(message.chat.id, pid)
                    return
                USER_DRAFT.pop(str(message.chat.id), None)
                bot.reply_to(message, "⚠️ இந்த Draft கிடைக்கவில்லை. /posts-ல் மீண்டும் தேர்வு செய்து Poster Upload செய்யுங்கள்.")
                return

            # Schedule a pending post from its inline preview (IST, YYYY-MM-DD HH:MM).
            if action == "schedule_time" and pid in PENDING and post_text:
                try:
                    local_dt = parse_ist_datetime(post_text)
                    if local_dt.timestamp() <= time.time():
                        raise ValueError("Future time required")
                    if not PENDING[pid].get("links") and not PENDING[pid].get("is_custom_message_post"):
                        raise ValueError("At least one download link is required")
                    delete_at = PENDING[pid].get("auto_delete_at")
                    if delete_at and int(delete_at) <= int(local_dt.timestamp()):
                        raise ValueError("Delete time must be after the scheduled publish time")
                    PENDING[pid]["scheduled_at"] = int(local_dt.timestamp())
                    PENDING[pid]["scheduled_retry_at"] = int(local_dt.timestamp())
                    PENDING[pid]["selected_targets"] = list(PENDING[pid].get("selected_targets") or TARGETS)
                    if not PENDING[pid]["selected_targets"]:
                        raise ValueError("Add target channels first with /addtarget")
                    save_pending()
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, f"⏰ <b>Scheduled successfully</b>\n🎬 {esc(PENDING[pid].get('title'))}\n📅 {local_dt.strftime('%d-%m-%Y %I:%M %p')} IST\n📢 Targets: {len(PENDING[pid]['selected_targets'])}")
                    send_preview(message.chat.id, pid)
                except Exception as exc:
                    bot.reply_to(message, "❌ Date/time சரிபார்க்கவும். Format: <code>YYYY-MM-DD 11:00 AM</code> (IST).\n" + esc(exc))
                return

            # Auto-delete choices for a pending scheduled post.
            if action == "schedule_delete_nextday_time" and pid in PENDING and post_text:
                try:
                    clock = datetime.strptime(post_text.strip().upper(), "%I:%M %p").strftime("%I:%M %p")
                    publish_at = PENDING[pid].get("scheduled_at")
                    if not publish_at:
                        raise ValueError("முதலில் Set Publish Time அமைக்கவும்")
                    publish_dt = datetime.fromtimestamp(int(publish_at), IST)
                    next_date = publish_dt.date() + timedelta(days=1)
                    delete_dt = datetime.combine(next_date, datetime.strptime(clock, "%I:%M %p").time(), tzinfo=IST)
                    PENDING[pid]["auto_delete_mode"] = "next_day"
                    PENDING[pid]["auto_delete_clock"] = clock
                    PENDING[pid].pop("auto_delete_at", None)
                    PENDING[pid].pop("auto_delete_custom_datetime", None)
                    save_pending()
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message,
                        f"🗑 <b>Next Day Auto Delete Set!</b>\n🎬 {esc(PENDING[pid].get('title'))}\n"
                        f"📅 {next_date.strftime('%d-%m-%Y')}\n🕒 {clock} IST\n"
                        "Publish ஆன அடுத்த நாளில் இந்த நேரத்தில் Post தானாக Delete ஆகும்.")
                    send_preview(message.chat.id, pid)
                except Exception as exc:
                    bot.reply_to(message, "❌ நேரத்தை சரிபார்க்கவும். உதா: <code>06:00 PM</code>\n" + esc(exc))
                return

            if action == "schedule_delete_custom" and pid in PENDING and post_text:
                try:
                    delete_dt = parse_ist_datetime(post_text)
                    publish_at = PENDING[pid].get("scheduled_at")
                    if not publish_at:
                        raise ValueError("முதலில் Set Publish Time அமைக்கவும்")
                    if delete_dt.timestamp() <= int(publish_at):
                        raise ValueError("Delete time must be after publish time")
                    PENDING[pid]["auto_delete_mode"] = "custom"
                    PENDING[pid]["auto_delete_custom_datetime"] = delete_dt.strftime("%Y-%m-%d %I:%M %p")
                    PENDING[pid].pop("auto_delete_at", None)
                    save_pending()
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message, f"🗑 <b>Custom Auto Delete Set!</b>\n📅 {delete_dt.strftime('%d-%m-%Y %I:%M %p')} IST")
                    send_preview(message.chat.id, pid)
                except Exception as exc:
                    bot.reply_to(message, "❌ Format: <code>YYYY-MM-DD 11:00 PM</code>\n" + esc(exc))
                return

            if action == "schedule_delete_time" and pid in PENDING and post_text:
                try:
                    delete_dt = parse_ist_datetime(post_text)
                    publish_at = PENDING[pid].get("scheduled_at")
                    if publish_at and delete_dt.timestamp() <= int(publish_at):
                        raise ValueError("Delete time must be after the scheduled publish time")
                    if not publish_at and delete_dt.timestamp() <= time.time():
                        raise ValueError("Future delete time required")
                    PENDING[pid]["auto_delete_mode"] = "custom"
                    PENDING[pid]["auto_delete_custom_datetime"] = delete_dt.strftime("%Y-%m-%d %I:%M %p")
                    PENDING[pid].pop("auto_delete_at", None)
                    save_pending()
                    USER_DRAFT.pop(str(message.chat.id), None)
                    bot.reply_to(message,
                        f"🗑 <b>Delete Time Set</b>\n🎬 {esc(PENDING[pid].get('title'))}\n"
                        f"📅 {delete_dt.strftime('%d-%m-%Y %I:%M %p')} IST\n"
                        "Post publish ஆன பிறகு இந்த நேரத்தில் தானாக delete ஆகும்.")
                    send_preview(message.chat.id, pid)
                except Exception as exc:
                    bot.reply_to(message, "❌ Format: <code>YYYY-MM-DD 11:00 PM</code> (IST).\n" + esc(exc))
                return

            # Per-post scheduling settings (custom delete hours / reminder clock time).
            if state.get("target") == "post_settings" and pid in PUBLISHED and post_text:
                value = post_text.strip()
                rec = PUBLISHED[pid]
                if action == "delete_hours":
                    try:
                        hours = float(value)
                        if not (0.1 <= hours <= 8760): raise ValueError()
                    except Exception:
                        bot.reply_to(message, "1 முதல் 8760 வரை மணி நேரம் அனுப்புங்கள். உதா: 36")
                        return
                    rec["auto_delete_at"] = int(time.time() + hours * 3600)
                    rec["auto_delete_hours"] = hours
                    rec["auto_deleted"] = False
                elif action == "reminder_time":
                    try:
                        parsed = datetime.strptime(value, "%H:%M").time()
                        now_dt = ist_now()
                        due = datetime.combine(now_dt.date(), parsed, tzinfo=IST)
                        if due <= now_dt: due += timedelta(days=1)
                    except Exception:
                        bot.reply_to(message, "24-hour format-ல் நேரம் அனுப்புங்கள். உதா: 23:00")
                        return
                    rec["repost_reminder_at"] = int(due.timestamp())
                    rec["repost_reminder_sent"] = False
                save_pending()
                USER_DRAFT.pop(str(message.chat.id), None)
                txt, kb = post_schedule_keyboard(pid)
                bot.send_message(message.chat.id, "✅ Setting சேமிக்கப்பட்டது.\n\n" + txt, reply_markup=kb)
                return

            # Published edits are staged; channel messages change only after Confirm.
            if state.get("target") == "published" and pid in PUBLISHED:
                working = copy.deepcopy(state.get("working_post") or PUBLISHED[pid].get("post", {}))
                if action == "manual_poster":
                    if not photo_file_id:
                        bot.reply_to(message, "🖼 ஒரு Photo அனுப்புங்கள். /cancel - Cancel")
                        return
                    working["poster"] = photo_file_id
                    working["poster_type"] = "telegram"
                elif post_text:
                    value = post_text.strip()
                    if action == "addlink":
                        parts = value.splitlines()
                        if len(parts) < 2 or not valid_http_url(parts[-1].strip()):
                            bot.reply_to(message, "Format:\nButton Name\nhttps://example.com/file")
                            return
                        working.setdefault("links", []).append({"label": parts[0].strip()[:60], "url": parts[-1].strip()})
                    elif action and action.startswith("editlink:"):
                        idx = int(action.split(":")[1]); parts = value.splitlines()
                        if idx >= len(working.get("links", [])) or len(parts) < 2 or not valid_http_url(parts[-1].strip()):
                            bot.reply_to(message, "Format:\nButton Name\nhttps://example.com/file")
                            return
                        working["links"][idx] = {"label": parts[0].strip()[:60], "url": parts[-1].strip()}
                    else:
                        working[action] = "" if value.lower() in ("-", "clear", "none") else value
                else:
                    return
                normalize_links(working)
                fix_duplicate_caption(working)
                USER_DRAFT.pop(str(message.chat.id), None)
                published_edit_preview(message.chat.id, pid, working)
                bot.reply_to(message, "👆 Preview பார்க்கவும். Confirm செய்த பிறகே Channel Post Update ஆகும்.")
                return

            # Handle normal text edits before treating the message as a new post.
            if post_text and action != "manual_poster":
                if pid in PENDING:
                    value = post_text.strip()
                    if action == "custom_caption" and PENDING[pid].get("is_custom_message_post"):
                        limit = 1024 if PENDING[pid].get("poster") else 4096
                        if len(esc(value)) > limit:
                            bot.reply_to(message, f"❌ இந்த Post-க்கு caption {limit} characters-க்குள் இருக்க வேண்டும். Text-ஐ சுருக்கி மீண்டும் அனுப்புங்கள்.")
                            return
                    if action == "addlink":
                        parts = value.splitlines()
                        if len(parts) >= 2 and valid_http_url(parts[-1].strip()):
                            PENDING[pid]["links"].append({"label": parts[0].strip()[:60], "url": parts[-1].strip()})
                        else:
                            bot.reply_to(message, "Format:\nButton Name\nhttps://download-link")
                            return
                    elif action and action.startswith("editlink:"):
                        idx = int(action.split(":")[1])
                        parts = value.splitlines()
                        if idx < len(PENDING[pid]["links"]):
                            if len(parts) >= 2 and valid_http_url(parts[-1].strip()):
                                PENDING[pid]["links"][idx] = {"label": parts[0].strip()[:60], "url": parts[-1].strip()}
                            else:
                                bot.reply_to(message, "Format:\nButton Name\nhttps://download-link")
                                return
                    else:
                        PENDING[pid][action] = "" if value.lower() in ("-", "clear", "none") else value
                    fix_duplicate_caption(PENDING[pid])
                    save_pending()
                    USER_DRAFT.pop(str(message.chat.id), None)
                    send_preview(message.chat.id, pid)
                    return

        # New post may arrive as text-only or as a photo with caption.
        p = parse_message(post_text or "")
        try:
            attach_imdb_rating(p)
        except Exception:
            log.exception("IMDb rating lookup failed; continuing without rating")
        if photo_file_id:
            p["poster"] = photo_file_id
            p["poster_type"] = "telegram"

        existing = find_existing_post(p)
        if existing:
            target, existing_pid = existing
            with LOCK:
                if target == "pending":
                    existing_post = PENDING[existing_pid]
                    added, skipped = merge_download_links(existing_post, p)
                    if photo_file_id and not existing_post.get("poster"):
                        existing_post["poster"] = photo_file_id
                        existing_post["poster_type"] = "telegram"
                    if not existing_post.get("poster"):
                        try:
                            smart_auto_find_poster(existing_post, message.chat.id)
                        except Exception:
                            log.exception("Poster lookup failed while updating pending post; continuing without poster")
                    save_pending()
                    preview_chat = existing_post.get("ui_chat_id") or existing_post.get("submitted_chat") or message.chat.id
                    send_preview(preview_chat, existing_pid)
                    bot.reply_to(
                        message,
                        f"🔗 <b>Existing Pending Post updated</b>\n🎬 {esc(existing_post.get('title'))}\n"
                        f"✅ Links added: <b>{added}</b>\n⏭ Duplicates / filtered links skipped: <b>{skipped}</b>\n"
                        "புதிய Post உருவாக்கப்படவில்லை."
                    )
                    return

                record = PUBLISHED[existing_pid]
                existing_post = record.setdefault("post", {})
                added, skipped = merge_download_links(existing_post, p)
                record["published_at"] = int(time.time())
                if photo_file_id and not existing_post.get("poster"):
                    existing_post["poster"] = photo_file_id
                    existing_post["poster_type"] = "telegram"
                if not existing_post.get("poster"):
                    try:
                        smart_auto_find_poster(existing_post, message.chat.id)
                    except Exception:
                        log.exception("Poster lookup failed while updating published post; continuing without poster")
                save_pending()
                updated = edit_published_message(existing_pid)
                auto_reposted = int(record.get("last_edit_auto_reposted", 0) or 0)
                repost_kb = types.InlineKeyboardMarkup()
                repost_kb.add(types.InlineKeyboardButton(
                    "📢 Repost Updated Post",
                    callback_data=f"repostupdated:{existing_pid}"
                ))
                bot.reply_to(
                    message,
                    f"📤 <b>Existing Published Post updated</b>\\n🎬 {esc(existing_post.get('title'))}\\n"
                    f"✅ Links added: <b>{added}</b>\\n⏭ Duplicates / filtered links skipped: <b>{skipped}</b>\\n"
                    f"🔄 Updated destinations: <b>{updated}</b>\\n"
                    + (f"♻️ Missing old posts automatically reposted: <b>{auto_reposted}</b>\\n" if auto_reposted else "")
                    + "பழைய Post கிடைக்காத Channel-ல் updated Post தானாக publish செய்யப்பட்டது. கீழே உள்ள button-ஐ அழுத்தினால் எல்லா Target Channel-களிலும் தனியாக Repost செய்யலாம்.",
                    reply_markup=repost_kb
                )
                return

        pid = str(int(time.time() * 1000))
        PENDING[pid] = p
        PENDING[pid]["submitted_by"] = message.from_user.id
        PENDING[pid]["submitted_chat"] = message.chat.id
        PENDING[pid]["created"] = int(time.time())
        save_pending()

        # Automatically attach a poster (TMDB first; free image search fallback).
        if not photo_file_id:
            try:
                if smart_auto_find_poster(PENDING[pid], message.chat.id):
                    try:
                        prepare_poster_carousel(PENDING[pid], message.chat.id)
                    except Exception:
                        log.exception("Poster carousel preparation failed; keeping selected poster")
                    save_pending()
            except Exception:
                # Poster search is optional; the draft must still be usable without one.
                log.exception("Automatic poster lookup failed; creating draft without a poster")

        if not PENDING[pid].get("poster"):
            USER_DRAFT[str(message.chat.id)] = {"waiting": True, "pid": pid, "action": "post_image_upload"}
            kb = types.InlineKeyboardMarkup(row_width=1)
            kb.add(types.InlineKeyboardButton("❌ Cancel", callback_data=f"postimagecancel:{pid}"))
            bot.send_message(
                message.chat.id,
                "🖼️ <b>Please upload post image</b>\n\nஇந்த Post-க்கு image upload செய்யுங்கள். Upload செய்ததும் Premium Thumbnail Process தானாக தொடங்கும்.\nImage வேண்டாம் என்றால் Cancel அழுத்துங்கள்.",
                reply_markup=kb,
            )
            return
        start_thumbnail_preview(message.chat.id, pid)
        bot.reply_to(message, "👆 Post கிடைத்துவிட்டது. Premium Thumbnail Preview தயாராகிறது; பிடிக்கவில்லை என்றால் Original Poster / Old Post Design தேர்வு செய்யலாம்.")
    except Exception as exc:
        log.exception("Receiving post failed")
        notify_admin_error("Post Parsing / Processing", exc, "Incoming message")
        bot.reply_to(message, "❌ Post process செய்ய முடியவில்லை. Admin-க்கு error report அனுப்பப்பட்டுள்ளது.")


@bot.message_handler(content_types=["text"], func=lambda m: bool(m.text) and not m.text.startswith("/"))
def receive_post(message):
    process_post_message(message, message.text, "")


@bot.message_handler(content_types=["photo"])
def receive_photo_post(message):
    # If the admin is in manual-poster mode, treat this photo as the draft poster.
    # Otherwise accept a photo + caption as a normal post submission.
    photo_id = message.photo[-1].file_id if message.photo else ""
    process_post_message(message, message.caption or "", photo_id)


@bot.message_handler(content_types=["video", "document"], func=lambda m: (USER_DRAFT.get(str(m.chat.id)) or {}).get("action") == "instagram_video_upload")
def receive_instagram_video(message):
    state = USER_DRAFT.get(str(message.chat.id)) or {}
    if not state or state.get("action") != "instagram_video_upload":
        return
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    pid = state.get("pid")
    post = PENDING.get(pid)
    if not post:
        USER_DRAFT.pop(str(message.chat.id), None)
        return bot.reply_to(message, "Draft கிடைக்கவில்லை. மீண்டும் முயற்சிக்கவும்.")
    media = message.video or message.document
    if not media:
        return bot.reply_to(message, "MP4 video file அனுப்புங்கள்.")
    mime = (getattr(media, "mime_type", "") or "").lower()
    name = (getattr(media, "file_name", "") or "").lower()
    if mime != "video/mp4" and not name.endswith(".mp4"):
        return bot.reply_to(message, "❌ MP4 video மட்டும் ஏற்கப்படும்.")
    size = int(getattr(media, "file_size", 0) or 0)
    if size > 100 * 1024 * 1024:
        return bot.reply_to(message, "❌ Video 100 MB-க்குள் இருக்க வேண்டும்.")
    post["instagram_video_file_id"] = media.file_id
    post["instagram_video_name"] = getattr(media, "file_name", "") or "reel.mp4"
    post.pop("instagram_media_id", None)
    post.pop("instagram_status", None)
    post.pop("instagram_error", None)
    USER_DRAFT.pop(str(message.chat.id), None)
    save_pending()
    bot.reply_to(message, "✅ Reel video இந்த Post-க்கு இணைக்கப்பட்டது. Publish செய்யும்போது Instagram Reel ஆகும்.")
    send_preview(message.chat.id, pid)


def _publish_selected_targets_task(pid, targets, admin_chat_id, ui_message_id):
    """Publish selected destinations in one background task and show one final result."""
    successes, failures = [], []
    evening_auto_queued = False
    try:
        now_for_queue = ist_now()
        if 19 <= now_for_queue.hour < 23:
            with LOCK:
                queued_post = PENDING.get(pid)
                if not queued_post:
                    return
                existing = PUBLISHED.get(pid, {})
                target_list = list(dict.fromkeys(targets or queued_post.get("selected_targets") or queued_post.get("target_channels") or []))
                if not target_list:
                    target_list = list(dict.fromkeys(TARGETS))
                PUBLISHED[pid] = {
                    "post": json.loads(json.dumps(queued_post)),
                    "channel_id": None,
                    "message_id": None,
                    "messages": [],
                    "target_channels": target_list,
                    "published_at": int(time.time()),
                    "auto_delete_at": None,
                    "repost_reminder_at": existing.get("repost_reminder_at"),
                    "auto_deleted": False,
                    "daily_cycle": True,
                    "daily_original_date": now_for_queue.strftime("%Y-%m-%d"),
                    "daily_last_publish_date": now_for_queue.strftime("%Y-%m-%d"),
                    "daily_repost_count": 0,
                    "daily_11pm_done_date": None,
                    "daily_queued_for_11pm": True,
                    "daily_queue_date": now_for_queue.strftime("%Y-%m-%d"),
                    "daily_deleted_channels": list(target_list),
                    "daily_delete_date": now_for_queue.strftime("%Y-%m-%d"),
                    "_rolling_cycle_initialized": True,
                }
                PENDING.pop(pid, None)
                save_pending()
            try:
                bot.send_message(admin_chat_id,
                    f"🌙 <b>11 PM QUEUE-ல் சேமிக்கப்பட்டது</b>\n🎬 {esc(queued_post.get('title') or 'Post')}\n"
                    "✅ Database-ல் Save செய்யப்பட்டது. 11 PM-க்கு Channel-ல் வெளியிடப்படும்.")
            except Exception:
                log.exception("Could not notify admin about 11 PM queued post")
            return
        with LOCK:
            post = PENDING.get(pid)
            if not post:
                return
            already_done = {str(x) for x in post.get("published_targets", [])}
        for target in targets:
            if str(target) in already_done:
                continue
            try:
                target_post = copy.deepcopy(post)
                if target_post.get("is_daily_release_report"):
                    target_post["report_html"] = _daily_release_report_text(target_chat_id=target)
                result = publish_to_channel(target_post, [target], pid=pid)
                if result:
                    successes.extend(result)
                    already_done.add(str(target))
                    with LOCK:
                        if pid in PENDING:
                            PENDING[pid]["published_targets"] = sorted(already_done)
                            save_pending()
            except Exception as exc:
                failures.append((target, str(exc)))
                log.exception("Publish failed for target %s", target)
                notify_admin_error("Publish", exc, str(target))
        with LOCK:
            current = PENDING.get(pid)
            if current is None:
                return
            if successes:
                existing = PUBLISHED.get(pid, {})
                all_messages = list(existing.get("messages", [])) + successes
                all_targets = list(dict.fromkeys(existing.get("target_channels", []) + [x["chat_id"] for x in successes]))
                PUBLISHED[pid] = {
                    "post": json.loads(json.dumps(current)),
                    "channel_id": all_messages[0]["chat_id"],
                    "message_id": all_messages[0]["message_id"],
                    "messages": all_messages,
                    "target_channels": all_targets,
                    "published_at": int(time.time()),
                    "auto_delete_at": existing.get("auto_delete_at"),
                    "repost_reminder_at": existing.get("repost_reminder_at"),
                    "auto_deleted": False,
                    "repost_reminder_sent": existing.get("repost_reminder_sent", False),
                    "daily_cycle": not bool(current.get("is_daily_release_report")),
                    "is_daily_release_report": bool(current.get("is_daily_release_report")),
                    "daily_repost_date": existing.get("daily_repost_date"),
                    "daily_delete_date": existing.get("daily_delete_date"),
                    "daily_cycle_stopped": existing.get("daily_cycle_stopped", False),
                    "daily_original_date": existing.get("daily_original_date") or ist_now().strftime("%Y-%m-%d"),
                    "daily_last_publish_date": existing.get("daily_last_publish_date") or ist_now().strftime("%Y-%m-%d"),
                    "daily_repost_count": int(existing.get("daily_repost_count", 0) or 0),
                    "daily_11pm_done_date": existing.get("daily_11pm_done_date"),
                    "daily_7pm_processed_date": existing.get("daily_7pm_processed_date"),
                    "_rolling_cycle_initialized": True
                }
            remaining = [x for x in targets if str(x) not in already_done]
            if not remaining:
                PENDING.pop(pid, None)
            else:
                current["selected_targets"] = remaining
                current["scheduled_at"] = int(time.time()) + 300
                current["scheduled_retry_at"] = int(time.time()) + 300
            # Posts first published between 7 PM and 11 PM are visible only briefly:
            # queue them automatically for the 11 PM repost, then delete the first copy.
            evening_now = ist_now()
            if successes and 19 <= evening_now.hour < 23:
                rec = PUBLISHED.get(pid)
                if rec:
                    rec["daily_cycle"] = True
                    rec["daily_cycle_stopped"] = False
                    rec["daily_repost_date"] = evening_now.strftime("%Y-%m-%d")
                    rec["daily_deleted_channels"] = list(dict.fromkeys(x.get("chat_id") for x in (rec.get("messages") or []) if x.get("chat_id")))
                    rec["daily_evening_auto_queue"] = True
                    rec["daily_evening_queue_date"] = evening_now.strftime("%Y-%m-%d")
                    evening_auto_queued = True
                    save_pending()
            save_pending()
        if evening_auto_queued:
            # Delete the just-published copies (including their sticker messages).
            # Keep the post data and queue marker for the 11 PM publish.
            deleted = delete_published_copies(pid)
            if deleted < 0:
                log.warning("Evening first-copy delete failed for %s; scheduled retry remains active", pid)
            else:
                rec = PUBLISHED.get(pid)
                if rec:
                    rec["daily_evening_first_copy_deleted"] = True
                    save_pending()
        if not remaining and post.get("instagram_enabled"):
            try:
                publish_instagram_once(pid, PUBLISHED.get(pid, {}).get("post", post))
            except Exception as ig_exc:
                notify_admin_error("Instagram Publish", ig_exc, str(post.get("title") or pid))
                try:
                    bot.send_message(admin_chat_id,
                        f"⚠️ <b>Instagram Publish Failed</b>\n🎬 {esc(post.get('title') or 'Post')}\n"
                        f"{esc(str(ig_exc)[:500])}\n/instaretry {esc(pid)}")
                except Exception:
                    log.exception("Could not notify admin about Instagram failure")
        report = [
            "📢 <b>POST PUBLISHED SUCCESSFULLY</b>" if successes and not failures else "📢 <b>PUBLISH RESULT</b>",
            f"🎬 {esc(post.get('title') or 'Post')}",
            "<b>Published Channels:</b>",
        ]
        for destination in successes:
            report.append(f"✅ {esc(target_display_name(destination.get('chat_id')))} — Success")
        for target, error in failures:
            report.append(f"❌ {esc(target_display_name(target))} — Failed: {esc(str(error)[:180])}")
        report.extend([f"\n✅ Successful: <b>{len(successes)}</b>", f"❌ Failed: <b>{len(failures)}</b>"])
        if successes:
            report.append(f"🆔 Post ID: <code>{esc(pid)}</code>")
        for target, error in failures:
            report.append(f"\n🔴 {esc(target_display_name(target))} — <code>{esc(target)}</code>")
            report.append(f"<i>{esc(str(error)[:180])}</i>")
        if remaining:
            report.append("\n⏳ Failed channels 5 நிமிடங்களில் தானாக Retry செய்யப்படும்.")
            report.append("Channel permissions சரிபார்க்கவும்.")
            if PENDING.get(pid):
                render_screen(admin_chat_id, pid, "\n".join(report), target_selection_keyboard(pid, remaining))
        else:
            result_kb = types.InlineKeyboardMarkup()
            if successes:
                result_kb.add(types.InlineKeyboardButton("🔁 REPOST AGAIN", callback_data=f"repostagain:{pid}"))
            try:
                _edit_ui(admin_chat_id, ui_message_id, "\n".join(report), result_kb if successes else None,
                        has_photo=bool(post.get("ui_has_photo")))
            except Exception:
                try:
                    bot.send_message(admin_chat_id, "\n".join(report))
                except Exception:
                    log.exception("Could not deliver final publish result")
    except Exception:
        log.exception("Unified publish task crashed for %s", pid)
        notify_admin_error("Unified Publish Task", "Unexpected worker failure", pid)
        try:
            bot.send_message(admin_chat_id, "❌ Publish task-ல் பிழை. /status மூலம் சரிபார்க்கவும்.")
        except Exception:
            pass
    finally:
        PUBLISH_TASKS.discard(pid)


def saved_custom_buttons_keyboard(pid):
    kb = types.InlineKeyboardMarkup(row_width=1)
    for i, item in enumerate(SAVED_CUSTOM_BUTTONS):
        label = (item.get("label") or f"Button {i+1}")[:28]
        emoji = item.get("emoji") or custom_button_emoji(i)
        kb.row(types.InlineKeyboardButton(f"✏️ {emoji} {label}", callback_data=f"customsavededit:{pid}:{i}"),
               types.InlineKeyboardButton("🗑 Delete", callback_data=f"customsaveddel:{pid}:{i}"))
    kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
    return kb


@bot.callback_query_handler(func=lambda c: True)
def callbacks(call):
    if not only_admin(call):
        bot.answer_callback_query(call.id, "Admin மட்டும் இந்த செயலைச் செய்யலாம்.", show_alert=True)
        return

    data = call.data or ""
    try:
        if data.startswith("repostagain:"):
            pid = data.split(":", 1)[1]
            rec = PUBLISHED.get(pid)
            if not rec:
                bot.answer_callback_query(call.id, "Published post கிடைக்கவில்லை.", show_alert=True)
                return
            if rec.get("_repost_again_running"):
                bot.answer_callback_query(call.id, "Repost process ஏற்கனவே நடக்கிறது.")
                return
            destinations = copy.deepcopy(rec.get("messages") or [])
            if not destinations and rec.get("channel_id") and rec.get("message_id"):
                destinations = [{"chat_id": rec.get("channel_id"), "message_id": rec.get("message_id")}]
            if not destinations:
                bot.answer_callback_query(call.id, "பழைய channel post details இல்லை.", show_alert=True)
                return
            rec["_repost_again_running"] = True
            save_pending()
            bot.answer_callback_query(call.id, "Old posts delete செய்து மீண்டும் publish செய்கிறேன்…")
            status_lines = ["🔁 <b>REPOST AGAIN</b>", f"🎬 {esc((rec.get('post') or {}).get('title') or 'Post')}", "", "<b>Old post deletion:</b>"]
            delete_failures = []
            for dest in destinations:
                chat_id = dest.get("chat_id")
                channel_name = target_display_name(chat_id)
                failed_here = []
                for field in ("message_id", "sticker_message_id"):
                    mid = dest.get(field)
                    if not mid:
                        continue
                    try:
                        bot.delete_message(chat_id, int(mid))
                    except Exception as exc:
                        msg = str(exc).lower()
                        if ("message to delete not found" not in msg and "message_id_invalid" not in msg
                                and "message not found" not in msg):
                            failed_here.append(str(exc))
                if failed_here:
                    delete_failures.append((chat_id, failed_here[-1]))
                    status_lines.append(f"❌ {esc(channel_name)} — Delete failed: {esc(failed_here[-1][:160])}")
                else:
                    status_lines.append(f"✅ {esc(channel_name)} — Old post deleted")
            if delete_failures:
                rec["_repost_again_running"] = False
                rec["repost_again_delete_failures"] = [str(x[0]) for x in delete_failures]
                save_pending()
                status_lines.extend(["", "⛔ <b>புதிய post publish செய்யப்படவில்லை.</b>", "Duplicate post வராமல் நிறுத்தப்பட்டது."])
                bot.send_message(call.message.chat.id, "\n".join(status_lines))
                return
            post = copy.deepcopy(rec.get("post") or {})
            targets = list(dict.fromkeys(rec.get("target_channels") or [x.get("chat_id") for x in destinations if x.get("chat_id")]))
            successes, failures = [], []
            status_lines.extend(["", "<b>New publish result:</b>"])
            for target in targets:
                try:
                    sent = publish_to_channel(post, [target], pid=pid)
                    successes.extend(sent or [])
                    status_lines.append(f"✅ {esc(target_display_name(target))} — Success")
                except Exception as exc:
                    failures.append((target, str(exc)))
                    status_lines.append(f"❌ {esc(target_display_name(target))} — {esc(str(exc)[:180])}")
            if successes:
                rec["messages"] = successes
                rec["channel_id"] = successes[0]["chat_id"]
                rec["message_id"] = successes[0]["message_id"]
                rec["target_channels"] = targets
                rec["published_at"] = int(time.time())
                rec["auto_deleted"] = False
                rec["auto_deleted_at"] = None
            else:
                rec["messages"] = []
                rec["channel_id"] = None
                rec["message_id"] = None
                rec["auto_deleted"] = True
            rec["_repost_again_running"] = False
            rec["repost_again_last_failures"] = [{"chat_id": str(t), "error": e[:500]} for t, e in failures]
            save_pending()
            if failures:
                status_lines.extend(["", f"⚠️ Success: {len(successes)} | Failed: {len(failures)}"])
            else:
                status_lines.extend(["", "🎉 <b>Repost completed successfully.</b>"])
            kb = types.InlineKeyboardMarkup()
            if successes:
                kb.add(types.InlineKeyboardButton("🔁 REPOST AGAIN", callback_data=f"repostagain:{pid}"))
            bot.send_message(call.message.chat.id, "\n".join(status_lines), reply_markup=kb if successes else None)
            return

        if data.startswith(("scheduleui:", "schedule_set:", "schedule_autodel:", "schedule_nextday:", "schedule_custom:", "schedule_autodeloff:", "schedule_del:")):
            bot.answer_callback_query(call.id, "பழைய Future Schedule நிறுத்தப்பட்டுள்ளது. Daily 7 PM / 11 PM routine பயன்படுத்தப்படுகிறது.", show_alert=True)
            return

        if data == "dailynoop":
            bot.answer_callback_query(call.id, "இந்த Post-க்கு ஏற்கனவே தேர்வு செய்யப்பட்டுள்ளது.")
            return

        if data.startswith("dailyyes:"):
            _, pid, day = data.split(":", 2)
            rec = PUBLISHED.get(pid)
            if not rec or rec.get("daily_delete_date") != day:
                bot.answer_callback_query(call.id, "இந்த post தேர்வு காலாவதியாகிவிட்டது.", show_alert=True)
                return
            rec["daily_repost_date"] = day
            rec["daily_no_date"] = None
            rec["daily_decision_pending"] = True
            save_pending()
            bot.answer_callback_query(call.id, "YES: 11 PM-க்கு தேர்வு செய்யப்பட்டது")
            try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=daily_decision_keyboard(day))
            except Exception: log.exception("Could not refresh daily YES/NO list")
            return

        if data.startswith("dailyview:"):
            day = data.split(":", 1)[1]
            rows = [(pid, rec) for pid, rec in PUBLISHED.items() if rec.get("daily_delete_date") == day and rec.get("daily_cycle") and rec.get("daily_deleted_channels")]
            lines = [f"👁 <b>OLD POSTS – {esc(day)}</b>"]
            for i, (pid, rec) in enumerate(rows[:60], 1):
                title = (rec.get("post") or {}).get("title") or "Post"
                lines.append(f"{i}. {esc(title)} — {'✅ YES' if rec.get('daily_repost_date') == day else '❌ NO'}")
            bot.answer_callback_query(call.id)
            bot.send_message(call.message.chat.id, "\n".join(lines))
            return

        if data.startswith("dailyrecheck:"):
            day = data.split(":", 1)[1]
            bot.answer_callback_query(call.id, "Old post list refreshed")
            try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=daily_decision_keyboard(day))
            except Exception: log.exception("Could not re-check daily decision list")
            return

        if data.startswith("dailycancel:"):
            day = data.split(":", 1)[1]
            for rec in PUBLISHED.values():
                if rec.get("daily_delete_date") == day:
                    rec["daily_repost_date"] = None
                    rec["daily_no_date"] = day
                    rec["daily_decision_pending"] = False
            save_pending()
            bot.answer_callback_query(call.id, "இந்த பழைய batch cancel செய்யப்பட்டது.", show_alert=True)
            try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=None)
            except Exception: pass
            return

        if data.startswith("dailyconfirmall:"):
            day = data.split(":", 1)[1]
            queued = 0
            for pid, rec in PUBLISHED.items():
                if rec.get("daily_delete_date") == day and rec.get("daily_cycle") and rec.get("daily_deleted_channels") and rec.get("daily_no_date") != day:
                    rec["daily_repost_date"] = day
                    rec["daily_decision_pending"] = False
                    queued += 1
            save_pending()
            bot.answer_callback_query(call.id, f"{queued} posts 11 PM repost queue-ல் சேர்க்கப்பட்டன.", show_alert=True)
            try:
                bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=daily_decision_keyboard(day))
            except Exception:
                log.exception("Could not refresh daily decision list")
            return

        if data.startswith("dailydelete:"):
            _, pid, day = data.split(":", 2)
            rec = PUBLISHED.get(pid)
            if not rec or rec.get("daily_delete_date") != day:
                bot.answer_callback_query(call.id, "இந்த post-க்கான தேர்வு காலாவதியாகிவிட்டது.", show_alert=True)
                return
            rec["daily_repost_date"] = None
            rec["daily_no_date"] = day
            rec["daily_decision_pending"] = False
            save_pending()
            bot.answer_callback_query(call.id, "NO: இந்த Movie இன்று 11 PM-க்கு repost ஆகாது.")
            try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=daily_decision_keyboard(day))
            except Exception: log.exception("Could not refresh daily decision list")
            return

        if data.startswith("postimagecancel:"):
            pid = data.split(":", 1)[1]
            post = PENDING.get(pid)
            state = USER_DRAFT.get(str(call.message.chat.id)) or {}
            if not post or state.get("pid") != pid or state.get("action") != "post_image_upload":
                bot.answer_callback_query(call.id, "இந்த image request ஏற்கெனவே முடிந்துவிட்டது.")
                return
            USER_DRAFT.pop(str(call.message.chat.id), None)
            bot.answer_callback_query(call.id, "Image இல்லாமல் தொடர்கிறது")
            try:
                bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=None)
            except Exception:
                pass
            bot.send_message(call.message.chat.id, "✅ Image இல்லாமல் Post process தொடர்கிறது.")
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith(("thumbregen:", "thumboriginal:", "thumbold:", "thumbnotes:", "thumbapprove:", "thumbcancel:")):
            action, pid = data.split(":", 1)
            post = PENDING.get(pid)
            if not post:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            if action == "thumbnotes":
                USER_DRAFT[str(call.message.chat.id)] = {
                    "waiting": True, "pid": pid, "action": "thumbnail_notes"
                }
                bot.answer_callback_query(call.id)
                current_note = str(post.get("notes", "") or "").strip()
                prompt = "🗒 <b>இந்த Post-க்கான Notes அனுப்புங்கள்</b>\n\nNotes, #FastDownload ⚡-க்கு கீழே சேர்க்கப்படும்."
                if current_note:
                    prompt += "\n\nதற்போதைய Notes:\n" + esc(current_note)
                prompt += "\n\n/cancel - Cancel"
                bot.send_message(call.message.chat.id, prompt, parse_mode="HTML")
                return
            if action == "thumbregen":
                bot.answer_callback_query(call.id, "Regenerating thumbnail...")
                post.pop("premium_thumbnail_file_id", None)
                threading.Thread(target=_thumbnail_worker, args=(call.message.chat.id, pid), daemon=True).start()
                return
            if action == "thumboriginal":
                post["thumbnail_mode"] = "original"
                post.pop("ui_poster_override", None)
                save_pending()
                bot.answer_callback_query(call.id, "Original Poster selected")
                send_preview(call.message.chat.id, pid)
                return
            if action == "thumbold":
                post["thumbnail_mode"] = "legacy"
                post.pop("ui_poster_override", None)
                save_pending()
                bot.answer_callback_query(call.id, "Old Post Design selected")
                send_preview(call.message.chat.id, pid)
                return
            if action == "thumbapprove":
                if not post.get("premium_thumbnail_file_id"):
                    bot.answer_callback_query(call.id, "Thumbnail not ready; regenerate", show_alert=True)
                    return
                post["thumbnail_mode"] = "premium"
                post["ui_poster_override"] = post["premium_thumbnail_file_id"]
                save_pending()
                bot.answer_callback_query(call.id, "Premium Thumbnail approved")
                send_preview(call.message.chat.id, pid)
                bot.send_message(call.message.chat.id, "✅ Thumbnail approve செய்யப்பட்டது. இப்போது பழைய Publish Now / Schedule / Channel Selection process வழியாக தொடரலாம்.")
                return
            if action == "thumbcancel":
                PENDING.pop(pid, None)
                save_pending()
                bot.answer_callback_query(call.id, "Draft cancelled")
                try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=None)
                except Exception: pass
                bot.send_message(call.message.chat.id, "❌ Draft cancelled; Channel-ல் publish செய்யப்படவில்லை.")
                return

        if data.startswith("repostupdated:"):
            pid = data.split(":", 1)[1]
            record = PUBLISHED.get(pid)
            if not record:
                bot.answer_callback_query(call.id, "Published post not found", show_alert=True)
                return

            post = copy.deepcopy(record.get("post") or {})
            # Repost to the same channels that received the existing published post.
            targets = list(dict.fromkeys(record.get("target_channels") or []))
            if not targets:
                seen_targets = set()
                for destination in (record.get("messages") or []):
                    chat_id = destination.get("chat_id")
                    if chat_id and str(chat_id) not in seen_targets:
                        targets.append(chat_id)
                        seen_targets.add(str(chat_id))
            if not targets and record.get("channel_id"):
                targets = [record.get("channel_id")]
            if not targets:
                bot.answer_callback_query(call.id, "Destination channels not found", show_alert=True)
                return

            bot.answer_callback_query(call.id, "Updated post reposting...")
            sent, failures = [], []
            for target in targets:
                try:
                    sent.extend(publish_to_channel(post, [target], pid=pid))
                except Exception as exc:
                    failures.append((target, str(exc)))
                    log.exception("Updated repost failed for %s", target)

            if sent:
                # Keep the newly posted messages active for future edits/deletes.
                history = list(record.get("repost_history") or [])
                history.append({
                    "reposted_at": int(time.time()),
                    "messages": copy.deepcopy(record.get("messages") or [])
                })
                record["repost_history"] = history[-20:]
                record["messages"] = sent
                record["channel_id"] = sent[0]["chat_id"]
                record["message_id"] = sent[0]["message_id"]
                record["target_channels"] = list(dict.fromkeys(
                    list(record.get("target_channels") or []) +
                    [x.get("chat_id") for x in sent if x.get("chat_id") is not None]
                ))
                record["reposted_at"] = int(time.time())
                record["auto_deleted"] = False
                save_pending()

            result = [
                "📢 <b>UPDATED POST REPOST RESULT</b>",
                f"🎬 {esc(post.get('title') or 'Post')}",
                f"✅ Reposted destinations: <b>{len(sent)}</b>",
                f"❌ Failed destinations: <b>{len(failures)}</b>"
            ]
            for target, error in failures:
                result.append(f"\\n🔴 <code>{esc(target)}</code> — {esc(str(error)[:180])}")
            bot.send_message(call.message.chat.id, "\\n".join(result))
            return

        if data == "makebackup":
            bot.answer_callback_query(call.id, "Backup creating")
            send_backup(call.message.chat.id)
            return
        if data == "targetlist":
            bot.answer_callback_query(call.id)
            rows = ["📺 <b>CHANNEL / GROUP MANAGER</b>"]
            for target in TARGETS:
                rows.append(f"\n• {esc(target_display_name(target))} — <code>{esc(target)}</code>")
            rows.append("\n/addtarget ID | /removetarget ID | /targets")
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Admin Panel", callback_data="adminpanel"))
            bot.send_message(call.message.chat.id, "\n".join(rows)[:4000], reply_markup=back_kb)
            return
        if data == "schedulelist":
            bot.answer_callback_query(call.id)
            rows = ["⏰ <b>SCHEDULED POSTS</b>"]
            for pid, post in PENDING.items():
                if post.get("scheduled_at"):
                    when = datetime.fromtimestamp(int(post["scheduled_at"]), IST).strftime("%d-%m-%Y %H:%M")
                    rows.append(f"\n🎬 {esc(post.get('title'))} | {esc(when)} | ID <code>{esc(pid)}</code>")
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Admin Panel", callback_data="adminpanel"))
            bot.send_message(call.message.chat.id, "\n".join(rows)[:4000], reply_markup=back_kb)
            return
        if data == "healthpanel":
            bot.answer_callback_query(call.id)
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Admin Panel", callback_data="adminpanel"))
            bot.send_message(call.message.chat.id, dashboard_text() + "\n\nUse /status for API health details.", reply_markup=back_kb)
            return

        if data.startswith("scheduleui:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            bot.answer_callback_query(call.id)
            kb = types.InlineKeyboardMarkup(row_width=2)
            kb.row(types.InlineKeyboardButton("📅 Set Publish Time", callback_data=f"schedule_set:{pid}"))
            kb.row(types.InlineKeyboardButton("🗑 1 Hour", callback_data=f"schedule_autodel:{pid}:1"),
                   types.InlineKeyboardButton("🗑 6 Hours", callback_data=f"schedule_autodel:{pid}:6"))
            kb.row(types.InlineKeyboardButton("🗑 12 Hours", callback_data=f"schedule_autodel:{pid}:12"),
                   types.InlineKeyboardButton("🗑 24 Hours", callback_data=f"schedule_autodel:{pid}:24"))
            kb.row(types.InlineKeyboardButton("📆 Next Day – Set Time", callback_data=f"schedule_nextday:{pid}"))
            kb.add(types.InlineKeyboardButton("✏️ Custom Date & Time", callback_data=f"schedule_custom:{pid}"))
            kb.add(types.InlineKeyboardButton("🚫 Auto Delete OFF", callback_data=f"schedule_autodeloff:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            current = PENDING[pid]
            mode = current.get("auto_delete_mode")
            delete_label = "OFF"
            if mode == "delay": delete_label = f"After {int(current.get('auto_delete_delay_seconds', 0)//3600)} hour(s)"
            elif mode == "next_day": delete_label = f"Next Day {current.get('auto_delete_clock', '')}"
            elif mode == "custom": delete_label = current.get("auto_delete_custom_datetime", "Custom")
            bot.send_message(
                call.message.chat.id,
                "⏰ <b>Schedule Post</b>\n\n"
                "📅 Set Publish Time – Post publish ஆகும் நேரம்.\n"
                "🗑 Auto Delete – Publish ஆன பிறகு தேர்வு செய்த நேரத்தில் Post delete ஆகும்.\n\n"
                f"🗑 Current Auto Delete: <b>{esc(delete_label)}</b>\n"
                "Next Day தேர்வு செய்தால் அடுத்த நாள் நீங்கள் அமைக்கும் AM/PM நேரத்தில் delete ஆகும்.\n"
                "நேரங்கள் அனைத்தும் IST.",
                reply_markup=kb
            )
            return

        if data.startswith("schedule_autodel:"):
            _, pid, hours = data.split(":", 2)
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            if not PENDING[pid].get("scheduled_at"):
                bot.answer_callback_query(call.id, "முதலில் Set Publish Time அமைக்கவும்", show_alert=True); return
            hours = int(hours)
            PENDING[pid]["auto_delete_mode"] = "delay"
            PENDING[pid]["auto_delete_delay_seconds"] = hours * 3600
            for key in ("auto_delete_at", "auto_delete_clock", "auto_delete_custom_datetime"):
                PENDING[pid].pop(key, None)
            save_pending()
            bot.answer_callback_query(call.id, f"Publish ஆன {hours} மணி நேரத்தில் Delete")
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Schedule", callback_data=f"scheduleui:{pid}"))
            bot.send_message(call.message.chat.id, f"✅ Auto Delete set: Publish ஆன {hours} மணி நேரத்தில் Post delete ஆகும்.", reply_markup=back_kb)
            return

        if data.startswith("schedule_nextday:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            if not PENDING[pid].get("scheduled_at"):
                bot.answer_callback_query(call.id, "முதலில் Set Publish Time அமைக்கவும்", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "schedule_delete_nextday_time"}
            bot.answer_callback_query(call.id)
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Schedule", callback_data=f"scheduleui:{pid}"))
            bot.send_message(call.message.chat.id,
                "📆 <b>Next Day Auto Delete</b>\n"
                "அடுத்த நாள் எந்த நேரத்தில் Post delete ஆக வேண்டும்?\n"
                "AM/PM நேரம் மட்டும் அனுப்புங்கள்.\nஉதா: <code>06:00 PM</code>\n/cancel - Cancel", reply_markup=back_kb)
            return

        if data.startswith("schedule_custom:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            if not PENDING[pid].get("scheduled_at"):
                bot.answer_callback_query(call.id, "முதலில் Set Publish Time அமைக்கவும்", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "schedule_delete_custom"}
            bot.answer_callback_query(call.id)
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Schedule", callback_data=f"scheduleui:{pid}"))
            bot.send_message(call.message.chat.id,
                "✏️ <b>Custom Auto Delete</b>\nதேதி + நேரத்தை AM/PM format-ல் அனுப்புங்கள்.\n"
                "Format: <code>YYYY-MM-DD 11:00 PM</code>\n/cancel - Cancel", reply_markup=back_kb)
            return

        if data.startswith("schedule_autodeloff:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            for key in ("auto_delete_mode", "auto_delete_delay_seconds", "auto_delete_clock", "auto_delete_custom_datetime", "auto_delete_at"):
                PENDING[pid].pop(key, None)
            save_pending()
            bot.answer_callback_query(call.id, "Auto Delete OFF")
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Schedule", callback_data=f"scheduleui:{pid}"))
            bot.send_message(call.message.chat.id, "🚫 Auto Delete OFF செய்யப்பட்டது.", reply_markup=back_kb)
            return

        if data.startswith("schedule_set:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "schedule_time"}
            bot.answer_callback_query(call.id)
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Schedule", callback_data=f"scheduleui:{pid}"))
            bot.send_message(
                call.message.chat.id,
                "⏰ <b>Set Schedule Time</b>\n"
                "தேதி + நேரத்தை AM/PM format-ல் அனுப்புங்கள் (India time).\n"
                "Format: <code>YYYY-MM-DD 11:00 AM</code>\n"
                "உதா: <code>2026-12-12 08:30 PM</code>\n"
                "/cancel - Cancel", reply_markup=back_kb
            )
            return

        if data.startswith("schedule_del:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Pending post not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "schedule_delete_time"}
            bot.answer_callback_query(call.id)
            back_kb = types.InlineKeyboardMarkup()
            back_kb.add(types.InlineKeyboardButton("⬅️ Back to Schedule", callback_data=f"scheduleui:{pid}"))
            bot.send_message(
                call.message.chat.id,
                "🗑 <b>Set Post Delete Time</b>\n"
                "இந்த Post publish ஆன பிறகு எந்த தேதி + நேரத்தில் delete ஆக வேண்டும் என்பதை அனுப்புங்கள்.\n"
                "Format: <code>YYYY-MM-DD HH:MM</code> (IST, 24-hour)\n"
                "உதா: <code>2026-12-12 23:00</code>\n"
                "Delete time, publish time-க்கு பிறகு இருக்க வேண்டும்.\n"
                "/cancel - Cancel", reply_markup=back_kb
            )
            return

        if data == "adminpanel":
            bot.answer_callback_query(call.id)
            bot.send_message(call.message.chat.id, dashboard_text(), reply_markup=admin_panel_keyboard())
            return

        if data.startswith("deadcheck:"):
            pid = data.split(":", 1)[1]
            post = PENDING.get(pid) or PUBLISHED.get(pid, {}).get("post")
            if not post:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            bot.answer_callback_query(call.id, "Link check started")
            threading.Thread(target=check_post_links, args=(call.message.chat.id, pid, copy.deepcopy(post)), daemon=True).start()
            return

        # Keep the currently displayed inline message as the draft's UI anchor.
        parts = data.split(":")
        if len(parts) > 1 and parts[1] in PENDING:
            PENDING[parts[1]]["ui_message_id"] = call.message.message_id
            PENDING[parts[1]]["ui_chat_id"] = call.message.chat.id

        if data.startswith("customurlsave:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING or not PENDING[pid].get("is_custom_message_post"):
                bot.answer_callback_query(call.id, "Custom Post not found", show_alert=True)
                return
            current = [dict(x) for x in PENDING[pid].get("links", []) if x.get("custom_url_button") and valid_http_url(x.get("url", ""))]
            if not current:
                bot.answer_callback_query(call.id, "முதலில் குறைந்தது ஒரு URL button சேர்க்கவும்", show_alert=True)
                return
            global_saved = []
            seen = set()
            for i, item in enumerate(current[:48]):
                key = (item.get("label", ""), item.get("url", ""))
                if key in seen:
                    continue
                seen.add(key)
                item["emoji"] = item.get("emoji") or custom_button_emoji(i)
                item["custom_url_button"] = True
                global_saved.append(item)
            SAVED_CUSTOM_BUTTONS[:] = global_saved
            save_config()
            bot.answer_callback_query(call.id, "✅ Buttons saved for future /post", show_alert=True)
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith("customsavedmanage:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING or not PENDING[pid].get("is_custom_message_post"):
                bot.answer_callback_query(call.id, "Custom Post not found", show_alert=True); return
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     f"📚 <b>Saved URL Buttons</b>\nTotal: {len(SAVED_CUSTOM_BUTTONS)}\n\nஇவை அடுத்தடுத்த /post-களிலும் தானாக சேர்க்கப்படும். தேவையில்லாததை Delete செய்யலாம்.",
                     saved_custom_buttons_keyboard(pid), has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("customsavededit:"):
            _, pid, idx = data.split(":", 2)
            idx = int(idx)
            if not (0 <= idx < len(SAVED_CUSTOM_BUTTONS)):
                bot.answer_callback_query(call.id, "Saved Button not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": f"custom_saved_edit:{idx}"}
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("⬅️ Back to Saved Buttons", callback_data=f"customsavedmanage:{pid}"))
            item = SAVED_CUSTOM_BUTTONS[idx]
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "✏️ <b>Edit Saved URL Button</b>\nபுதிய Button Name + URL அனுப்புங்கள்:\n"
                     f"Current: <code>{esc(item.get('label', ''))}</code>\n"
                     "<code>Button Name</code>\n<code>https://example.com</code>\n/cancel - Cancel",
                     kb, has_photo=bool(PENDING.get(pid, {}).get("ui_has_photo")))
            return

        if data.startswith("customsaveddel:"):
            _, pid, idx = data.split(":", 2)
            idx = int(idx)
            if 0 <= idx < len(SAVED_CUSTOM_BUTTONS):
                SAVED_CUSTOM_BUTTONS.pop(idx)
                save_config()
            bot.answer_callback_query(call.id, "Saved Button deleted")
            if pid in PENDING:
                _edit_ui(call.message.chat.id, call.message.message_id,
                         f"📚 <b>Saved URL Buttons</b>\nTotal: {len(SAVED_CUSTOM_BUTTONS)}",
                         saved_custom_buttons_keyboard(pid), has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("customurladd:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING or not PENDING[pid].get("is_custom_message_post"):
                bot.answer_callback_query(call.id, "Custom Post not found", show_alert=True)
                return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "custom_url_add"}
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "🔗 <b>Add URL Button</b>\n\nButton Name + URL இந்த format-ல் அனுப்புங்கள்:\n"
                     "<code>Download Tamil</code>\n<code>https://example.com/file</code>\n\n"
                     "Button label-ல் ❤️ + தனி Emoji + பெயர் + அதே Emoji + ❤️ வரும்.\n"
                     "Telegram URL button-க்கு custom background colour கிடையாது.\n/cancel - Cancel", kb,
                     has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("customurlmanage:"):
            pid = data.split(":", 1)[1]
            state = USER_DRAFT.get(str(call.message.chat.id))
            if state and state.get("pid") == pid:
                USER_DRAFT.pop(str(call.message.chat.id), None)
            if pid not in PENDING or not PENDING[pid].get("is_custom_message_post"):
                bot.answer_callback_query(call.id, "Custom Post not found", show_alert=True)
                return
            kb = types.InlineKeyboardMarkup(row_width=1)
            for i, item in enumerate(PENDING[pid].get("links", [])):
                label = (item.get("label") or f"Button {i+1}")[:35]
                emoji = item.get("emoji") or "🔗"
                kb.add(types.InlineKeyboardButton(f"✏️ {emoji} {label}", callback_data=f"customurledit:{pid}:{i}"))
                kb.add(types.InlineKeyboardButton(f"🗑 Delete Button {i+1}", callback_data=f"customurldel:{pid}:{i}"))
            kb.add(types.InlineKeyboardButton("➕ Add URL Button", callback_data=f"customurladd:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     f"🧩 <b>Manage URL Buttons</b>\nTotal: {len(PENDING[pid].get('links', []))}", kb,
                     has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("customurledit:"):
            _, pid, idx = data.split(":", 2)
            if pid not in PENDING or not (0 <= int(idx) < len(PENDING[pid].get("links", []))):
                bot.answer_callback_query(call.id, "Button not found", show_alert=True)
                return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": f"custom_url_edit:{int(idx)}"}
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("⬅️ Back to Buttons", callback_data=f"customurlmanage:{pid}"))
            item = PENDING[pid]["links"][int(idx)]
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "✏️ <b>Edit URL Button</b>\nபுதிய Button Name + URL அனுப்புங்கள்:\n"
                     f"Current: <code>{esc(item.get('label', ''))}</code>\n"
                     "<code>Button Name</code>\n<code>https://example.com</code>\n/cancel - Cancel", kb,
                     has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("customurldel:"):
            _, pid, idx = data.split(":", 2)
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Custom Post not found", show_alert=True)
                return
            idx = int(idx)
            links = PENDING[pid].get("links", [])
            if 0 <= idx < len(links):
                links.pop(idx)
                save_pending()
            bot.answer_callback_query(call.id, "URL Button deleted")
            kb = types.InlineKeyboardMarkup(row_width=1)
            for i, item in enumerate(PENDING[pid].get("links", [])):
                label = (item.get("label") or f"Button {i+1}")[:35]
                emoji = item.get("emoji") or "🔗"
                kb.add(types.InlineKeyboardButton(f"✏️ {emoji} {label}", callback_data=f"customurledit:{pid}:{i}"))
                kb.add(types.InlineKeyboardButton(f"🗑 Delete Button {i+1}", callback_data=f"customurldel:{pid}:{i}"))
            kb.add(types.InlineKeyboardButton("➕ Add URL Button", callback_data=f"customurladd:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            _edit_ui(call.message.chat.id, call.message.message_id,
                     f"🧩 <b>Manage URL Buttons</b>\nTotal: {len(links)}", kb,
                     has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("features:") or data.startswith("pubfeatures:"):
            is_pub = data.startswith("pubfeatures:")
            pid = data.split(":", 1)[1]
            exists = pid in PUBLISHED if is_pub else pid in PENDING
            if not exists:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            bot.answer_callback_query(call.id)
            if is_pub:
                _edit_ui(call.message.chat.id, call.message.message_id,
                         "🎨 <b>Complete Post Editor</b>\nCaption, metadata, links, quality and extra options:",
                         feature_keyboard(pid, "published"))
            else:
                render_screen(call.message.chat.id, pid,
                              "🎨 <b>Complete Post Editor</b>\nCaption, metadata, links, quality and extra options:",
                              feature_keyboard(pid, "pending"))
            return

        if data.startswith("fedit:"):
            _, target, pid, field = data.split(":", 3)
            if field not in EDIT_FIELDS or (pid not in PUBLISHED if target == "published" else pid not in PENDING):
                bot.answer_callback_query(call.id, "Post / field not found", show_alert=True); return
            prompts = {
                "footer_text":"புதிய Footer Text அனுப்புங்கள்:", "uploaded_by":"Uploaded By text / username அனுப்புங்கள்:",
                "hashtags":"Hashtags அனுப்புங்கள் (உதா: #Tamil #Movie):", "custom_caption":"முழு Caption-ஐ plain text ஆக அனுப்புங்கள்:",
                "season":"Season விவரம் அனுப்புங்கள்:", "episode":"Episode விவரம் அனுப்புங்கள்:",
                "file_size":"File Size அனுப்புங்கள் (உதா: 1.2GB):", "duration":"Duration அனுப்புங்கள் (உதா: 45 min):",
                "subtitles":"Subtitle விவரம் அனுப்புங்கள்:", "title":"புதிய Title அனுப்புங்கள்:", "year":"புதிய Year அனுப்புங்கள்:",
                "audio":"Audio விவரம் அனுப்புங்கள்:", "quality":"Quality விவரம் அனுப்புங்கள்:",
            }
            state = {"waiting": True, "pid": pid, "action": field, "target": target}
            if target == "published": state["working_post"] = copy.deepcopy(PUBLISHED[pid].get("post", {}))
            USER_DRAFT[str(call.message.chat.id)] = state
            kb = types.InlineKeyboardMarkup(); kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=(f"pubfeatures:{pid}" if target == "published" else f"features:{pid}")))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "✏️ <b>புதிய தகவலை அனுப்புங்கள்</b>\n" + esc(prompts[field]) + "\n\n/cancel - Cancel", kb,
                     has_photo=(bool(PENDING.get(pid, {}).get("ui_has_photo")) if target == "pending" else False))
            return

        if data.startswith("ftoggle:"):
            _, target, pid, field = data.split(":", 3)
            post = PENDING.get(pid) if target == "pending" else PUBLISHED.get(pid, {}).get("post")
            if post is None:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            working = copy.deepcopy(post); working[field] = not bool(working.get(field, False))
            if target == "pending":
                PENDING[pid] = working; save_pending()
                bot.answer_callback_query(call.id, "Updated")
                send_preview(call.message.chat.id, pid)
            else:
                published_edit_preview(call.message.chat.id, pid, working)
                bot.answer_callback_query(call.id, "Preview ready")
            return

        if data.startswith("faction:"):
            _, target, pid, action = data.split(":", 3)
            post = PENDING.get(pid) if target == "pending" else PUBLISHED.get(pid, {}).get("post")
            if post is None:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            working = copy.deepcopy(post)
            if action == "sort": sort_post_qualities(working)
            elif action == "dedup": normalize_links(working)
            elif action == "fixcaption":
                fix_duplicate_caption(working)
                normalize_links(working)
            elif action == "resetcaption":
                for key in ("footer_text", "uploaded_by", "hashtags", "custom_caption"):
                    working.pop(key, None)
            if target == "pending":
                PENDING[pid] = working; save_pending()
                bot.answer_callback_query(call.id, "Updated")
                send_preview(call.message.chat.id, pid)
            else:
                published_edit_preview(call.message.chat.id, pid, working)
                bot.answer_callback_query(call.id, "Preview ready")
            return

        if data.startswith("postschedule:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            txt, kb = post_schedule_keyboard(pid)
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id, txt, kb)
            return

        if data.startswith("autodel:"):
            _, pid, hours = data.split(":", 2)
            if pid not in PUBLISHED: bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            hours = float(hours)
            rec = PUBLISHED[pid]
            rec["auto_delete_hours"] = hours
            rec["auto_delete_at"] = int(time.time() + hours * 3600)
            rec["auto_deleted"] = False
            save_pending()
            txt, kb = post_schedule_keyboard(pid)
            bot.answer_callback_query(call.id, f"{hours:g} மணி நேரத்தில் Delete")
            _edit_ui(call.message.chat.id, call.message.message_id, txt, kb)
            return

        if data.startswith("autodelcustom:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED: bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "delete_hours", "target": "post_settings"}
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id, "✏️ எத்தனை மணி நேரம் கழித்து Delete செய்ய வேண்டும்?\nஉதா: <b>36</b>\n/cancel - Cancel")
            return

        if data.startswith("autodeloff:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED: bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            PUBLISHED[pid]["auto_delete_at"] = None
            PUBLISHED[pid].pop("auto_delete_hours", None)
            save_pending()
            txt, kb = post_schedule_keyboard(pid)
            bot.answer_callback_query(call.id, "Auto Delete OFF")
            _edit_ui(call.message.chat.id, call.message.message_id, txt, kb)
            return

        if data.startswith("remindtoggle:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED: bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            rec = PUBLISHED[pid]
            if rec.get("repost_reminder_at"):
                rec["repost_reminder_at"] = None
                rec["repost_reminder_sent"] = False
                msg = "Reminder OFF"
            else:
                due = ist_now() + timedelta(hours=1)
                rec["repost_reminder_at"] = int(due.timestamp())
                rec["repost_reminder_sent"] = False
                msg = "1 மணி நேரத்தில் Reminder"
            save_pending()
            txt, kb = post_schedule_keyboard(pid)
            bot.answer_callback_query(call.id, msg)
            _edit_ui(call.message.chat.id, call.message.message_id, txt, kb)
            return

        if data.startswith("remindtime:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED: bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "reminder_time", "target": "post_settings"}
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id, "⏰ Repost Reminder நேரத்தை அனுப்புங்கள் (24-hour format).\nஉதா: <b>23:00</b> (11 PM)\nநேரம் கடந்திருந்தால் நாளைக்கு அமைக்கப்படும்.\n/cancel - Cancel")
            return

        if data.startswith("pubeditconfirm:"):
            pid = data.split(":", 1)[1]
            try:
                updated = commit_published_edit(pid)
                bot.answer_callback_query(call.id, "Channel updated")
                bot.send_message(call.message.chat.id, f"✅ <b>Published Post Updated</b>\nUpdated messages: {updated}")
            except Exception:
                log.exception("Confirmed published edit failed")
                bot.answer_callback_query(call.id, "Update failed. Old post kept where possible; check channel edit permission.", show_alert=True)
            return

        if data.startswith("pubeditdiscard:"):
            pid = data.split(":", 1)[1]
            if pid in PUBLISHED:
                PUBLISHED[pid].pop("edit_draft", None); save_pending()
            bot.answer_callback_query(call.id, "Edit discarded")
            bot.send_message(call.message.chat.id, "↩️ மாற்றங்கள் நிராகரிக்கப்பட்டன. பழைய Channel Post மாறவில்லை.")
            return

        if data.startswith("pubdeleteask:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            kb = types.InlineKeyboardMarkup(row_width=2)
            kb.row(types.InlineKeyboardButton("🗑 Yes, Delete", callback_data=f"pubdelete:{pid}"), types.InlineKeyboardButton("Cancel", callback_data=f"pubopen:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id, "⚠️ <b>இந்த Post-ஐ எல்லா tracked target channels-லிருந்தும் Delete செய்யவா?</b>", kb)
            return

        if data.startswith("pubdelete:"):
            pid = data.split(":", 1)[1]; rec = PUBLISHED.get(pid)
            if not rec:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            destinations = rec.get("messages") or [{"chat_id": rec.get("channel_id"), "message_id": rec.get("message_id")}]
            failures = []
            for dest in destinations:
                try:
                    if dest.get("message_id"): bot.delete_message(dest.get("chat_id"), int(dest["message_id"]))
                    if dest.get("sticker_message_id"): bot.delete_message(dest.get("chat_id"), int(dest["sticker_message_id"]))
                except Exception as exc: failures.append(str(exc))
            if failures:
                bot.answer_callback_query(call.id, "சில Channel-களில் delete ஆகவில்லை; permissions பார்க்கவும்.", show_alert=True)
                return
            PUBLISHED.pop(pid, None); save_pending()
            bot.answer_callback_query(call.id, "Deleted")
            bot.send_message(call.message.chat.id, "🗑 Published Post deleted from tracked channels.")
            return

        if data.startswith("preview:"):
            pid = data.split(":")[1]
            state = USER_DRAFT.get(str(call.message.chat.id))
            if state and state.get("pid") == pid:
                USER_DRAFT.pop(str(call.message.chat.id), None)
            bot.answer_callback_query(call.id)
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith("nav:"):
            _, current_pid, direction = data.split(":")
            ordered = sorted(PENDING.items(), key=lambda item: item[1].get("created", 0))
            ids = [item[0] for item in ordered]
            if current_pid not in ids or len(ids) < 2:
                bot.answer_callback_query(call.id, "வேறு Pending Post இல்லை.")
                return
            index = ids.index(current_pid)
            next_index = (index - 1) % len(ids) if direction == "prev" else (index + 1) % len(ids)
            next_pid = ids[next_index]
            # Carry the same Telegram message UI to the selected draft.
            PENDING[next_pid]["ui_message_id"] = call.message.message_id
            PENDING[next_pid]["ui_chat_id"] = call.message.chat.id
            bot.answer_callback_query(call.id)
            send_preview(call.message.chat.id, next_pid)
            return

        if data.startswith("edit:"):
            _, pid, _ = data.split(":")
            bot.answer_callback_query(call.id)
            edit_menu(pid, call.message.chat.id)
            return

        if data.startswith("set:"):
            _, pid, field = data.split(":")
            prompts = {
                "title": "புதிய Movie / Series Title அனுப்புங்கள்:",
                "year": "புதிய Year அனுப்புங்கள்:",
                "audio": "புதிய Audio விவரம் அனுப்புங்கள்:",
                "quality": "புதிய Quality விவரம் அனுப்புங்கள்:"
            }
            bot.answer_callback_query(call.id)
            prompt_in_screen(call, pid, prompts[field], field)
            return

        if data.startswith("links:"):
            pid = data.split(":")[1]
            bot.answer_callback_query(call.id)
            links_menu(pid, call.message.chat.id)
            return

        if data.startswith("linkadd:"):
            pid = data.split(":")[1]
            bot.answer_callback_query(call.id)
            prompt_in_screen(call, pid, "Button பெயர் + அடுத்த வரியில் URL அனுப்புங்கள்:\n445MB\nhttps://example.com/file", "addlink")
            return

        if data.startswith("linkedit:"):
            _, pid, idx = data.split(":")
            bot.answer_callback_query(call.id)
            prompt_in_screen(call, pid, "புதிய Button பெயர் + அடுத்த வரியில் URL அனுப்புங்கள்:\n720p\nhttps://example.com/file", f"editlink:{idx}")
            return

        if data.startswith("linkdel:"):
            _, pid, idx = data.split(":")
            idx = int(idx)
            if pid in PENDING and idx < len(PENDING[pid]["links"]):
                PENDING[pid]["links"].pop(idx)
                save_pending()
            bot.answer_callback_query(call.id, "Download button deleted")
            links_menu(pid, call.message.chat.id)
            return

        if data.startswith("ott:"):
            pid = data.split(":", 1)[1]
            p = PENDING.get(pid)
            if not p:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            bot.answer_callback_query(call.id, "Tamil OTT updates தேடுகிறது...")
            results = ott_search(p.get("title", ""))
            kb = types.InlineKeyboardMarkup(row_width=1)
            seen_urls = set()
            for item in results:
                if item["url"] not in seen_urls:
                    seen_urls.add(item["url"])
                    kb.add(types.InlineKeyboardButton("🌐 Open " + item["source"], url=item["url"]))
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            if results:
                lines = ["📡 <b>Tamil OTT Update Search</b>", f"🎬 <b>{esc(p.get('title'))}</b>", ""]
                for item in results[:3]:
                    lines.append(f"<b>{esc(item['source'])}</b>\n{esc(item['text'][:220])}\n")
                lines.append("<i>இவை OTT release தகவல்கள் மட்டுமே; official platform-ல் இறுதி விவரத்தை சரிபார்க்கவும்.</i>")
            else:
                lines = ["📡 <b>Tamil OTT Update Search</b>", f"🎬 <b>{esc(p.get('title'))}</b>", "", "இந்த title-க்கு தற்போது source-களில் match கிடைக்கவில்லை. Site layout / access மாறியிருக்கலாம்."]
                for source, url in OTT_SOURCES:
                    kb.add(types.InlineKeyboardButton("🌐 " + source, url=url))
            render_screen(call.message.chat.id, pid, "\n".join(lines), kb)
            return

        if data.startswith("search:"):
            _, pid, kind, page = data.split(":")
            page = int(page)
            p = PENDING.get(pid)
            if not p:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            query = clean_search_title(p["title"])
            results, total = tmdb_search(query, kind, page)
            if not results:
                bot.answer_callback_query(call.id, "TMDB results கிடைக்கவில்லை. API key சரிபார்க்கவும்.", show_alert=True)
                return
            kb = types.InlineKeyboardMarkup(row_width=1)
            for item in results[:10]:
                label = f"{item['title']} ({item['year'] or 'Year N/A'})"
                kb.add(types.InlineKeyboardButton(label[:60], callback_data=f"choose:{pid}:{kind}:{item['id']}"))
            nav = []
            if page > 1:
                nav.append(types.InlineKeyboardButton("⬅️ Previous", callback_data=f"search:{pid}:{kind}:{page-1}"))
            if page < total:
                nav.append(types.InlineKeyboardButton("Next ➡️", callback_data=f"search:{pid}:{kind}:{page+1}"))
            if nav:
                kb.row(*nav)
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            bot.answer_callback_query(call.id)
            render_screen(call.message.chat.id, pid, f"🔎 <b>{'Movie' if kind == 'movie' else 'Web Series'} Search</b>\nQuery: <b>{esc(query)}</b>\nPage {page}/{max(total,1)}", kb)
            return

        if data.startswith("choose:"):
            _, pid, kind, tmdb_id = data.split(":")
            detail = tmdb_detail(tmdb_id, kind)
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            if detail:
                PENDING[pid]["kind"] = kind
                PENDING[pid]["tmdb_id"] = int(tmdb_id)
                PENDING[pid]["poster"] = detail.get("backdrop") or detail.get("poster", "")
                PENDING[pid]["poster_type"] = "url"
                PENDING[pid].pop("poster_options", None)
                PENDING[pid].pop("poster_index", None)
                PENDING[pid]["tmdb_title"] = detail.get("title", "")
                # Keep user's original title if already supplied; use TMDB year only if blank.
                if not PENDING[pid].get("year"):
                    PENDING[pid]["year"] = detail.get("year", "")
                if kind == "tv":
                    PENDING[pid]["single_file"] = True
                save_pending()
            bot.answer_callback_query(call.id, "Poster selected")
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith("pubposter:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id, "Published record not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "manual_poster", "target": "published"}
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"pubopen:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "📤 <b>Old Post Poster Upload</b>\nஇப்போது புதிய Poster Photo அனுப்புங்கள்.\n/cancel - Cancel", kb)
            return

        if data.startswith("pubtargets:"):
            pid = data.split(":", 1)[1]; rec = PUBLISHED.get(pid)
            if not rec:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            existing = [str(x.get("chat_id")) for x in (rec.get("messages") or [])]
            if not existing and rec.get("channel_id"):
                existing = [str(rec.get("channel_id"))]
            kb = types.InlineKeyboardMarkup(row_width=1)
            for i, target in enumerate(TARGETS):
                mark = "☑️" if target in existing else "⬜"
                kb.add(types.InlineKeyboardButton(f"{mark} {target_display_name(target)}", callback_data=f"pubtargettoggle:{pid}:{i}"))
            kb.add(types.InlineKeyboardButton("💾 Save Target List", callback_data=f"pubtargetssave:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"pubopen:{pid}"))
            rec["target_selection_draft"] = existing
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id, "🎯 <b>Published Post Targets</b>\nExisting posts can be edited in-place. New targets receive a new copy only after you confirm separately.", kb)
            return

        if data.startswith("pubtargettoggle:"):
            _, pid, idx = data.split(":"); idx = int(idx); rec = PUBLISHED.get(pid)
            if not rec or idx < 0 or idx >= len(TARGETS):
                bot.answer_callback_query(call.id, "Target not found", show_alert=True); return
            selected = rec.setdefault("target_selection_draft", [])
            target = TARGETS[idx]
            if target in selected: selected.remove(target)
            else: selected.append(target)
            save_pending(); bot.answer_callback_query(call.id, "Selection changed")
            # Rebuild same menu
            kb = types.InlineKeyboardMarkup(row_width=1)
            for j, item in enumerate(TARGETS):
                mark = "☑️" if item in selected else "⬜"
                kb.add(types.InlineKeyboardButton(f"{mark} {target_display_name(item)}", callback_data=f"pubtargettoggle:{pid}:{j}"))
            kb.add(types.InlineKeyboardButton("💾 Save Target List", callback_data=f"pubtargetssave:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"pubopen:{pid}"))
            _edit_ui(call.message.chat.id, call.message.message_id, "🎯 <b>Published Post Targets</b>", kb)
            return

        if data.startswith("pubtargetssave:"):
            pid = data.split(":", 1)[1]; rec = PUBLISHED.get(pid)
            if not rec:
                bot.answer_callback_query(call.id, "Post not found", show_alert=True); return
            selected = [x for x in TARGETS if x in set(rec.get("target_selection_draft", []))]
            rec["target_selection_pending"] = selected
            save_pending()
            kb = types.InlineKeyboardMarkup(row_width=2)
            kb.row(types.InlineKeyboardButton("✅ Confirm Targets", callback_data=f"pubtargetsconfirm:{pid}"),
                   types.InlineKeyboardButton("❌ Discard", callback_data=f"pubtargetsdiscard:{pid}"))
            old_messages_for_preview = list(rec.get("messages", []))
            if not old_messages_for_preview and rec.get("channel_id"):
                old_messages_for_preview = [{"chat_id": rec.get("channel_id"), "message_id": rec.get("message_id")}]
            old = {str(m.get("chat_id")) for m in old_messages_for_preview}
            added = [x for x in selected if str(x) not in old]
            removed = [x for x in old if x not in set(selected)]
            summary = ("👁️ <b>TARGET CHANGE PREVIEW</b>\n\n"
                       f"Selected: <b>{len(selected)}</b>\n"
                       f"New channel copies to publish: <b>{len(added)}</b>\n"
                       f"Removed from future refresh: <b>{len(removed)}</b>\n\n"
                       "Removed channels-ல் உள்ள பழைய message தானாக Delete ஆகாது.")
            bot.answer_callback_query(call.id, "Preview ready")
            bot.send_message(call.message.chat.id, summary, reply_markup=kb)
            return

        if data.startswith("pubtargetsconfirm:"):
            pid = data.split(":", 1)[1]; rec = PUBLISHED.get(pid)
            if not rec or "target_selection_pending" not in rec:
                bot.answer_callback_query(call.id, "No target preview found", show_alert=True); return
            selected = rec.pop("target_selection_pending")
            old_messages = list(rec.get("messages", []))
            if not old_messages and rec.get("channel_id") and rec.get("message_id"):
                old_messages = [{"chat_id": rec["channel_id"], "message_id": rec["message_id"]}]
            old_ids = {str(m.get("chat_id")) for m in old_messages}
            new_messages = []
            failed_targets = []
            for target in selected:
                if str(target) in old_ids:
                    continue
                try:
                    new_messages.extend(publish_to_channel(rec.get("post", {}), [target], pid=pid))
                except Exception as exc:
                    failed_targets.append(f"{target}: {exc}")
                    log.exception("Adding published target %s failed", target)
            successful_new_ids = {str(m.get("chat_id")) for m in new_messages}
            successful_targets = [x for x in selected if str(x) in old_ids or str(x) in successful_new_ids]
            rec["messages"] = [m for m in old_messages if str(m.get("chat_id")) in successful_targets] + new_messages
            rec["target_channels"] = successful_targets
            rec.pop("target_selection_draft", None)
            if rec["messages"]:
                rec["channel_id"] = rec["messages"][0]["chat_id"]
                rec["message_id"] = rec["messages"][0]["message_id"]
            else:
                rec["channel_id"] = None
                rec["message_id"] = None
            save_pending(); bot.answer_callback_query(call.id, "Targets updated")
            note = "✅ Target list updated. Newly selected channels received a new copy; removed targets are no longer refreshed (their old messages are not deleted)."
            if failed_targets:
                note += "\n\n⚠️ Some targets could not be added; they were not saved: " + esc("; ".join(failed_targets)[:700])
            bot.send_message(call.message.chat.id, note)
            return

        if data.startswith("pubtargetsdiscard:"):
            pid = data.split(":", 1)[1]
            if pid in PUBLISHED:
                PUBLISHED[pid].pop("target_selection_pending", None)
                PUBLISHED[pid].pop("target_selection_draft", None)
                save_pending()
            bot.answer_callback_query(call.id, "Target changes discarded")
            return

        if data.startswith("pubrefresh:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id, "Published record not found", show_alert=True); return
            published_edit_preview(call.message.chat.id, pid, copy.deepcopy(PUBLISHED[pid].get("post", {})))
            bot.answer_callback_query(call.id, "Preview ready; confirm to refresh")
            return

        if data.startswith("pubedit:"):
            pid = data.split(":", 1)[1]
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id, "Published record not found", show_alert=True); return
            kb = types.InlineKeyboardMarkup(row_width=2)
            for key, label in [("title","🎬 Title"),("year","📅 Year"),("audio","🔊 Audio"),("quality","💿 Quality")]:
                kb.add(types.InlineKeyboardButton(label, callback_data=f"pubset:{pid}:{key}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"pubopen:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id, call.message.message_id, "✏️ <b>Published Post Edit</b>\nமாற்ற வேண்டிய விவரத்தை தேர்வு செய்யுங்கள்.", kb)
            return

        if data.startswith("pubset:"):
            _, pid, field = data.split(":")
            prompts = {"title":"புதிய Title அனுப்புங்கள்:","year":"புதிய Year அனுப்புங்கள்:","audio":"புதிய Audio அனுப்புங்கள்:","quality":"புதிய Quality அனுப்புங்கள்:"}
            if pid not in PUBLISHED or field not in prompts:
                bot.answer_callback_query(call.id, "Published record not found", show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting":True,"pid":pid,"action":field,"target":"published","working_post":copy.deepcopy(PUBLISHED[pid].get("post", {}))}
            kb=types.InlineKeyboardMarkup(); kb.add(types.InlineKeyboardButton("⬅️ Back",callback_data=f"pubopen:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id,call.message.message_id,"✏️ <b>புதிய தகவலை அனுப்புங்கள்</b>\n"+esc(prompts[field])+"\n/cancel - Cancel",kb)
            return

        if data.startswith("publinks:"):
            pid=data.split(":",1)[1]
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id,"Published record not found",show_alert=True); return
            kb=types.InlineKeyboardMarkup(row_width=1)
            for i,item in enumerate(PUBLISHED[pid].get("post",{}).get("links",[])):
                kb.add(types.InlineKeyboardButton(f"✏️ {i+1}. {(item.get('label') or 'Download')[:30]}",callback_data=f"publinkedit:{pid}:{i}"))
                kb.add(types.InlineKeyboardButton(f"🗑 Delete {i+1}",callback_data=f"publinkdel:{pid}:{i}"))
            kb.add(types.InlineKeyboardButton("➕ Add Download Button",callback_data=f"publinkadd:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back",callback_data=f"pubopen:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id,call.message.message_id,"🔗 <b>Published Post Links</b>",kb)
            return

        if data.startswith("publinkadd:"):
            pid=data.split(":",1)[1]
            if pid not in PUBLISHED: bot.answer_callback_query(call.id,"Not found",show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)]={"waiting":True,"pid":pid,"action":"addlink","target":"published","working_post":copy.deepcopy(PUBLISHED[pid].get("post", {}))}
            kb=types.InlineKeyboardMarkup(); kb.add(types.InlineKeyboardButton("⬅️ Back",callback_data=f"publinks:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id,call.message.message_id,"Button Name\nhttps://example.com/file\n\n/cancel - Cancel",kb); return

        if data.startswith("publinkedit:"):
            _,pid,idx=data.split(":")
            if pid not in PUBLISHED: bot.answer_callback_query(call.id,"Not found",show_alert=True); return
            USER_DRAFT[str(call.message.chat.id)]={"waiting":True,"pid":pid,"action":f"editlink:{idx}","target":"published","working_post":copy.deepcopy(PUBLISHED[pid].get("post", {}))}
            kb=types.InlineKeyboardMarkup(); kb.add(types.InlineKeyboardButton("⬅️ Back",callback_data=f"publinks:{pid}"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id,call.message.message_id,"புதிய Button Name\nhttps://example.com/file\n\n/cancel - Cancel",kb); return

        if data.startswith("publinkdel:"):
            _, pid, idx = data.split(":"); idx = int(idx)
            if pid not in PUBLISHED:
                bot.answer_callback_query(call.id, "Not found", show_alert=True); return
            working = copy.deepcopy(PUBLISHED[pid].get("post", {}))
            links = working.get("links", [])
            if 0 <= idx < len(links):
                links.pop(idx)
                published_edit_preview(call.message.chat.id, pid, working)
                bot.answer_callback_query(call.id, "Preview ready; confirm to update")
            else:
                bot.answer_callback_query(call.id, "Link not found", show_alert=True)
            return

        if data == "mainmenu":
            kb=types.InlineKeyboardMarkup(row_width=1)
            kb.add(types.InlineKeyboardButton(f"📝 Pending Posts ({len(PENDING)})",callback_data="pendinglist"))
            kb.add(types.InlineKeyboardButton(f"📤 Published Posts ({len(PUBLISHED)})",callback_data="publist"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id,call.message.message_id,"🎬 <b>My Cini Spot Post Manager</b>",kb); return

        if data == "pubsearch":
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "action": "published_search"}
            bot.answer_callback_query(call.id)
            bot.send_message(call.message.chat.id, "🔎 தேட வேண்டிய Movie / Web Series பெயரை அனுப்புங்கள். /cancel - Cancel")
            return

        if data == "publist" or data.startswith("pubpage:"):
            page=int(data.split(":")[1]) if ":" in data else 0
            bot.answer_callback_query(call.id)
            render_published_list(call.message.chat.id,page); return

        if data.startswith("pubdownload:"):
            pid = data.split(":", 1)[1]
            rec = PUBLISHED.get(pid)
            if not rec:
                bot.answer_callback_query(call.id, "Published post not found", show_alert=True)
                return
            bot.answer_callback_query(call.id)
            post = rec.get("post") or {}
            kb = download_keyboard(post)
            kb.add(types.InlineKeyboardButton("⬅️ Back to Published Post", callback_data=f"pubopen:{pid}"))
            bot.send_message(call.message.chat.id,
                f"⬇️ <b>DOWNLOAD LINKS</b>\n🎬 {esc(post.get('title') or 'Post')}\n\nகீழே உள்ள button-களைத் தேர்வு செய்யலாம். Edit செய்ய Published Preview-க்கு திரும்புங்கள்.",
                reply_markup=kb, disable_web_page_preview=True)
            return

        if data.startswith("pubopen:"):
            pid = data.split(":", 1)[1]
            rec = PUBLISHED.get(pid)
            if not rec:
                bot.answer_callback_query(call.id, "Published record not found", show_alert=True)
                return
            post = rec.get("post", {}) or {}
            bot.answer_callback_query(call.id)

            # Show the complete post preview first, just like a pending draft,
            # so the admin can inspect its caption, links and poster before
            # choosing edit / refresh / delete actions.
            preview_text = "📤 <b>PUBLISHED POST PREVIEW</b>\n\n" + caption(post)
            targets_count = len(rec.get("target_channels") or rec.get("messages") or [])
            preview_text += (
                "\n\n━━━━━━━━━━━━━━━━━━━━\n"
                f"📢 Published Destinations: <b>{targets_count}</b>"
            )
            poster = post.get("poster") or ""
            try:
                if poster and len(preview_text) <= 1024:
                    bot.send_photo(
                        call.message.chat.id, poster, caption=preview_text,
                        reply_markup=published_keyboard(pid), parse_mode="HTML"
                    )
                else:
                    bot.send_message(
                        call.message.chat.id, preview_text,
                        reply_markup=published_keyboard(pid), parse_mode="HTML",
                        disable_web_page_preview=True
                    )
            except Exception:
                log.exception("Could not render full published post preview")
                bot.send_message(
                    call.message.chat.id, preview_text,
                    reply_markup=published_keyboard(pid), parse_mode="HTML",
                    disable_web_page_preview=True
                )
            return

        if data == "pendinglist":
            kb=types.InlineKeyboardMarkup(row_width=1)
            for pid,post in sorted(PENDING.items(),key=lambda x:x[1].get("created",0),reverse=True)[:20]:
                kb.add(types.InlineKeyboardButton("📝 "+str(post.get("title","Untitled"))[:55],callback_data=f"preview:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Main Menu",callback_data="mainmenu"))
            bot.answer_callback_query(call.id)
            _edit_ui(call.message.chat.id,call.message.message_id,"📝 <b>Pending Posts</b>\nதேர்வு செய்யுங்கள்:",kb); return

        if data.startswith(("posterprev:", "posternext:", "posterselect:")):
            action, pid = data.split(":", 1)
            post = PENDING.get(pid)
            if not post:
                bot.answer_callback_query(call.id, "Draft கிடைக்கவில்லை.", show_alert=True)
                return
            options = post.get("poster_options") or []
            if not options:
                bot.answer_callback_query(call.id, "வேறு Poster images கிடைக்கவில்லை.", show_alert=True)
                return
            index = int(post.get("poster_index", 0)) % len(options)
            if action == "posterprev":
                index = (index - 1) % len(options)
            elif action == "posternext":
                index = (index + 1) % len(options)
            selected = options[index]
            if isinstance(selected, str):
                selected = {"media": selected, "source": "Poster search"}
            if action == "posterselect":
                post["poster_selected"] = True
                save_pending()
                bot.answer_callback_query(call.id, f"Poster {index + 1}/{len(options)} தேர்வு செய்யப்பட்டது ✅")
                send_preview(call.message.chat.id, pid)
                return
            media = str(selected.get("media") or "").strip()
            if not media:
                bot.answer_callback_query(call.id, "இந்த Poster கிடைக்கவில்லை. வேறு படத்தை முயற்சிக்கவும்.", show_alert=True)
                return
            post["poster_index"] = index
            post["poster"] = media
            post["poster_type"] = "telegram" if not media.startswith(("http://", "https://")) else "url"
            post["poster_source"] = selected.get("source", "Poster search")
            post["poster_selected"] = False
            save_pending()
            bot.answer_callback_query(call.id, f"Poster {index + 1}/{len(options)}")
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith("poster:"):
            pid = data.split(":")[1]
            p = PENDING.get(pid)
            if not p:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            kb = types.InlineKeyboardMarkup(row_width=1)
            kb.add(types.InlineKeyboardButton("📤 Upload My Own Poster", callback_data=f"manualposter:{pid}"))
            kb.add(types.InlineKeyboardButton("🔎 Search TMDB Poster", callback_data=f"tmdbposter:{pid}"))
            kb.add(types.InlineKeyboardButton("🌐 Free Image Search", callback_data=f"freeimage:{pid}"))
            kb.add(types.InlineKeyboardButton("🔍 Manual Poster Search", callback_data=f"manualpostersearch:{pid}"))
            kb.add(types.InlineKeyboardButton("🗑 Remove Poster", callback_data=f"removeposter:{pid}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"preview:{pid}"))
            bot.answer_callback_query(call.id)
            render_screen(call.message.chat.id, pid, "🖼 <b>Poster Options</b>\nPoster எப்படி சேர்க்க வேண்டும்?", kb)
            return

        if data.startswith("manualpostersearch:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            USER_DRAFT[str(call.message.chat.id)] = {
                "waiting": True, "pid": pid, "action": "manual_poster_search"
            }
            bot.answer_callback_query(call.id)
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"poster:{pid}"))
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "🔍 <b>Manual Poster Search</b>\nMovie / Series Title + Year அனுப்புங்கள்.\nஉதா: Movie Name 2026\n/cancel - Cancel", kb,
                     has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("manualposter:"):
            pid = data.split(":")[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            USER_DRAFT[str(call.message.chat.id)] = {
                "waiting": True, "pid": pid, "action": "manual_poster"
            }
            bot.answer_callback_query(call.id)
            USER_DRAFT[str(call.message.chat.id)]["ui_message_id"] = call.message.message_id
            kb = types.InlineKeyboardMarkup()
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"preview:{pid}"))
            _edit_ui(call.message.chat.id, call.message.message_id,
                     "📤 <b>Poster Upload</b>\nஇப்போது Poster image-ஐ Photo-வாக அனுப்புங்கள்.\n/cancel - Cancel", kb,
                     has_photo=bool(PENDING[pid].get("ui_has_photo")))
            return

        if data.startswith("removeposter:"):
            pid = data.split(":")[1]
            if pid in PENDING:
                PENDING[pid]["poster"] = ""
                PENDING[pid]["poster_type"] = ""
                PENDING[pid].pop("poster_options", None)
                PENDING[pid].pop("poster_index", None)
                save_pending()
            bot.answer_callback_query(call.id, "Poster removed")
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith("tmdbposter:"):
            pid = data.split(":")[1]
            p = PENDING.get(pid)
            if not p:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            query = clean_search_title(p["title"])
            results, total = tmdb_search(query, p["kind"], 1)
            if not results:
                bot.answer_callback_query(call.id, "TMDB results கிடைக்கவில்லை. Manual upload பயன்படுத்தலாம்.", show_alert=True)
                return
            kb = types.InlineKeyboardMarkup(row_width=1)
            for item in results[:10]:
                kb.add(types.InlineKeyboardButton(
                    f"{item['title']} ({item['year'] or 'Year N/A'})"[:60],
                    callback_data=f"choose:{pid}:{p['kind']}:{item['id']}"
                ))
            if total > 1:
                kb.add(types.InlineKeyboardButton("Next ➡️", callback_data=f"search:{pid}:{p['kind']}:2"))
            kb.add(types.InlineKeyboardButton("⬅️ Back", callback_data=f"poster:{pid}"))
            bot.answer_callback_query(call.id)
            render_screen(call.message.chat.id, pid, "🖼 <b>TMDB Poster தேர்வு செய்யுங்கள்:</b>", kb)
            return

        if data.startswith("freeimage:"):
            pid = data.split(":", 1)[1]
            p = PENDING.get(pid)
            if not p:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            query = clean_search_title(p.get("title", "")) + " movie poster"
            bot.answer_callback_query(call.id, "Poster தேடுகிறது...")
            results = free_image_search(query, 8)
            if not results:
                bot.send_message(
                    call.message.chat.id,
                    "❌ இலவச Image Search-ல் இப்போது படங்கள் கிடைக்கவில்லை. சிறிது நேரம் கழித்து முயற்சி செய்யுங்கள் அல்லது Manual Upload பயன்படுத்துங்கள்."
                )
                return
            IMAGE_CACHE[pid] = results
            kb = types.InlineKeyboardMarkup(row_width=1)
            for i, item in enumerate(results):
                label = f"🖼 Poster {i+1} - {item['source']}"
                kb.add(types.InlineKeyboardButton(label[:60], callback_data=f"imgchoose:{pid}:{i}"))
            kb.add(types.InlineKeyboardButton("⬅️ Back to Poster Menu", callback_data=f"poster:{pid}"))
            render_screen(
                call.message.chat.id, pid,
                f"🌐 <b>Free Image Search</b>\nSearch: <b>{esc(query)}</b>\nகீழே உள்ள படங்களில் ஒன்றைத் தேர்வு செய்யுங்கள்:",
                kb
            )
            return

        if data.startswith("imgchoose:"):
            _, pid, index = data.split(":")
            index = int(index)
            if pid not in PENDING or pid not in IMAGE_CACHE or index >= len(IMAGE_CACHE[pid]):
                bot.answer_callback_query(call.id, "Search result காலாவதியானது. மீண்டும் தேடுங்கள்.", show_alert=True)
                return
            bot.answer_callback_query(call.id, "Poster download செய்கிறது...")
            try:
                file_id = download_image_as_file_id(IMAGE_CACHE[pid][index]["image"], call.message.chat.id)
                PENDING[pid]["poster"] = file_id
                PENDING[pid]["poster_type"] = "telegram"
                PENDING[pid].pop("poster_options", None)
                PENDING[pid].pop("poster_index", None)
                save_pending()
                IMAGE_CACHE.pop(pid, None)
                bot.send_message(call.message.chat.id, "✅ Free Image Search poster சேர்க்கப்பட்டது.")
                send_preview(call.message.chat.id, pid)
            except Exception:
                log.exception("Could not use selected free image")
                bot.send_message(call.message.chat.id, "❌ இந்தப் படம் download செய்ய முடியவில்லை. வேறு Poster தேர்வு செய்யுங்கள் அல்லது Manual Upload செய்யுங்கள்.")
            return

        if data.startswith("instagramvideo:"):
            pid = data.split(":", 1)[1]
            post = PENDING.get(pid)
            if not post:
                bot.answer_callback_query(call.id, "Draft கிடைக்கவில்லை.", show_alert=True)
                return
            if not post.get("instagram_enabled"):
                bot.answer_callback_query(call.id, "முதலில் Instagram ON செய்யுங்கள்.", show_alert=True)
                return
            USER_DRAFT[str(call.message.chat.id)] = {"waiting": True, "pid": pid, "action": "instagram_video_upload"}
            bot.answer_callback_query(call.id)
            bot.send_message(call.message.chat.id,
                "🎞️ Instagram Reel-க்கு MP4 video-வை இங்கே upload செய்யுங்கள்.\n"
                "அதிகபட்சம் 100 MB. இந்த Post மட்டும் Reel ஆக publish செய்யப்படும்.\n/cancel - Cancel")
            return

        if data.startswith("instagramtoggle:"):
            pid = data.split(":", 1)[1]
            post = PENDING.get(pid)
            if not post:
                bot.answer_callback_query(call.id, "Draft கிடைக்கவில்லை.", show_alert=True)
                return
            post["instagram_enabled"] = not bool(post.get("instagram_enabled", False))
            save_pending()
            bot.answer_callback_query(call.id, "Instagram ON" if post["instagram_enabled"] else "Instagram OFF")
            render_screen(call.message.chat.id, pid, caption(post), preview_keyboard(pid))
            return

        if data.startswith("approve:"):
            pid = data.split(":")[1]
            p = PENDING.get(pid)
            if not p:
                msg = "இந்த Post ஏற்கனவே Publish செய்யப்பட்டுள்ளது." if pid in PUBLISHED else "Draft not found"
                bot.answer_callback_query(call.id, msg, show_alert=True)
                return
            if not p.get("links") and not p.get("is_daily_release_report") and not p.get("is_custom_message_post"):
                bot.answer_callback_query(call.id, "குறைந்தது ஒரு Download Link தேவை.", show_alert=True)
                return
            if not TARGETS:
                bot.answer_callback_query(call.id, "முதலில் /addtarget மூலம் Channel சேர்க்கவும்.", show_alert=True)
                return
            p["selected_targets"] = []
            p["ui_message_id"] = call.message.message_id
            p["ui_chat_id"] = call.message.chat.id
            save_pending()
            bot.answer_callback_query(call.id)
            _refresh_target_selector_message(call, pid)
            return

        if data.startswith("targetall:") or data.startswith("targetclear:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            PENDING[pid]["selected_targets"] = list(TARGETS) if data.startswith("targetall:") else []
            _refresh_target_selector_message(call, pid)
            return

        if data.startswith("targettoggle:"):
            _, pid, index = data.split(":")
            p = PENDING.get(pid)
            index = int(index)
            if not p or index < 0 or index >= len(TARGETS):
                bot.answer_callback_query(call.id, "Draft / Target கிடைக்கவில்லை.", show_alert=True)
                return
            selected = p.setdefault("selected_targets", [])
            target = TARGETS[index]
            if target in selected:
                selected.remove(target)
            else:
                selected.append(target)
            save_pending()
            _refresh_target_selector_message(call, pid)
            return

        if data.startswith("targetback:"):
            pid = data.split(":", 1)[1]
            if pid not in PENDING:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            PENDING[pid].pop("selected_targets", None)
            save_pending()
            bot.answer_callback_query(call.id)
            send_preview(call.message.chat.id, pid)
            return

        if data.startswith("targetpublish:"):
            pid = data.split(":", 1)[1]
            p = PENDING.get(pid)
            if not p:
                bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
                return
            selected = [x for x in p.get("selected_targets", []) if x in TARGETS]
            if not selected:
                bot.answer_callback_query(call.id, "குறைந்தது ஒரு Target Channel தேர்வு செய்யுங்கள்.", show_alert=True)
                return
            if pid in PUBLISH_TASKS:
                bot.answer_callback_query(call.id, "இந்த Post ஏற்கனவே publish ஆகிக்கொண்டிருக்கிறது.", show_alert=True)
                return
            already_done = {str(x) for x in p.get("published_targets", [])}
            todo = [x for x in selected if str(x) not in already_done]
            if not todo:
                bot.answer_callback_query(call.id, "Selected channels already published")
                return
            PUBLISH_TASKS.add(pid)
            p["publish_started_at"] = int(time.time())
            save_pending()
            bot.answer_callback_query(call.id, "ஒரே publish task தொடங்குகிறது...")
            try:
                _edit_ui(
                    call.message.chat.id, call.message.message_id,
                    "⏳ <b>PUBLISHING...</b>\n\n"
                    f"Selected Channels: <b>{len(todo)}</b>\n"
                    "ஒரே task-ல் அனைத்து தேர்ந்தெடுத்த Channel-களுக்கும் அனுப்பப்படுகிறது.\n"
                    "தயவுசெய்து மீண்டும் click செய்ய வேண்டாம்.",
                    None, has_photo=bool(p.get("ui_has_photo"))
                )
            except Exception:
                log.exception("Could not show publish progress screen")
            threading.Thread(
                target=_publish_selected_targets_task,
                args=(pid, list(todo), call.message.chat.id, call.message.message_id),
                daemon=True, name=f"publish-{pid}"
            ).start()
            return

        if data.startswith(("cancel:", "reject:")):
            pid = data.split(":", 1)[1]
            PENDING.pop(pid, None)
            save_pending()
            USER_DRAFT.pop(str(call.message.chat.id), None)
            try:
                bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=None)
            except Exception:
                pass
            bot.answer_callback_query(call.id, "Draft cancelled")
            bot.send_message(call.message.chat.id, "❌ Draft cancelled. Channel-ல் publish செய்யப்படவில்லை.")
            return

        bot.answer_callback_query(call.id)
    except Exception as exc:
        log.exception("Callback failed: %s", data)
        notify_admin_error("Telegram Callback", exc, data.split(":", 1)[0] if data else "Callback")
        try:
            bot.answer_callback_query(call.id, "Error. மீண்டும் முயற்சிக்கவும்.", show_alert=True)
        except Exception:
            pass


@app.route("/")
def health():
    return "My Cini Spot Preview Bot is running", 200


@app.route("/instagram-media/<token>.mp4")
def instagram_video_file(token):
    if not re.fullmatch(r"[A-Za-z0-9]{24,64}", token or ""):
        abort(404)
    path = os.path.join(INSTAGRAM_MEDIA_DIR, token + ".mp4")
    if not os.path.isfile(path):
        abort(404)
    return send_file(path, mimetype="video/mp4", max_age=3600, conditional=True)


@app.route("/instagram-media/<token>.jpg")
def instagram_media_file(token):
    if not re.fullmatch(r"[A-Za-z0-9]{24,64}", token or ""):
        abort(404)
    path = os.path.join(INSTAGRAM_MEDIA_DIR, token + ".jpg")
    if not os.path.isfile(path):
        abort(404)
    return send_file(path, mimetype="image/jpeg", max_age=3600, conditional=True)


@app.route("/health")
def health_check():
    return jsonify({
        "status": "ok",
        "mode": "preview_approval",
        "pending": len(PENDING),
        "published": len(PUBLISHED)
    }), 200


def run_bot():
    try:
        bot.set_my_commands([
            types.BotCommand("start", "Start the bot"),
            types.BotCommand("help", "Help"),
            types.BotCommand("setwelcome", "Set the /start welcome message"),
            types.BotCommand("delwelcome", "Remove the custom welcome message"),
            types.BotCommand("today", "Daily release report"),
            types.BotCommand("posts", "View pending posts"),
            types.BotCommand("stats", "Bot statistics"),
            types.BotCommand("targets", "Configured channels"),
            types.BotCommand("panel", "Admin panel"),
        ])
    except Exception:
        log.exception("Could not register Telegram command menu")
    while True:
        try:
            log.info("Starting Telegram polling...")
            bot.infinity_polling(timeout=30, long_polling_timeout=30, skip_pending=True)
        except Exception as exc:
            error_code = getattr(exc, "error_code", None)
            result_json = getattr(exc, "result_json", None)
            description = str((result_json or {}).get("description", "")) if isinstance(result_json, dict) else str(exc)
            if error_code == 409 or "terminated by other getUpdates request" in description.lower():
                # Do not hammer Telegram with repeated getUpdates while another instance owns polling.
                log.critical(
                    "Telegram polling stopped: HTTP 409 Conflict means another instance is using this BOT_TOKEN. "
                    "Stop the duplicate Render service/deployment, then restart this service."
                )
                return
            log.exception("Telegram polling error")
            time.sleep(5)



# =========================================================
# COMPLETE AUTO-POST GENERATOR EXTENSIONS (backward compatible)
# =========================================================
import hashlib
import socket
from email.utils import parsedate_to_datetime

OMDB_API_KEY = os.getenv("OMDB_API_KEY", "").strip()
CINEMETA_BASE = os.getenv("CINEMETA_BASE", "https://v3-cinemeta.strem.io").rstrip("/")
API_TIMEOUT = (5, 15)
MAX_POSTER_BYTES = 9 * 1024 * 1024
ERROR_STATE = {}
SERVICE_STATE = {
    "telegram": {"status": "checking", "detail": "Not checked"},
    "tmdb": {"status": "checking", "detail": "Not checked"},
    "omdb": {"status": "checking", "detail": "Not checked"},
    "cinemeta": {"status": "checking", "detail": "Not checked"},
    "tvmaze": {"status": "checking", "detail": "Not checked"},
    "poster": {"status": "checking", "detail": "Not checked"},
    "database": {"status": "checking", "detail": "Not checked"},
    "scheduler": {"status": "checking", "detail": "Not checked"},
    "auto_posting": {"status": "checking", "detail": "Not checked"},
    "flask": {"status": "online", "detail": "HTTP server started by main"},
}
POSTER_FILE_CACHE = {}
MONITOR_LOCK = threading.Lock()
MONITOR_STARTED = False


def notify_admin_error(feature, detail, source=""):
    """Deduplicate identical ongoing failures; notify once, then notify recovery."""
    key = f"{feature}:{source}:{hashlib.sha256(str(detail).encode('utf-8')).hexdigest()[:16]}"
    now = int(time.time())
    old = ERROR_STATE.get(key)
    if old and old.get("active"):
        old["last_seen"] = now
        old["count"] = old.get("count", 1) + 1
        return
    ERROR_STATE[key] = {"active": True, "first_seen": now, "last_seen": now, "count": 1}
    try:
        bot.send_message(
            ADMIN_ID,
            "🚨 <b>MY CINI SPOT – BOT ERROR</b>\n\n"
            f"Feature: <b>{esc(feature)}</b>\n"
            f"Source: <b>{esc(source or 'N/A')}</b>\n"
            f"Error: <code>{esc(str(detail)[:900])}</code>\n"
            f"Time: <b>{datetime.now(IST).strftime('%d-%m-%Y %I:%M:%S %p')}</b>\n"
            "Status: <b>Failed</b>"
        )
    except Exception:
        log.exception("Admin error notification failed")


def clear_admin_error(feature, source=""):
    prefix = f"{feature}:{source}:"
    for key, record in list(ERROR_STATE.items()):
        if key.startswith(prefix) and record.get("active"):
            record["active"] = False
            try:
                bot.send_message(
                    ADMIN_ID,
                    "🟢 <b>MY CINI SPOT – SERVICE RECOVERED</b>\n\n"
                    f"Feature: <b>{esc(feature)}</b>\nSource: <b>{esc(source or 'N/A')}</b>\n"
                    f"Time: <b>{datetime.now(IST).strftime('%d-%m-%Y %I:%M:%S %p')}</b>"
                )
            except Exception:
                log.exception("Recovery notification failed")


def set_service(name, status, detail=""):
    SERVICE_STATE[name] = {"status": status, "detail": str(detail)[:350], "checked_at": int(time.time())}


def request_json(url, params=None, headers=None, timeout=API_TIMEOUT):
    last_exc = None
    for attempt in range(3):
        try:
            response = requests.get(url, params=params, headers=headers, timeout=timeout)
            if response.status_code == 429:
                retry = response.headers.get("Retry-After", "")
                try:
                    delay = min(8, max(1, int(retry)))
                except Exception:
                    delay = 2 ** attempt
                time.sleep(delay)
                response.raise_for_status()
            response.raise_for_status()
            return response.json()
        except Exception as exc:
            last_exc = exc
            if attempt < 2:
                time.sleep(0.7 * (2 ** attempt))
    raise last_exc


def _poster_record(title, year, poster, source, extra=None):
    rec = {"title": str(title or "").strip(), "year": str(year or "").strip(),
           "poster": str(poster or "").strip(), "source": source}
    if extra:
        rec.update(extra)
    return rec


def _exact_match(record, wanted_title, wanted_year):
    if normalized_title(record.get("title", "")) != normalized_title(wanted_title):
        return False
    if wanted_year and str(record.get("year", "")) != str(wanted_year):
        return False
    return bool(record.get("poster"))


def _search_cinemeta(title, year, kind):
    media = "series" if kind == "tv" else "movie"
    url = f"{CINEMETA_BASE}/catalog/{media}/top/search={quote(title)}.json"
    data = request_json(url, headers={"User-Agent": "MyCiniSpot/2.0"})
    found = []
    for item in (data.get("metas") or [])[:30]:
        release = str(item.get("releaseInfo") or "")
        m = re.search(r"(?:19|20)\d{2}", release)
        item_year = m.group(0) if m else ""
        poster = item.get("poster") or ""
        rec = _poster_record(item.get("name"), item_year, poster, "Cinemeta",
                             {"imdb_id": item.get("imdb_id") or item.get("id")})
        if _exact_match(rec, title, year):
            found.append(rec)
    return found


def _search_omdb(title, year):
    if not OMDB_API_KEY:
        return []
    params = {"apikey": OMDB_API_KEY, "t": title, "type": "movie"}
    if year:
        params["y"] = year
    data = request_json("https://www.omdbapi.com/", params=params)
    if data.get("Response") != "True":
        return []
    rec = _poster_record(data.get("Title"), data.get("Year", "")[:4], data.get("Poster"),
                         "OMDb", {"imdb_id": data.get("imdbID")})
    return [rec] if _exact_match(rec, title, year) and rec["poster"] != "N/A" else []


def _search_tvmaze(title, year):
    data = request_json("https://api.tvmaze.com/search/shows",
                        params={"q": title}, headers={"User-Agent": "MyCiniSpot/2.0"})
    found = []
    for row in (data or [])[:30]:
        show = row.get("show") or {}
        premiered = str(show.get("premiered") or "")[:4]
        image = show.get("image") or {}
        poster = image.get("original") or image.get("medium") or ""
        rec = _poster_record(show.get("name"), premiered, poster, "TVmaze",
                             {"tvmaze_id": show.get("id")})
        if _exact_match(rec, title, year):
            found.append(rec)
    return found


def _search_ddg_strict(title, year, kind):
    suffix = "web series poster" if kind == "tv" else "movie poster"
    results = free_image_search(f'"{title}" {year} {suffix}'.strip(), 12)
    found = []
    title_key = normalized_title(title)
    for item in results:
        candidate_text = normalized_title(item.get("title", ""))
        # DDG has no dependable structured release-year metadata. Require the exact
        # title and year in its result text; otherwise never auto-attach it.
        year_ok = not year or re.search(rf"(?<!\d){re.escape(year)}(?!\d)", item.get("title", ""))
        title_ok = title_key and (title_key in candidate_text or candidate_text in title_key)
        if title_ok and year_ok:
            found.append(_poster_record(title, year, item.get("image"), "DuckDuckGo"))
    return found


def attach_imdb_rating(post):
    """Fetch the IMDb rating from OMDb when its API key is configured."""
    if not OMDB_API_KEY or post.get("imdb_rating"):
        return
    title = clean_search_title(post.get("title", "")).strip()
    if not title or title == "Untitled":
        return
    params = {"apikey": OMDB_API_KEY, "t": title, "type": "series" if post.get("kind") == "tv" else "movie"}
    year = str(post.get("year", "")).strip()
    if year: params["y"] = year
    try:
        data = request_json("https://www.omdbapi.com/", params=params)
        if data.get("Response") == "True" and data.get("imdbRating") not in (None, "N/A", ""):
            post["imdb_rating"] = str(data["imdbRating"])
            post["imdb_id"] = str(data.get("imdbID") or "")
    except Exception as exc:
        log.warning("IMDb rating lookup failed for %s: %s", title, exc)


def smart_auto_find_poster(post, chat_id):
    """Strict source order: TMDB -> Cinemeta -> OMDb -> TVmaze (TV only) -> DDG."""
    attach_imdb_rating(post)
    if post.get("poster"):
        return True
    title = clean_search_title(post.get("title", "")).strip()
    year = str(post.get("year", "")).strip()
    kind = post.get("kind", "movie")
    if not title or title == "Untitled":
        post["poster_error"] = "Movie / Series title is empty"
        notify_admin_error("Poster Search", post["poster_error"], "Input")
        return False
    cache_key = f"{normalized_title(title)}:{year}:{kind}"
    cached_file_id = POSTER_FILE_CACHE.get(cache_key)
    if cached_file_id:
        post["poster"] = cached_file_id
        post["poster_type"] = "telegram"
        post["poster_source"] = "Cached Telegram file_id"
        return True

    sources = [("TMDB", lambda: [
        _poster_record(x.get("title"), x.get("year"), x.get("poster"), "TMDB", {"id": x.get("id")})
        for x in tmdb_search(f"{title} {year}".strip(), kind, 1)[0]
        if _exact_match(x, title, year)
    ])]
    sources.append(("Cinemeta", lambda: _search_cinemeta(title, year, kind)))
    sources.append(("OMDb", lambda: _search_omdb(title, year)))
    if kind == "tv":
        sources.append(("TVmaze", lambda: _search_tvmaze(title, year)))
    sources.append(("DuckDuckGo", lambda: _search_ddg_strict(title, year, kind)))

    failures = []
    for source, search_fn in sources:
        try:
            records = search_fn()
            for record in records:
                if not record.get("poster") or record.get("poster") == "N/A":
                    continue
                try:
                    file_id = download_image_as_file_id(record["poster"], chat_id)
                    post["poster"] = file_id
                    post["poster_type"] = "telegram"
                    post["poster_source"] = source
                    post["poster_title"] = record.get("title", "")
                    post["poster_year"] = record.get("year", "")
                    if source == "TMDB":
                        post["tmdb_id"] = record.get("id")
                        post["tmdb_title"] = record.get("title", "")
                    post.pop("poster_error", None)
                    POSTER_FILE_CACHE[f"{normalized_title(title)}:{year}:{kind}"] = file_id
                    clear_admin_error("Poster Search", source)
                    set_service("poster", "online", f"Last successful poster source: {source}")
                    return True
                except Exception as exc:
                    failures.append(f"{source} image: {exc}")
                    notify_admin_error("Poster Download", exc, source)
        except Exception as exc:
            failures.append(f"{source}: {exc}")
            notify_admin_error("Poster Search", exc, source)
        else:
            clear_admin_error("Poster Search", source)

    reason = "; ".join(failures[-5:]) or "No exact title/year poster match found in configured sources"
    post["poster_error"] = reason[:1200]
    set_service("poster", "offline", reason[:300])
    notify_admin_error("Poster Search", reason, "All sources exhausted")
    return False


def prepare_poster_carousel(post, chat_id):
    """Prepare a small set of title/year-aware poster choices for preview navigation."""
    title = clean_search_title(post.get("title", "")).strip()
    year = str(post.get("year", "")).strip()
    kind = post.get("kind", "movie")
    if not title:
        return
    options = []
    current = str(post.get("poster", "") or "").strip()
    if current:
        options.append({"media": current, "source": post.get("poster_source", "Auto poster")})

    def add_option(media, source):
        media = str(media or "").strip()
        if not media:
            return
        if not media.startswith(("http://", "https://")) and not re.fullmatch(r"[A-Za-z0-9_-]{20,}", media):
            return
        if any(x.get("media") == media for x in options):
            return
        options.append({"media": media, "source": source})

    # TMDB alternatives first. Keep strict title/year matching to avoid unrelated posters.
    try:
        tmdb_items, _ = tmdb_search(f"{title} {year}".strip(), kind, 1)
        for item in tmdb_items:
            if _exact_match(item, title, year):
                add_option(item.get("poster"), "TMDB")
            if len(options) >= 6:
                break
    except Exception:
        log.exception("TMDB poster carousel search failed")

    # Free image results provide alternatives when TMDB has few/no matches.
    if len(options) < 6:
        try:
            suffix = "web series poster" if kind == "tv" else "movie poster"
            for item in free_image_search(f'"{title}" {year} {suffix}'.strip(), 8):
                add_option(item.get("image"), item.get("source", "Free image search"))
                if len(options) >= 6:
                    break
        except Exception:
            log.exception("Free poster carousel search failed")

    if options:
        post["poster_options"] = options
        post["poster_index"] = 0
        post["poster_selected"] = True


def check_target_diagnostic(target):
    result = {"target": str(target), "name": "", "chat_ok": False, "bot_admin": False,
              "can_post": False, "error": ""}
    try:
        chat = bot.get_chat(int(target) if str(target).lstrip("-").isdigit() else target)
        result["chat_ok"] = True
        result["name"] = getattr(chat, "title", None) or getattr(chat, "username", None) or ""
        me = bot.get_me()
        member = bot.get_chat_member(chat.id, me.id)
        status = getattr(member, "status", "")
        result["bot_admin"] = status in ("administrator", "creator")
        can_post = getattr(member, "can_post_messages", None)
        result["can_post"] = bool(result["bot_admin"] and (can_post is None or can_post))
        if not result["name"]:
            result["error"] = "Telegram returned Chat but no title/username"
        elif not result["bot_admin"]:
            result["error"] = f"Bot membership status: {status}"
        elif not result["can_post"]:
            result["error"] = "Bot has no Post Messages permission"
    except Exception as exc:
        result["error"] = f"{type(exc).__name__}: {exc}"
    return result


def target_display_name(target):
    """Resolve name; never persist failed lookups so later calls retry."""
    key = str(target)
    if key in TARGET_NAME_CACHE and TARGET_NAME_CACHE[key] != "பெயர் கிடைக்கவில்லை":
        return TARGET_NAME_CACHE[key]
    diagnostic = check_target_diagnostic(key)
    if diagnostic["name"]:
        TARGET_NAME_CACHE[key] = diagnostic["name"]
        return diagnostic["name"]
    TARGET_NAME_CACHE.pop(key, None)
    return "பெயர் கிடைக்கவில்லை"


def _tmdb_health_check():
    if not TMDB_API_KEY:
        set_service("tmdb", "offline", "TMDB_API_KEY is missing")
        notify_admin_error("TMDB API", "TMDB_API_KEY is missing", "TMDB")
        return
    try:
        data = request_json("https://api.themoviedb.org/3/configuration",
                            params={"api_key": TMDB_API_KEY})
        if not isinstance(data, dict) or not data:
            raise RuntimeError("Empty or invalid TMDB response")
        set_service("tmdb", "online", "API key accepted; configuration response received")
        clear_admin_error("TMDB API", "TMDB")
    except requests.HTTPError as exc:
        code = getattr(exc.response, "status_code", None)
        set_service("tmdb", "offline", f"HTTP {code}: {exc}")
        notify_admin_error("TMDB API", f"HTTP {code}: {exc}", "TMDB")
    except Exception as exc:
        set_service("tmdb", "offline", exc)
        notify_admin_error("TMDB API", exc, "TMDB")


def _monitor_optional_api(name, url, params=None):
    try:
        request_json(url, params=params)
        set_service(name, "online", "API responded successfully")
        clear_admin_error(f"{name.upper()} API", name.upper())
    except Exception as exc:
        set_service(name, "offline", exc)
        notify_admin_error(f"{name.upper()} API", exc, name.upper())


def health_monitor_worker():
    while True:
        try:
            set_service("tmdb", "checking", "Hourly check running")
            _tmdb_health_check()
            if OMDB_API_KEY:
                _monitor_optional_api("omdb", "https://www.omdbapi.com/",
                                      {"apikey": OMDB_API_KEY, "t": "Inception"})
            else:
                set_service("omdb", "offline", "OMDB_API_KEY not configured")
            _monitor_optional_api("cinemeta", f"{CINEMETA_BASE}/catalog/movie/top.json")
            _monitor_optional_api("tvmaze", "https://api.tvmaze.com/shows/1")
            try:
                bot.get_me()
                set_service("telegram", "online", "Bot API getMe successful")
                clear_admin_error("Telegram API", "Telegram")
            except Exception as exc:
                set_service("telegram", "offline", exc)
                notify_admin_error("Telegram API", exc, "Telegram")
            try:
                with open(DATA_FILE, "a", encoding="utf-8"):
                    pass
                set_service("database", "online", "JSON storage is writable")
            except Exception as exc:
                set_service("database", "offline", exc)
                notify_admin_error("Database", exc, "JSON")
            set_service("scheduler", "online", "Scheduler worker configured")
            set_service("auto_posting", "online", "Approval publishing + daily 7 PM delete / 11 PM repost routine loaded")
            set_service("flask", "online", "Flask health server configured")
        except Exception:
            log.exception("Health monitor loop failed")
        time.sleep(3600)


def start_health_monitor():
    global MONITOR_STARTED
    with MONITOR_LOCK:
        if MONITOR_STARTED:
            return
        MONITOR_STARTED = True
    threading.Thread(target=health_monitor_worker, daemon=True, name="health-monitor").start()


SCHEDULER_STARTED = False
SCHEDULER_START_LOCK = threading.Lock()


def start_schedule_worker():
    global SCHEDULER_STARTED
    with SCHEDULER_START_LOCK:
        if SCHEDULER_STARTED:
            return
        SCHEDULER_STARTED = True
    threading.Thread(target=schedule_worker, daemon=True, name="post-scheduler").start()


def telegram_api_retry(method, *args, **kwargs):
    """Retry Telegram flood-control responses using retry_after, with bounded backoff."""
    for attempt in range(3):
        try:
            return method(*args, **kwargs)
        except Exception as exc:
            text_error = str(exc).lower()
            retry_after = None
            result_json = getattr(exc, "result_json", None)
            if isinstance(result_json, dict):
                retry_after = (result_json.get("parameters") or {}).get("retry_after")
            error_code = getattr(exc, "error_code", None)
            if attempt >= 2 or not (error_code == 429 or "too many requests" in text_error or "retry after" in text_error):
                raise
            try:
                delay = min(30, max(1, int(retry_after or (2 ** attempt))))
            except Exception:
                delay = 2 ** attempt
            time.sleep(delay)


@bot.message_handler(commands=["pendingids"])
def pending_ids_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    if not PENDING:
        return bot.reply_to(message, "Pending posts இல்லை.")
    rows = ["📝 <b>PENDING POST IDS</b>"]
    for pid, post in sorted(PENDING.items(), key=lambda x: x[1].get("created", 0), reverse=True)[:40]:
        scheduled = post.get("scheduled_at")
        when = datetime.fromtimestamp(int(scheduled), IST).strftime("%d-%m-%Y %H:%M") if scheduled else "Not scheduled"
        rows.append(f"\n🎬 {esc(post.get('title','Untitled'))}\nID: <code>{esc(pid)}</code>\nSchedule: {esc(when)}")
    bot.reply_to(message, "\n".join(rows)[:4000])


@bot.message_handler(commands=["instaretry"])
def instagram_retry_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    args = (message.text or "").split(maxsplit=1)
    if len(args) != 2:
        return bot.reply_to(message, "பயன்பாடு: /instaretry POST_ID")
    pid = args[1].strip()
    rec = PUBLISHED.get(pid)
    if not rec or not rec.get("post", {}).get("instagram_enabled"):
        return bot.reply_to(message, "Instagram ON செய்யப்பட்ட Published Post கிடைக்கவில்லை.")
    try:
        media_id = publish_instagram_once(pid, rec["post"])
        if media_id:
            bot.reply_to(message, f"✅ Instagram-ல் publish ஆனது.\nMedia ID: <code>{esc(media_id)}</code>")
        else:
            bot.reply_to(message, "Instagram publish ஏற்கனவே நடைபெறுகிறது அல்லது முடிந்துவிட்டது.")
    except Exception as exc:
        bot.reply_to(message, "❌ Instagram publish தோல்வி:\n<code>" + esc(str(exc)[:1300]) + "</code>")


@bot.message_handler(commands=["schedulepost"])
def schedule_post_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    return bot.reply_to(message,
        "⛔ பழைய Future Schedule நிறுத்தப்பட்டுள்ளது.\n"
        "Post-ஐ வழக்கம்போல் Publish Now செய்யுங்கள்.\n"
        "🕖 தினமும் 7 PM – Bot posts delete + Repost / Delete கேட்கும்.\n"
        "🌙 தினமும் 11 PM – Repost தேர்வு செய்தவை மட்டும் ஒருமுறை auto-post ஆகும்.")


@bot.message_handler(commands=["unschedule"])
def unschedule_post_command(message):
    if not is_admin_user(message.from_user): return bot.reply_to(message, "❌ Admin மட்டும்.")
    args = (message.text or "").split()
    if len(args) != 2: return bot.reply_to(message, "பயன்பாடு: /unschedule POST_ID")
    pid = args[1]
    post = PENDING.get(pid)
    if not post or not post.get("scheduled_at"): return bot.reply_to(message, "Scheduled Post கிடைக்கவில்லை.")
    post.pop("scheduled_at", None); post.pop("scheduled_retry_at", None)
    save_pending(); bot.reply_to(message, f"✅ Schedule Cancelled. Draft Pending-ல் பாதுகாப்பாக உள்ளது.\n🎬 {esc(post.get('title'))}")


@bot.message_handler(commands=["checktargets"])
def check_targets_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    if not TARGETS:
        return bot.reply_to(message, "Target channels எதுவும் configure செய்யப்படவில்லை.")
    bot.reply_to(message, "🔎 Channel diagnostic தொடங்குகிறது...")
    lines = ["🧪 <b>CHANNEL ADMIN DIAGNOSTIC</b>"]
    for target in TARGETS:
        d = check_target_diagnostic(target)
        lines.append(
            f"\n<b>{esc(d['name'] or 'பெயர் கிடைக்கவில்லை')}</b>\n"
            f"ID: <code>{esc(target)}</code>\n"
            f"Chat ID: {'🟢 OK' if d['chat_ok'] else '🔴 Failed'}\n"
            f"Bot Admin: {'🟢 Yes' if d['bot_admin'] else '🔴 No'}\n"
            f"Post Permission: {'🟢 Yes' if d['can_post'] else '🔴 No'}\n"
            f"API Error: <code>{esc(d['error'] or 'None')}</code>"
        )
    bot.send_message(message.chat.id, "\n".join(lines)[:4000])


@bot.message_handler(commands=["status"])
def status_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    names = [("telegram", "Telegram Bot"), ("tmdb", "TMDB"), ("omdb", "OMDb"),
             ("cinemeta", "Cinemeta"), ("tvmaze", "TVmaze"), ("poster", "Poster Search"),
             ("database", "Database"), ("scheduler", "Scheduler"),
             ("auto_posting", "Auto Posting"), ("flask", "Flask Keep-Alive")]
    icons = {"online": "🟢", "offline": "🔴", "checking": "🟡"}
    lines = ["🩺 <b>MY CINI SPOT – BOT HEALTH</b>"]
    for key, label in names:
        state = SERVICE_STATE.get(key, {"status": "checking", "detail": "Not checked"})
        lines.append(f"{icons.get(state['status'], '🟡')} <b>{label}</b> — {state['status'].upper()}\n   <i>{esc(state.get('detail', ''))}</i>")
    lines.append(f"\n📝 Pending: {len(PENDING)} | 📤 Published: {len(PUBLISHED)} | 📢 Targets: {len(TARGETS)}")
    lines.append("\nTMDB monitor: hourly. First health check runs at startup.")
    bot.reply_to(message, "\n".join(lines))


# Multi-channel selector: one inline message is edited on every click.
def target_selection_keyboard(pid, selected):
    kb = types.InlineKeyboardMarkup(row_width=2)
    selected_set = set(str(x) for x in selected)
    for i, target in enumerate(TARGETS):
        mark = "☑️" if str(target) in selected_set else "⬜"
        name = target_display_name(target)
        label = f"{mark} {name} | {str(target)[-10:]}"
        kb.add(types.InlineKeyboardButton(label[:60], callback_data=f"targettoggle:{pid}:{i}"))
    kb.row(
        types.InlineKeyboardButton("☑️ Select All", callback_data=f"targetall:{pid}"),
        types.InlineKeyboardButton("🧹 Clear All", callback_data=f"targetclear:{pid}")
    )
    kb.row(types.InlineKeyboardButton(
        f"🚀 Confirm & Publish ({len(selected_set)}/{len(TARGETS)})",
        callback_data=f"targetpublish:{pid}"
    ))
    kb.add(types.InlineKeyboardButton("⬅️ Back to Preview", callback_data=f"targetback:{pid}"))
    return kb


def _refresh_target_selector_message(call, pid):
    """Refresh the checklist on the exact Telegram message whose button was clicked."""
    post = PENDING.get(pid)
    if not post:
        bot.answer_callback_query(call.id, "Draft not found", show_alert=True)
        return
    selected = post.setdefault("selected_targets", [])
    # Never rely on a stale stored UI id: all checklist clicks edit this message.
    post["ui_message_id"] = call.message.message_id
    post["ui_chat_id"] = call.message.chat.id
    save_pending()
    try:
        _edit_ui(
            call.message.chat.id,
            call.message.message_id,
            f"📢 <b>Publish Targets</b>\nSelected: <b>{len(selected)}/{len(TARGETS)}</b>",
            target_selection_keyboard(pid, selected),
            has_photo=bool(post.get("ui_has_photo"))
        )
    except Exception as exc:
        if "message is not modified" not in str(exc).lower():
            log.exception("Could not refresh existing channel selector")
            bot.answer_callback_query(call.id, "Selector update ஆகவில்லை. மீண்டும் முயற்சிக்கவும்.", show_alert=True)
            return
    bot.answer_callback_query(call.id, "Selection updated")

# Backward-compatible helper name for any older callback extensions.
def _target_selection_refresh(call, pid):
    return _refresh_target_selector_message(call, pid)

# callback extension dispatches before the legacy handler's branches by wrapping
# the callback body at source-build time below.

# =========================================================
# ADDITIVE ADMIN / MAINTENANCE FEATURES
# =========================================================
import io
import zipfile

DAILY_REPORT_STATE_FILE = "daily_report_state.json"
DAILY_REPORT_STARTED = False
DAILY_REPORT_LOCK = threading.Lock()

def dashboard_text():
    now = ist_now()
    scheduled = sum(1 for x in PENDING.values() if x.get("scheduled_at"))
    failed = sum(1 for x in PENDING.values() if x.get("scheduled_retry_at"))
    return ("🔥 <b>MYCINISPOT ADMIN DASHBOARD</b>\n\n"
            f"🟢 Bot: Online\n🕒 India Time: {now.strftime('%d-%m-%Y %I:%M:%S %p')}\n\n"
            f"📝 Pending Posts: <b>{len(PENDING)}</b>\n📤 Published Posts: <b>{len(PUBLISHED)}</b>\n"
            f"⏰ Scheduled Posts: <b>{scheduled}</b>\n📢 Targets: <b>{len(TARGETS)}</b>\n"
            f"👥 Registered Bot Users: <b>{len(USER_REGISTRY)}</b>\n🚫 Blocked Users: <b>{len(BLOCKED_USERS)}</b>\n"
            f"🖼 Poster Cache: <b>{len(POSTER_FILE_CACHE)}</b>\n⚠️ Pending Retry Jobs: <b>{failed}</b>\n\n"
            "Download Count: <b>Disabled</b>")

def admin_panel_keyboard():
    kb = types.InlineKeyboardMarkup(row_width=2)
    kb.row(types.InlineKeyboardButton("📝 Posts", callback_data="pendinglist"), types.InlineKeyboardButton("📺 Channels / Groups", callback_data="targetlist"))
    kb.row(types.InlineKeyboardButton("⏰ Schedules", callback_data="schedulelist"), types.InlineKeyboardButton("🩺 Health", callback_data="healthpanel"))
    kb.row(types.InlineKeyboardButton("💾 Backup", callback_data="makebackup"), types.InlineKeyboardButton("📊 Refresh", callback_data="adminpanel"))
    return kb

def create_backup_bytes():
    payload = {"format": "mycinispot-backup-v1", "created_at": int(time.time()), "targets": TARGETS,
               "sticker_file_id": STICKER_FILE_ID, "pending": PENDING, "published": PUBLISHED,
               "poster_cache": POSTER_FILE_CACHE, "user_registry": USER_REGISTRY, "blocked_users": sorted(BLOCKED_USERS), "saved_custom_buttons": SAVED_CUSTOM_BUTTONS, "direct_files_bot_username": DIRECT_FILES_BOT_USERNAME}
    return json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")

def send_backup(chat_id):
    data = create_backup_bytes()
    f = io.BytesIO(data); f.name = f"mycinispot_backup_{ist_now().strftime('%Y%m%d_%H%M')}.json"
    bot.send_document(chat_id, f, caption="💾 <b>MyCineSpot Database Backup</b>\nஇந்த JSON file-ஐ பாதுகாப்பாக வைத்துக்கொள்ளுங்கள். Restore செய்ய /restore அனுப்பி இந்த file-ஐ upload செய்யுங்கள்.")

# =========================================================
# AUTOMATIC FULL BACKUP / RESTORE THROUGH PRIVATE TELEGRAM CHANNEL
# Uses Bot API pinned manifest so restart restore does not need channel history.
# =========================================================
AUTO_BACKUP_MARKER = "MYCINISPOT_AUTO_BACKUP_V1"
AUTO_BACKUP_STARTED = False
AUTO_BACKUP_START_LOCK = threading.Lock()
AUTO_BACKUP_CHUNK_SIZE = 15 * 1024 * 1024  # Below Telegram Bot API's 20 MB download limit.


def create_full_auto_backup_bytes():
    """Create a self-contained ZIP of bot databases/config and poster assets."""
    output = io.BytesIO()
    with LOCK:
        state = {
            "format": "mycinispot-full-backup-v1",
            "created_at": int(time.time()),
            "targets": copy.deepcopy(TARGETS),
            "sticker_file_id": STICKER_FILE_ID,
            "pending": copy.deepcopy(PENDING),
            "published": copy.deepcopy(PUBLISHED),
            "poster_cache": copy.deepcopy(POSTER_FILE_CACHE),
            "user_registry": copy.deepcopy(USER_REGISTRY),
            "blocked_users": sorted(BLOCKED_USERS),
            "saved_custom_buttons": copy.deepcopy(SAVED_CUSTOM_BUTTONS),
            "welcome_message": WELCOME_MESSAGE,
            "direct_files_bot_username": DIRECT_FILES_BOT_USERNAME,
            "user_draft": copy.deepcopy(USER_DRAFT),
            "tmdb_cache": copy.deepcopy(TMDB_CACHE),
            "image_cache": copy.deepcopy(IMAGE_CACHE),
            "target_name_cache": copy.deepcopy(TARGET_NAME_CACHE),
            "fixed_urls": sorted(FIXED_URLS),
        }
        with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            archive.writestr("state.json", json.dumps(state, ensure_ascii=False, indent=2))
            # Include auxiliary persisted state files and all poster image assets.
            for filename in (DAILY_REPORT_STATE_FILE, "daily_drops_state.json"):
                if os.path.isfile(filename):
                    archive.write(filename, arcname="extra/" + os.path.basename(filename))
            if os.path.isdir(POSTER_DIR):
                for root, _dirs, files in os.walk(POSTER_DIR):
                    for filename in files:
                        full = os.path.join(root, filename)
                        rel = os.path.relpath(full, POSTER_DIR).replace("\\", "/")
                        archive.write(full, arcname="posters/" + rel)
    output.seek(0)
    return output.getvalue()


def restore_full_auto_backup_bytes(raw):
    """Validate and restore a full ZIP backup into the running bot safely."""
    global PENDING, PUBLISHED, TARGETS, STICKER_FILE_ID, POSTER_FILE_CACHE
    global USER_REGISTRY, BLOCKED_USERS, SAVED_CUSTOM_BUTTONS, WELCOME_MESSAGE
    global USER_DRAFT, TMDB_CACHE, IMAGE_CACHE, TARGET_NAME_CACHE, FIXED_URLS, DIRECT_FILES_BOT_USERNAME
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        names = set(archive.namelist())
        if "state.json" not in names:
            raise ValueError("state.json missing")
        state = json.loads(archive.read("state.json").decode("utf-8"))
        if state.get("format") != "mycinispot-full-backup-v1":
            raise ValueError("Backup format mismatch")
        if not isinstance(state.get("pending"), dict) or not isinstance(state.get("published"), dict):
            raise ValueError("Invalid post database")
        PENDING = state["pending"]
        PUBLISHED = state["published"]
        TARGETS = list(dict.fromkeys(str(x) for x in state.get("targets", []) if str(x)))
        STICKER_FILE_ID = str(state.get("sticker_file_id") or "")
        POSTER_FILE_CACHE = state.get("poster_cache", {}) if isinstance(state.get("poster_cache", {}), dict) else {}
        USER_REGISTRY = state.get("user_registry", {}) if isinstance(state.get("user_registry", {}), dict) else {}
        BLOCKED_USERS = set(str(x) for x in state.get("blocked_users", []))
        SAVED_CUSTOM_BUTTONS = [x for x in state.get("saved_custom_buttons", []) if isinstance(x, dict)]
        WELCOME_MESSAGE = str(state.get("welcome_message", "") or "")[:4096]
        DIRECT_FILES_BOT_USERNAME = re.sub(r"^@", "", str(state.get("direct_files_bot_username", "") or "").strip())
        USER_DRAFT = state.get("user_draft", {}) if isinstance(state.get("user_draft", {}), dict) else {}
        TMDB_CACHE = state.get("tmdb_cache", {}) if isinstance(state.get("tmdb_cache", {}), dict) else {}
        IMAGE_CACHE = state.get("image_cache", {}) if isinstance(state.get("image_cache", {}), dict) else {}
        TARGET_NAME_CACHE = state.get("target_name_cache", {}) if isinstance(state.get("target_name_cache", {}), dict) else {}
        FIXED_URLS = set(str(x) for x in state.get("fixed_urls", []))

        os.makedirs(POSTER_DIR, exist_ok=True)
        for member in names:
            if member.startswith("posters/") and not member.endswith("/"):
                relative = member[len("posters/"):]
                if not relative or os.path.isabs(relative) or ".." in relative.split("/"):
                    continue
                destination = os.path.join(POSTER_DIR, *relative.split("/"))
                os.makedirs(os.path.dirname(destination), exist_ok=True)
                with open(destination, "wb") as poster_file:
                    poster_file.write(archive.read(member))
            elif member.startswith("extra/") and member.count("/") == 1:
                filename = os.path.basename(member)
                if filename in (DAILY_REPORT_STATE_FILE, "daily_drops_state.json"):
                    with open(filename, "wb") as extra_file:
                        extra_file.write(archive.read(member))
    save_config()
    save_pending()
    return state


def _download_telegram_file(file_id):
    file_info = bot.get_file(file_id)
    return bot.download_file(file_info.file_path)


def _restore_latest_pinned_auto_backup():
    """Restore from the latest pinned manifest; no Bot API history access needed."""
    chat = bot.get_chat(BACKUP_CHANNEL_ID)
    pinned = getattr(chat, "pinned_message", None)
    document = getattr(pinned, "document", None) if pinned else None
    filename = (getattr(document, "file_name", "") or "") if document else ""
    caption = (getattr(pinned, "caption", "") or "") if pinned else ""
    if not document or not filename.startswith("mycinispot_manifest_") or AUTO_BACKUP_MARKER not in caption:
        log.warning("No pinned MyCineSpot backup manifest found in backup channel")
        return False

    manifest_raw = _download_telegram_file(document.file_id)
    manifest = json.loads(manifest_raw.decode("utf-8"))
    if manifest.get("format") != "mycinispot-backup-manifest-v1":
        raise ValueError("Pinned backup manifest format is invalid")
    parts = manifest.get("parts")
    if not isinstance(parts, list) or not parts:
        raise ValueError("Pinned backup manifest has no backup parts")

    combined = bytearray()
    for part in parts:
        file_id = str(part.get("file_id") or "")
        if not file_id:
            raise ValueError("Backup part file ID missing")
        chunk = _download_telegram_file(file_id)
        if len(chunk) != int(part.get("size", -1)):
            raise ValueError("Backup part size mismatch")
        import hashlib
        if hashlib.sha256(chunk).hexdigest() != part.get("sha256"):
            raise ValueError("Backup part checksum mismatch")
        combined.extend(chunk)
    if len(combined) != int(manifest.get("total_size", -1)):
        raise ValueError("Full backup size mismatch")
    restored = restore_full_auto_backup_bytes(bytes(combined))
    log.info("Automatic restore completed from pinned backup created_at=%s", restored.get("created_at"))
    return True


def _read_previous_auto_backup_messages():
    """Read message IDs from the currently pinned manifest before replacing it."""
    try:
        chat = bot.get_chat(BACKUP_CHANNEL_ID)
        pinned = getattr(chat, "pinned_message", None)
        doc = getattr(pinned, "document", None) if pinned else None
        filename = (getattr(doc, "file_name", "") or "") if doc else ""
        caption = (getattr(pinned, "caption", "") or "") if pinned else ""
        if not doc or not filename.startswith("mycinispot_manifest_") or AUTO_BACKUP_MARKER not in caption:
            return []
        old = json.loads(_download_telegram_file(doc.file_id).decode("utf-8"))
        ids = [int(x["message_id"]) for x in old.get("parts", []) if x.get("message_id")]
        if getattr(pinned, "message_id", None):
            ids.append(int(pinned.message_id))
        return list(dict.fromkeys(ids))
    except Exception:
        log.exception("Could not read previous auto-backup manifest; keeping old backup safely")
        return []


def _upload_full_auto_backup():
    import hashlib
    # Capture old message IDs first. Never remove the previous backup until the
    # replacement has been fully uploaded, verified by its manifest, and pinned.
    previous_message_ids = _read_previous_auto_backup_messages()
    raw = create_full_auto_backup_bytes()
    backup_tag = ist_now().strftime("%Y%m%d_%H%M%S") + "_" + secrets.token_hex(3)
    parts = []
    for offset in range(0, len(raw), AUTO_BACKUP_CHUNK_SIZE):
        chunk = raw[offset:offset + AUTO_BACKUP_CHUNK_SIZE]
        part_number = len(parts) + 1
        stream = BytesIO(chunk)
        stream.name = f"mycinispot_backup_{backup_tag}_part{part_number:03d}.bin"
        sent = bot.send_document(
            BACKUP_CHANNEL_ID, stream,
            caption=(f"{AUTO_BACKUP_MARKER}\nMyCineSpot backup data part "
                     f"{part_number} • {len(chunk)} bytes"),
        )
        if not getattr(sent, "document", None):
            raise RuntimeError("Telegram did not return uploaded backup document metadata")
        parts.append({
            "file_id": sent.document.file_id,
            "message_id": sent.message_id,
            "size": len(chunk),
            "sha256": hashlib.sha256(chunk).hexdigest(),
        })

    manifest = {
        "format": "mycinispot-backup-manifest-v1",
        "created_at": int(time.time()),
        "total_size": len(raw),
        "parts": parts,
    }
    manifest_stream = BytesIO(json.dumps(manifest, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    manifest_stream.name = f"mycinispot_manifest_{backup_tag}.json"
    manifest_message = bot.send_document(
        BACKUP_CHANNEL_ID, manifest_stream,
        caption=(f"{AUTO_BACKUP_MARKER}\n💾 MyCineSpot FULL AUTO BACKUP\n"
                 f"🕒 {ist_now().strftime('%d-%m-%Y %I:%M:%S %p')} IST\n"
                 f"📦 Parts: {len(parts)} | Size: {len(raw)} bytes\n"
                 "இந்த Pinned Manifest மூலம் Restart ஆனதும் Auto Restore ஆகும்."),
    )
    bot.pin_chat_message(BACKUP_CHANNEL_ID, manifest_message.message_id, disable_notification=True)
    log.info("Full auto backup uploaded and latest manifest pinned (%s parts)", len(parts))

    # Keep only the newly pinned backup. Delete older parts + old manifest only
    # after the new manifest is safely pinned. Legacy manifests without part
    # message IDs are left untouched rather than risking deletion of unrelated posts.
    deleted = 0
    for old_message_id in previous_message_ids:
        if old_message_id == manifest_message.message_id:
            continue
        try:
            bot.delete_message(BACKUP_CHANNEL_ID, old_message_id)
            deleted += 1
        except Exception:
            log.warning("Could not delete previous backup message_id=%s", old_message_id, exc_info=True)
    log.info("Previous auto-backup cleanup finished; deleted=%s messages", deleted)


def _auto_backup_worker():
    """Back up after state changes and periodically; startup restore runs synchronously first."""
    try:
        first_upload = True
        while True:
            try:
                # Preserve the immediate startup backup, then react to state changes or 30-minute timeout.
                if not first_upload:
                    if AUTO_BACKUP_DIRTY.wait(timeout=AUTO_BACKUP_INTERVAL_SECONDS):
                        AUTO_BACKUP_DIRTY.clear()
                        time.sleep(3)  # Coalesce several rapid saves into one complete snapshot.
                        AUTO_BACKUP_DIRTY.clear()
                first_upload = False
                _upload_full_auto_backup()
            except Exception:
                log.exception("Automatic Telegram backup failed; retrying in 60 seconds")
                time.sleep(60)
    except Exception:
        log.exception("Automatic backup worker stopped")


def start_auto_backup_worker():
    global AUTO_BACKUP_STARTED
    with AUTO_BACKUP_START_LOCK:
        if AUTO_BACKUP_STARTED:
            return
        AUTO_BACKUP_STARTED = True
    threading.Thread(target=_auto_backup_worker, daemon=True, name="telegram-auto-backup").start()


def _daily_report_text():
    today = ist_now().strftime("%d-%m-%Y")
    movie_count = sum(1 for x in PUBLISHED.values() if x.get("post", {}).get("kind") != "tv")
    series_count = len(PUBLISHED) - movie_count
    scheduled = sum(1 for x in PENDING.values() if x.get("scheduled_at"))
    failed = sum(1 for x in PENDING.values() if x.get("scheduled_retry_at"))
    return ("📊 <b>MYCINISPOT DAILY REPORT</b>\n\n"
            f"📅 Date: {today}\n📤 Published Posts: <b>{len(PUBLISHED)}</b>\n"
            f"🎬 Movies: {movie_count}\n📺 Web Series: {series_count}\n"
            f"📝 Pending: {len(PENDING)}\n⏰ Scheduled: {scheduled}\n"
            f"⚠️ Retry / Failed Pending: {failed}\n📢 Target Channels / Groups: {len(TARGETS)}\n"
            f"👥 Registered Users: {len(USER_REGISTRY)}\n🖼 Poster Cache: {len(POSTER_FILE_CACHE)}\n\n"
            "🔗 Download Count: Not collected\n🤖 Bot Status: Online")

def _telegram_message_link(chat_id, message_id):
    """Return a Telegram deep link for a message in its own destination channel."""
    if not chat_id or not message_id:
        return ""
    chat_text = str(chat_id).strip()
    if chat_text.startswith("@"):
        return f"https://t.me/{chat_text[1:]}/{int(message_id)}"
    try:
        chat = bot.get_chat(chat_id)
        username = getattr(chat, "username", None)
        if username:
            return f"https://t.me/{username}/{int(message_id)}"
    except Exception as exc:
        log.info("Could not resolve public username for %s: %s", chat_text, exc)
    # Telegram private supergroup/channel links use the internal ID without -100.
    if chat_text.startswith("-100") and chat_text[4:].isdigit():
        return f"https://t.me/c/{chat_text[4:]}/{int(message_id)}"
    return ""


def _daily_post_link_for_target(record, target_chat_id):
    """Find this post's live message in the selected channel only."""
    # A deleted first-copy must never leave a stale Click Here link in the report.
    if record.get("auto_deleted"):
        return ""
    destinations = record.get("messages") or []
    for destination in destinations:
        if str(destination.get("chat_id")) != str(target_chat_id):
            continue
        return _telegram_message_link(target_chat_id, destination.get("message_id"))
    # Backward compatibility only for older records that have no messages array.
    if not destinations and str(record.get("channel_id")) == str(target_chat_id) and record.get("message_id"):
        return _telegram_message_link(target_chat_id, record.get("message_id"))
    return ""


def _daily_release_report_text(day_start=None, day_end=None, target_chat_id=None):
    """Build today's release list, excluding custom/report posts and formatting series metadata."""
    now = ist_now()
    start = day_start if day_start is not None else int(now.replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
    end = day_end if day_end is not None else int(now.replace(hour=23, minute=59, second=59, microsecond=999999).timestamp())
    movies, series = [], []

    for pid, record in list(PUBLISHED.items()):
        try:
            published_at = int(record.get("published_at") or 0)
        except (TypeError, ValueError):
            continue
        if not (start <= published_at <= end):
            continue

        post = record.get("post") or {}
        if (post.get("is_daily_release_report") or post.get("is_custom_message_post")
                or str(post.get("kind") or "").lower() in ("report", "custom")):
            continue

        title = str(post.get("title") or "Untitled").strip()
        year = str(post.get("year") or "").strip()
        if not year:
            match = re.search(r"\b(?:19|20)\d{2}\b", title)
            year = match.group(0) if match else ""
        # Remove a year wherever it appears in the supplied title (often before S03).
        if year:
            title = re.sub(rf"\s*\(?\s*{re.escape(year)}\s*\)?(?=\s|$)", " ", title).strip()
            title = re.sub(r"\s+", " ", title)

        language = str(post.get("audio") or "").strip()
        if language.lower() in ("unknown", "unknown language", "n/a", "none", "-"):
            language = ""
        if language:
            language = re.sub(r"\s*[,/|+&]\s*", " • ", language)

        kind = str(post.get("kind") or "movie").lower()
        is_series = kind in ("tv", "series", "webseries", "web_series")
        target_link = _daily_post_link_for_target(record, target_chat_id) if target_chat_id is not None else ""
        # A channel's DAILY CINEMA DROPS must list only posts that were
        # actually published to that same channel and still have a live link.
        # Do not show unpublished items or entries without a Click Here link.
        if target_chat_id is not None and not target_link:
            continue
        quality = str(post.get("quality") or "").strip()
        if not quality:
            # Download labels can supply digital source tags, but a bare TS token
            # there may be part of a filename/title; never infer Theater Print from it.
            labels = " ".join(str(x.get("label") or "") for x in (post.get("links") or []))
            qmatch = re.search(r"(?i)\b(2160p|1440p|1080p|720p|540p|480p|360p|4k|HQ\s*HDRip|HDRip|WEB[- ]?DL|WEBRip|BluRay|BDRip|DVDRip)\b", labels)
            quality = qmatch.group(1) if qmatch else ""
        quality = normalize_quality_display(quality, allow_theater=not is_series)

        if kind in ("tv", "series", "webseries", "web_series"):
            season = str(post.get("season") or "").strip()
            season_match = re.search(r"(?i)\bS(?:EASON\s*)?(\d{1,2})\b", title + " " + season)
            season_no = season_match.group(1).zfill(2) if season_match else ""
            # Preserve complete episode ranges from labels such as
            # "633.55MB EP(81-84)". episode_number() intentionally returns
            # only the first episode for sorting, so it cannot be used alone
            # to build the daily report range.
            numbers = set()
            for link_item in (post.get("links") or []):
                label = str(link_item.get("label") or "")
                range_match = re.search(
                    r"(?i)\bEP(?:ISODE)?\s*\(?\s*(\d{1,4})\s*[-–—]\s*(\d{1,4})\s*\)?",
                    label,
                )
                if range_match:
                    numbers.update((int(range_match.group(1)), int(range_match.group(2))))
                else:
                    single_number = episode_number(label)
                    if single_number is not None:
                        numbers.add(single_number)
            numbers = sorted(numbers)
            if not numbers:
                ep_text = str(post.get("episode") or "")
                range_match = re.search(r"(?i)(?:EP(?:ISODE)?\s*)?\(?\s*(\d{1,4})\s*[-–—]\s*(\d{1,4})\s*\)?", ep_text)
                if range_match:
                    numbers = [int(range_match.group(1)), int(range_match.group(2))]
                else:
                    numbers = sorted({int(x) for x in re.findall(r"\d+", ep_text)})
            if not numbers:
                for pattern in (r"(?i)\bEP(?:ISODE)?\s*\(?\s*(\d+)\s*[-–—]\s*(\d+)",
                                r"(?i)\bS\d{1,2}\s*E(\d+)"):
                    m = re.search(pattern, title)
                    if m:
                        numbers = [int(x) for x in m.groups()]
                        break
            title = re.sub(r"(?i)\s+S(?:EASON\s*)?\d{1,2}.*$", "", title).strip()
            episode_text = ""
            if numbers:
                episode_text = f" EP ({numbers[0]:02d}-{numbers[-1]:02d})" if len(numbers) > 1 else f" EP ({numbers[0]:02d})"
            season_text = f" S{season_no}" if season_no else ""
            display_title = f"{title} ({year})" if year else title
            display_title += season_text + episode_text
            details = " • ".join(x for x in (language, quality) if x)
            series.append((display_title, details, str(pid), target_link))
        else:
            display_title = f"{title} ({year})" if year else title
            details = " • ".join(x for x in (language, quality) if x)
            movies.append((display_title, details, str(pid), target_link))

    if not movies and not series:
        return ""

    date_label = now.strftime("%d %B %Y").upper()
    lines = ["<b>✦ DAILY CINEMA DROPS ✦</b>", f"📅 <b>{esc(date_label)}</b>", "━━━━━━━━━━━━━━━━━━━━", ""]
    if movies:
        lines.extend([f"<b>🔥 MOVIES • {len(movies):02d} 👇🏽</b>", ""])
        for index, (title, details, _pid, target_link) in enumerate(movies, 1):
            suffix = f" — 🔊 {details}" if details else ""
            line = f"{index}. 🎞️ {esc(title)}{esc(suffix)}"
            if target_link:
                line += f'\n   🔗 <a href="{esc(target_link)}">Click Here</a>'
            lines.extend([line, ""])
    if series:
        if movies:
            lines.extend(["━━━━━━━━━━━━━━━━━━━━", ""])
        lines.extend([f"<b>🍿 WEB SERIES • {len(series):02d} 👇🏽</b>", ""])
        for index, (title, details, _pid, target_link) in enumerate(series, 1):
            suffix = f" — 🔊 {details}" if details else ""
            line = f"{index}. 🎞️ {esc(title)}{esc(suffix)}"
            if target_link:
                line += f'\n   🔗 <a href="{esc(target_link)}">Click Here</a>'
            lines.extend([line, ""])
    lines.extend([
        "━━━━━━━━━━━━━━━━━━━━", "          <b>✦ POWERED BY ✦</b>",
        f"       <b>🔥 {esc(BRAND)} 🔥</b>", "━━━━━━━━━━━━━━━━━━━━",
        "<b>✧ YOUR ENTERTAINMENT HUB ✧</b>", "🎬 All Language Movies &amp; Web Series",
        "📺 Tamil TV Series (Zee • Sun • Vijay TV)", "🗞️ All Newspapers (PDF)",
        "📚 Magazines", "📰 Cinema News Updates", "🏏 Cricket Highlights",
        "🔎 24/7 Movies Search Group", "⚡ Daily Updates • Always Available",
        "━━━━━━━━━━━━━━━━━━━━", "❤️ SHARE • SUPPORT • STAY CONNECTED ❤️",
    ])
    return "\n".join(lines).strip()[:3900]



def _serial_update_summary(record):
    post = record.get("post") or {}
    title = str(post.get("title") or "Web Series").strip()
    season = str(post.get("season") or "").strip()
    if not season:
        sm = re.search(r"(?i)\bS(?:EASON\s*)?(\d{1,2})\b", title)
        season = ("S" + sm.group(1).zfill(2)) if sm else ""
    name = re.sub(r"(?i)\s*[-–:|]?\s*(?:S(?:EASON\s*)?\d{1,2})(?:\s*E\d{1,4})?.*$", "", title).strip(" -–:|")
    if not name:
        name = title
    numbers = set()
    for item in (post.get("links") or []):
        label = str(item.get("label") or "")
        rm = re.search(r"(?i)\bEP(?:ISODE)?\s*\(?\s*(\d{1,4})\s*[-–—]\s*(\d{1,4})\s*\)?", label)
        if rm:
            numbers.update((int(rm.group(1)), int(rm.group(2))))
        else:
            n = episode_number(label)
            if n is not None:
                numbers.add(n)
    if not numbers:
        ep = str(post.get("episode") or "")
        rm = re.search(r"(?i)(?:EP(?:ISODE)?\s*)?\(?\s*(\d{1,4})\s*[-–—]\s*(\d{1,4})\s*\)?", ep)
        if rm:
            numbers.update((int(rm.group(1)), int(rm.group(2))))
        else:
            numbers.update(int(x) for x in re.findall(r"\d+", ep))
    if not numbers:
        numbers.update(post.get("latest_episode_numbers") or [])
    if not numbers:
        return name, season, ""
    nums = sorted(numbers)
    ep_text = f"EP ({nums[0]:02d} - {nums[-1]:02d})" if len(nums) > 1 else f"EP ({nums[0]:02d})"
    return name, season, ep_text


@bot.message_handler(commands=["serialupdates"])
def serial_updates_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    latest = {}
    for pid, record in PUBLISHED.items():
        post = record.get("post") or {}
        if str(post.get("kind") or "").lower() not in ("tv", "series", "webseries", "web_series"):
            continue
        name, season, ep_text = _serial_update_summary(record)
        if not ep_text:
            continue
        key = re.sub(r"\W+", "", name.lower())
        stamp = int(record.get("published_at") or 0)
        if key not in latest or stamp > latest[key][0]:
            latest[key] = (stamp, name, season, ep_text)
    if not latest:
        return bot.reply_to(message, "ℹ️ இன்னும் எந்த Web Series episode-மும் publish செய்யப்படவில்லை.")
    lines = ["📺 <b>SERIAL UPDATES</b>", ""]
    rows = sorted(latest.values(), key=lambda x: x[1].lower())
    for i, (_, name, season, ep_text) in enumerate(rows, 1):
        season_text = f" {season}" if season else ""
        lines.append(f"{i}. <b>{esc(name)}</b>\n   🎬 {esc((season_text + ' ' + ep_text).strip())}")
    bot.reply_to(message, "\n\n".join(lines))


@bot.message_handler(commands=["today"])
def today_release_command(message):
    """Create today's release list as a normal pending post for admin target selection."""
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")

    report_text = _daily_release_report_text()
    if not report_text:
        return bot.reply_to(message, "ℹ️ இன்று இதுவரை எந்த Movie / Web Series-மும் Publish ஆகவில்லை.")

    pid = "today_" + str(int(time.time() * 1000))
    report_post = {
        "title": "Daily Release Report",
        "kind": "report",
        "links": [],
        "poster": "",
        "poster_type": "",
        "report_html": report_text,
        "is_daily_release_report": True,
        "created": int(time.time()),
        "submitted_by": message.from_user.id,
        "submitted_chat": message.chat.id,
        "selected_targets": [],
    }
    PENDING[pid] = report_post
    save_pending()
    bot.send_message(message.chat.id, "✅ <b>Today's Release Report உருவாக்கப்பட்டது.</b>\nChannel தேர்வு செய்து Publish செய்யுங்கள்.")
    send_preview(message.chat.id, pid)


@bot.message_handler(commands=["sendpost", "post"])
def send_custom_post_command(message):
    """Create an image/text custom post, then use the standard channel selector."""
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")

    body = ""
    photo_file_id = ""
    if message.reply_to_message:
        replied = message.reply_to_message
        body = (getattr(replied, "text", None) or getattr(replied, "caption", None) or "").strip()
        if getattr(replied, "photo", None):
            photo_file_id = replied.photo[-1].file_id

    if not body and not photo_file_id:
        raw = (message.text or "").strip()
        parts = raw.split(maxsplit=1)
        body = parts[1].strip() if len(parts) > 1 else ""

    if photo_file_id and len(esc(body)) > 1024:
        return bot.reply_to(message, "❌ Photo caption 1024 characters-க்குள் இருக்க வேண்டும்.")
    if not photo_file_id and len(esc(body)) > 4096:
        return bot.reply_to(message, "❌ Text 4096 characters-க்குள் இருக்க வேண்டும்.")

    pid = "custom_" + str(int(time.time() * 1000))
    custom_post = {
        "title": "Custom Channel Post",
        "kind": "report",
        "links": [dict(x) for x in SAVED_CUSTOM_BUTTONS],
        "poster": photo_file_id,
        "poster_type": "telegram" if photo_file_id else "",
        "custom_caption": body,
        "is_custom_message_post": True,
        "custom_url_buttons": True,
        "created": int(time.time()),
        "submitted_by": message.from_user.id,
        "submitted_chat": message.chat.id,
        "selected_targets": [],
    }
    PENDING[pid] = custom_post
    save_pending()

    if not body and not photo_file_id:
        USER_DRAFT[str(message.chat.id)] = {"waiting": True, "pid": pid, "action": "custom_post_content"}
        bot.send_message(
            message.chat.id,
            "✍️ <b>Custom Post Editor</b>\n\n"
            "Text மட்டும் அனுப்பலாம் அல்லது Photo + Caption அனுப்பலாம்.\n"
            "Photo-வுடன் caption சேர்த்தால் image + text post ஆகும்.\n\n"
            "அதிகபட்சம்: Text 4096 / Photo caption 1024 characters.\n"
            "பிறகு Preview-ல் Add URL Button மூலம் புதிய button சேர்க்கலாம்.\n"
            "Save Buttons செய்தவை அடுத்த /post-ல் தானாக வரும்; தேவையில்லாததை Saved Buttons-ல் Delete செய்யலாம்.\n"
            "/cancel - Cancel"
        )
        return

    bot.send_message(message.chat.id, "✅ <b>Custom Post Preview தயார்.</b>\nURL buttons சேர்க்கவும் அல்லது வழக்கம்போல் Channel தேர்வு செய்து Publish செய்யவும்.")
    send_preview(message.chat.id, pid)


def daily_report_worker():
    while True:
        try:
            now = ist_now()
            if now.hour == 21 and now.minute >= 0:
                day = now.strftime("%Y-%m-%d")
                try:
                    with open(DAILY_REPORT_STATE_FILE, "r", encoding="utf-8") as f: last = json.load(f).get("last_sent")
                except Exception: last = None
                if last != day:
                    # Keep the existing private admin summary and backup delivery.
                    bot.send_message(ADMIN_ID, _daily_report_text())
                    try:
                        send_backup(ADMIN_ID)
                    except Exception:
                        log.exception("Daily backup delivery failed")
                    # New premium release list: configurable channel/group, defaults to admin chat.
                    try:
                        release_text = _daily_release_report_text()
                        if release_text:
                            bot.send_message(DAILY_RELEASE_REPORT_CHAT_ID, release_text, disable_web_page_preview=True)
                        else:
                            log.info("Daily release report skipped: no posts published today")
                    except Exception:
                        log.exception("Daily release report delivery failed")
                        raise
                    with open(DAILY_REPORT_STATE_FILE + ".tmp", "w", encoding="utf-8") as f: json.dump({"last_sent": day}, f)
                    os.replace(DAILY_REPORT_STATE_FILE + ".tmp", DAILY_REPORT_STATE_FILE)
            time.sleep(25)
        except Exception as exc:
            log.exception("Daily report worker failed")
            notify_admin_error("Daily Report", exc, "9 PM Report")
            time.sleep(60)

def start_daily_report_worker():
    global DAILY_REPORT_STARTED
    with DAILY_REPORT_LOCK:
        if DAILY_REPORT_STARTED: return
        DAILY_REPORT_STARTED = True
    threading.Thread(target=daily_report_worker, daemon=True, name="daily-report").start()

def check_post_links(chat_id, pid, post):
    rows = ["🔍 <b>DOWNLOAD LINK HEALTH CHECK</b>", f"🎬 {esc(post.get('title', 'Post'))}"]
    for item in post.get("links", []):
        url = str(item.get("url", ""))
        label = esc(item.get("label", "Download"))
        try:
            r = requests.head(url, allow_redirects=True, timeout=(5, 12), headers={"User-Agent":"Mozilla/5.0"})
            if r.status_code in (405, 403, 501):
                r.close(); r = requests.get(url, allow_redirects=True, timeout=(5, 12), headers={"User-Agent":"Mozilla/5.0", "Range":"bytes=0-0"}, stream=True)
            code = r.status_code; r.close()
            if 200 <= code < 400 or code in (401, 403, 405, 429):
                state = "🟢 Reachable" if code < 400 else "🟡 Host restricted / cannot confirm"
            elif code == 404 or code == 410:
                state = "🔴 Dead (HTTP %s)" % code
            else:
                state = "🟡 Unknown (HTTP %s)" % code
        except requests.RequestException as exc:
            state = "🟡 Unknown (network / host restriction)"
            log.info("Link check inconclusive for %s: %s", url, exc)
        rows.append(f"\n{label}: {state}")
    bot.send_message(chat_id, "\n".join(rows)[:4000], disable_web_page_preview=True)

@bot.message_handler(commands=["panel"])
def panel_command(message):
    if not is_admin_user(message.from_user): return bot.reply_to(message, "❌ Admin மட்டும்.")
    bot.reply_to(message, dashboard_text(), reply_markup=admin_panel_keyboard())

@bot.message_handler(commands=["backup"])
def backup_command(message):
    if not is_admin_user(message.from_user): return bot.reply_to(message, "❌ Admin மட்டும்.")
    send_backup(message.chat.id)

@bot.message_handler(commands=["restore"])
def restore_command(message):
    if not is_admin_user(message.from_user):
        return bot.reply_to(message, "❌ Admin மட்டும்.")
    status = bot.reply_to(
        message,
        "♻️ Backup Channel-ல் உள்ள கடைசி pinned backup-ஐ தேடி Restore செய்கிறேன்..."
    )
    try:
        # Restore the latest pinned manifest as-is. Do not create a new backup
        # before reading it, because that would replace the previous latest backup.
        restored = _restore_latest_pinned_auto_backup()
        if restored:
            bot.edit_message_text(
                "✅ Backup Channel-ல் இருந்த கடைசி Auto Backup வெற்றிகரமாக Restore செய்யப்பட்டது.\n"
                f"📦 Backup Channel: <code>{BACKUP_CHANNEL_ID}</code>",
                message.chat.id, status.message_id
            )
        else:
            bot.edit_message_text(
                "❌ Backup Channel-ல் செல்லுபடியாகும் pinned Auto Backup கிடைக்கவில்லை.\n"
                f"📦 Channel ID: <code>{BACKUP_CHANNEL_ID}</code>",
                message.chat.id, status.message_id
            )
    except Exception as exc:
        log.exception("Manual restore from latest Telegram auto-backup failed")
        bot.edit_message_text(
            "❌ Restore தோல்வியடைந்தது: " + esc(exc),
            message.chat.id, status.message_id
        )

@bot.message_handler(content_types=["document"])
def restore_document(message):
    if not message.from_user or message.from_user.id != ADMIN_ID or message.from_user.id not in WAITING_RESTORE: return
    try:
        doc = message.document
        if not (doc.file_name or "").lower().endswith(".json") or doc.file_size > 20 * 1024 * 1024:
            raise ValueError("20 MB-க்கு குறைவான JSON backup file மட்டும்.")
        info = bot.get_file(doc.file_id); raw = bot.download_file(info.file_path)
        data = json.loads(raw.decode("utf-8"))
        if data.get("format") != "mycinispot-backup-v1": raise ValueError("Backup format பொருந்தவில்லை.")
        if not isinstance(data.get("pending"), dict) or not isinstance(data.get("published"), dict): raise ValueError("Backup data invalid.")
        # Create a safety copy of current data before replacing it.
        send_backup(message.chat.id)
        global PENDING, PUBLISHED, TARGETS, STICKER_FILE_ID, USER_REGISTRY, BLOCKED_USERS, SAVED_CUSTOM_BUTTONS, DIRECT_FILES_BOT_USERNAME
        PENDING = data["pending"]; PUBLISHED = data["published"]
        TARGETS = list(dict.fromkeys(str(x) for x in data.get("targets", [])))
        STICKER_FILE_ID = data.get("sticker_file_id", "")
        USER_REGISTRY = data.get("user_registry", {}) if isinstance(data.get("user_registry", {}), dict) else {}
        BLOCKED_USERS = set(str(x) for x in data.get("blocked_users", []))
        SAVED_CUSTOM_BUTTONS = [x for x in data.get("saved_custom_buttons", []) if isinstance(x, dict)]
        DIRECT_FILES_BOT_USERNAME = re.sub(r"^@", "", str(data.get("direct_files_bot_username", "") or "").strip())
        if isinstance(data.get("poster_cache"), dict): POSTER_FILE_CACHE.update(data["poster_cache"])
        save_config(); save_pending(); WAITING_RESTORE.discard(message.from_user.id)
        bot.reply_to(message, f"✅ Backup restored.\nPending: {len(PENDING)} | Published: {len(PUBLISHED)} | Targets: {len(TARGETS)}")
    except Exception as exc:
        bot.reply_to(message, "❌ Restore failed: " + esc(exc))

@bot.message_handler(commands=["checklinks"])
def checklinks_command(message):
    if not is_admin_user(message.from_user): return bot.reply_to(message, "❌ Admin மட்டும்.")
    args = (message.text or "").split()
    if len(args) < 2: return bot.reply_to(message, "பயன்பாடு: /checklinks POST_ID ( /pendingids மூலம் ID பார்க்கலாம் )")
    pid = args[1]; post = PENDING.get(pid) or PUBLISHED.get(pid, {}).get("post")
    if not post: return bot.reply_to(message, "Post ID கிடைக்கவில்லை.")
    bot.reply_to(message, "🔍 Link check தொடங்குகிறது...")
    threading.Thread(target=check_post_links, args=(message.chat.id, pid, copy.deepcopy(post)), daemon=True).start()

@bot.message_handler(commands=["users"])
def users_command(message):
    if not is_admin_user(message.from_user): return bot.reply_to(message, "❌ Admin மட்டும்.")
    rows = ["👥 <b>REGISTERED BOT USERS</b>"]
    for uid, u in list(USER_REGISTRY.items())[-50:]:
        rows.append(f"\n{esc(u.get('first_name') or 'User')} (@{esc(u.get('username') or '-')})\nID: <code>{esc(uid)}</code> {'🚫 BLOCKED' if uid in BLOCKED_USERS else '🟢 Active'}")
    bot.reply_to(message, "\n".join(rows)[:4000] or "Users இல்லை.")

@bot.message_handler(commands=["blockuser", "unblockuser"])
def user_block_command(message):
    if not is_admin_user(message.from_user): return bot.reply_to(message, "❌ Admin மட்டும்.")
    args = (message.text or "").split()
    if len(args) != 2 or not args[1].lstrip("-").isdigit(): return bot.reply_to(message, "பயன்பாடு: /blockuser USER_ID அல்லது /unblockuser USER_ID")
    uid = str(args[1])
    if message.text.startswith("/blockuser"):
        BLOCKED_USERS.add(uid); result = "🚫 User blocked."
    else:
        BLOCKED_USERS.discard(uid); result = "🟢 User unblocked."
    save_config(); bot.reply_to(message, result)

if __name__ == "__main__":
    # Telegram's pinned full backup is the recovery source of truth on every
    # process start/redeploy. Restore BEFORE loading local files or starting
    # schedulers, so the 7 PM delete / 11 PM repost worker never sees empty or
    # stale dictionaries during startup.
    try:
        log.info("Restoring latest pinned Telegram backup before loading local state")
        if not _restore_latest_pinned_auto_backup():
            log.warning("No valid pinned backup found; falling back to local database")
    except Exception:
        log.exception("Startup restore failed; falling back to local database")
    load_config()
    load_pending()
    start_auto_backup_worker()
    threading.Thread(target=run_bot, daemon=True).start()
    start_schedule_worker()
    start_health_monitor()
    start_daily_report_worker()
    # Daily release report is manual: admin sends /today to create a pending draft.
    log.info("My Cini Spot Preview Bot starting...")
    app.run(host="0.0.0.0", port=PORT)
