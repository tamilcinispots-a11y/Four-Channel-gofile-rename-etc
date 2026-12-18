# Filename Cleaner & Cloud Link Organizer Bot

A standalone Telegram bot that cleans movie/web-series filenames and collects cloud links from forwarded Telegram messages.

## Features
- Clean noisy filenames while preserving title, year, season/episode, quality, codecs, language tags, size and extension.
- Collect URLs from forwarded messages.
- Group similar titles and sort quality links: 480p → 720p → 1080p.
- Skip duplicate URLs.
- `/done` shows the collected items.
- `Copy Links` sends only URLs, one per line.
- `/links` sends all URLs; `/clear` clears the current collection.

## Deploy
1. Create a Telegram bot with **@BotFather** and copy its token.
2. Upload this project to your hosting provider.
3. Set environment variable `BOT_TOKEN` to the token.
4. Install dependencies with `pip install -r requirements.txt`.
5. Run `python bot.py`.

## Use
- Send a filename/text to get a cleaned filename.
- Forward link-containing messages from your friend's channel to the bot one by one.
- Send `/done` after forwarding is complete.
- Press **Copy Links** to receive a plain-text URL-only list. Telegram bots cannot directly write to a user's clipboard, so long-press the returned message and choose Copy.

## Important limitations
- Collection is kept in memory and is cleared if the process restarts or the host sleeps/redeploys.
- The bot can only read messages that you send or forward to it. It cannot read a private channel by itself.
- Similar-title grouping is heuristic; unusual release naming may need manual correction.
