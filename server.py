#!/usr/bin/env python3
"""
Xiaozhi ESP32-S3 GOAT / Lu Li Cloud Music & Radio Server.

Features:
- Multi-source search: Personal uploaded songs -> YouTube (yt-dlp IPv4 + Invidious/Piped fallback)
  -> SoundCloud (auto-skips 30s Go+ previews) -> Live VOV Radio & Lofi.
- Background ffmpeg transcoding into mono 24kHz 60ms Ogg Opus (~40kbps) with on-disk cache
  and full HTTP Range (206 Partial Content) resume so ESP32-S3 never cuts off mid-song.
- Built-in web UI for testing tracks, radio stations, and uploading personal audio files.
"""

import argparse
import asyncio
import base64
from collections import deque
import html
import json
import os
import random
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Optional

DEFAULT_PORT = int(os.environ.get("PORT", "8080"))
TRACK_CACHE_TTL_SEC = 3600  # 60 minutes
MAX_CACHE_ITEMS = 48
MAX_DISK_CACHE_BYTES = 45 * 1024 * 1024  # 45 MB LRU cache in /tmp
OGG_CACHE_DIR = Path(tempfile.gettempdir()) / "luli_ogg_cache"
SONGS_DIR = Path(__file__).with_name("songs")
_COOKIES_FILE_PATH: Optional[str] = None

INVIDIOUS_INSTANCES = [
    "https://inv.nadeko.net",
    "https://invidious.nerdvpn.de",
    "https://yewtu.be",
]

PIPED_INSTANCES = [
    "https://pipedapi.kavin.rocks",
    "https://api.piped.private.coffee",
]

RADIO_STATIONS: dict[str, dict[str, str]] = {
    "vov1": {
        "title": "Đài VOV1 - Thời sự",
        "url": "https://str.vov.gov.vn/vovlive/vov1vov5Vietnamese.sdp_aac/playlist.m3u8",
    },
    "vov2": {
        "title": "Đài VOV2 - Văn hóa & Đời sống",
        "url": "https://str.vov.gov.vn/vovlive/vov2.sdp_aac/playlist.m3u8",
    },
    "vov3": {
        "title": "Đài VOV3 - Âm nhạc & Giải trí",
        "url": "https://str.vov.gov.vn/vovlive/vov3.sdp_aac/playlist.m3u8",
    },
    "vovgt": {
        "title": "Đài VOV Giao thông Hà Nội",
        "url": "http://media.kythuatvov.vn:1936/live/VOVGTHN.sdp/playlist.m3u8",
    },
    "vovgt_hcm": {
        "title": "Đài VOV Giao thông TP.HCM",
        "url": "https://str.vov.gov.vn/vovlive/vovgtHCM.sdp_aac/playlist.m3u8",
    },
    "lofi": {
        "title": "Nhạc Lofi Chill 24/7",
        "yt_query": "lofi hip hop beats to relax study",
    },
}

RADIO_ALIASES: dict[str, str] = {
    "1": "vov1",
    "vov 1": "vov1",
    "thoi su": "vov1",
    "thời sự": "vov1",
    "2": "vov2",
    "vov 2": "vov2",
    "van hoa": "vov2",
    "văn hóa": "vov2",
    "3": "vov3",
    "vov 3": "vov3",
    "am nhac": "vov3",
    "âm nhạc": "vov3",
    "gt": "vovgt",
    "giao thong": "vovgt",
    "giao thông": "vovgt",
    "vov giao thong": "vovgt",
    "vov giao thông": "vovgt",
    "vovgt hn": "vovgt",
    "vovgt hcm": "vovgt_hcm",
    "giao thong hcm": "vovgt_hcm",
    "giao thông hcm": "vovgt_hcm",
    "chill": "lofi",
    "lofi chill": "lofi",
}


def normalize_text(text: str) -> str:
    text = unicodedata.normalize("NFD", text.lower())
    text = "".join(ch for ch in text if unicodedata.category(ch) != "Mn")
    text = text.replace("đ", "d")
    text = re.sub(r"[^a-z0-9]+", " ", text).strip()
    return text


class TranscodeJob:
    """Runs ffmpeg once per track, writing Ogg Opus to disk so multiple/resumed readers can seek."""

    def __init__(self, token: str, title: str, source_url: str,
                 http_headers: Optional[dict[str, str]] = None,
                 is_live: bool = False, duration: int = 0,
                 source_name: str = "online") -> None:
        self.token = token
        self.title = title
        self.source_url = source_url
        self.http_headers = http_headers or {}
        self.is_live = is_live
        self.duration = duration
        self.source_name = source_name
        self.created_at = time.time()

        OGG_CACHE_DIR.mkdir(parents=True, exist_ok=True)
        self.final_path = OGG_CACHE_DIR / f"{token}.ogg"
        self.part_path = OGG_CACHE_DIR / f"{token}.ogg.part"

        self.cond = threading.Condition()
        self.started = False
        self.done = False
        self.error: Optional[str] = None
        self.bytes_written = 0

    def ensure_started(self, ffmpeg_path: str) -> None:
        with self.cond:
            if self.started or self.done:
                return
            self.started = True
        thread = threading.Thread(target=self._run, args=(ffmpeg_path,), daemon=True)
        thread.start()

    def _run(self, ffmpeg_path: str) -> None:
        vf = ""
        if self.source_name == "google_vi_female":
            vf = "asetrate=24000*1.06,aresample=24000,atempo=1.05,highpass=f=120,equalizer=f=3000:t=q:w=1.4:g=2.5"
        elif self.source_name == "google_vi_male":
            vf = "asetrate=24000*0.86,aresample=24000,atempo=1.18,highpass=f=100,equalizer=f=2200:t=q:w=1.4:g=2.5"
        cmd = build_ffmpeg_command(
            ffmpeg_path,
            self.source_url,
            self.http_headers,
            is_live=self.is_live,
            voice_filter=vf,
        )
        print(f"[TRANSCODE] Bắt đầu ({self.source_name}): {self.title}", flush=True)
        proc = None
        try:
            proc = subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                bufsize=0,
            )
            assert proc.stdout is not None
            with open(self.part_path, "wb") as out_f:
                while True:
                    chunk = proc.stdout.read(4096)
                    if not chunk:
                        break
                    out_f.write(chunk)
                    out_f.flush()
                    with self.cond:
                        self.bytes_written += len(chunk)
                        self.cond.notify_all()
            ret = proc.wait(timeout=10)
            err_text = ""
            if proc.stderr:
                err_text = proc.stderr.read().decode("utf-8", errors="replace").strip()
            if self.bytes_written > 0:
                try:
                    os.replace(self.part_path, self.final_path)
                except OSError:
                    pass
                print(
                    f"[TRANSCODE] Hoàn tất: {self.title} ({self.bytes_written / 1024:.1f} KB, rc={ret})",
                    flush=True,
                )
            else:
                self.error = err_text or f"ffmpeg thoát mã lỗi {ret}"
                print(f"[FFMPEG] Lỗi: {self.error}", file=sys.stderr, flush=True)
        except Exception as exc:
            with self.cond:
                self.error = str(exc)
            print(f"[FFMPEG] Ngoại lệ: {exc}", file=sys.stderr, flush=True)
        finally:
            if proc is not None:
                if proc.poll() is None:
                    proc.terminate()
                if proc.stdout:
                    proc.stdout.close()
                if proc.stderr:
                    proc.stderr.close()
            with self.cond:
                self.done = True
                self.cond.notify_all()
            prune_disk_cache()

    def current_file_path(self) -> Path:
        if self.final_path.is_file():
            return self.final_path
        return self.part_path


def prune_disk_cache() -> None:
    if not OGG_CACHE_DIR.is_dir():
        return
    try:
        files = [
            p for p in OGG_CACHE_DIR.iterdir()
            if p.is_file() and p.suffix == ".ogg"
        ]
        files.sort(key=lambda p: p.stat().st_mtime)
        total = sum(p.stat().st_size for p in files)
        while total > MAX_DISK_CACHE_BYTES and len(files) > 2:
            victim = files.pop(0)
            size = victim.stat().st_size
            try:
                victim.unlink(missing_ok=True)
                total -= size
            except OSError:
                break
    except OSError:
        pass


class TrackCache:
    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._items: dict[str, TranscodeJob] = {}
        self._query_index: dict[str, str] = {}

    def put(self, title: str, source_url: str, http_headers: Optional[dict[str, str]] = None,
            is_live: bool = False, duration: int = 0, source_name: str = "online",
            cache_key: Optional[str] = None) -> TranscodeJob:
        token = secrets.token_hex(8)
        job = TranscodeJob(
            token=token,
            title=title,
            source_url=source_url,
            http_headers=http_headers,
            is_live=is_live,
            duration=duration,
            source_name=source_name,
        )
        now = time.time()
        with self._lock:
            self._prune_locked(now)
            self._items[token] = job
            if cache_key and not is_live:
                self._query_index[cache_key] = token
        return job

    def get(self, token: str) -> Optional[TranscodeJob]:
        now = time.time()
        with self._lock:
            self._prune_locked(now)
            return self._items.get(token)

    def get_by_query(self, cache_key: str) -> Optional[TranscodeJob]:
        now = time.time()
        with self._lock:
            self._prune_locked(now)
            token = self._query_index.get(cache_key)
            if not token:
                return None
            job = self._items.get(token)
            if job and job.error is None:
                return job
            return None

    def _prune_locked(self, now: float) -> None:
        expired = [k for k, v in self._items.items() if now - v.created_at > TRACK_CACHE_TTL_SEC]
        for k in expired:
            job = self._items.pop(k, None)
            if job:
                job.final_path.unlink(missing_ok=True)
                job.part_path.unlink(missing_ok=True)
        while len(self._items) >= MAX_CACHE_ITEMS:
            oldest_key = min(self._items, key=lambda k: self._items[k].created_at)
            job = self._items.pop(oldest_key, None)
            if job:
                job.final_path.unlink(missing_ok=True)
                job.part_path.unlink(missing_ok=True)
        stale_q = [q for q, tok in self._query_index.items() if tok not in self._items]
        for q in stale_q:
            del self._query_index[q]


TRACK_CACHE = TrackCache()


def load_custom_stations() -> None:
    stations_file = Path(__file__).with_name("stations.json")
    if not stations_file.is_file():
        return
    try:
        custom = json.loads(stations_file.read_text(encoding="utf-8"))
        if isinstance(custom, dict):
            for key, info in custom.items():
                if isinstance(info, dict) and ("url" in info or "yt_query" in info):
                    RADIO_STATIONS[key.strip().lower()] = {
                        "title": str(info.get("title", key)),
                        **({} if "url" not in info else {"url": str(info["url"])}),
                        **({} if "yt_query" not in info else {"yt_query": str(info["yt_query"])}),
                    }
    except Exception as exc:
        print(f"[WARN] Không đọc được stations.json: {exc}", file=sys.stderr)


def find_ffmpeg() -> Optional[str]:
    return shutil.which("ffmpeg")


def has_yt_dlp() -> bool:
    try:
        import yt_dlp  # noqa: F401
        return True
    except ImportError:
        return shutil.which("yt-dlp") is not None


def get_lan_ip() -> str:
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
            sock.connect(("8.8.8.8", 80))
            return sock.getsockname()[0]
    except OSError:
        return "127.0.0.1"


def normalize_station_id(raw: str) -> str:
    key = " ".join(raw.strip().lower().split())
    if key in RADIO_STATIONS:
        return key
    if key in RADIO_ALIASES:
        return RADIO_ALIASES[key]
    for alias, target in RADIO_ALIASES.items():
        if alias in key:
            return target
    return key


def get_cookies_file() -> Optional[str]:
    global _COOKIES_FILE_PATH
    if _COOKIES_FILE_PATH and Path(_COOKIES_FILE_PATH).is_file():
        return _COOKIES_FILE_PATH

    local_cookies = Path(__file__).with_name("cookies.txt")
    if local_cookies.is_file():
        _COOKIES_FILE_PATH = str(local_cookies)
        return _COOKIES_FILE_PATH

    b64_data = os.environ.get("YTDLP_COOKIES_B64", "").strip()
    if b64_data:
        try:
            decoded = base64.b64decode(b64_data)
            tmp_path = Path(tempfile.gettempdir()) / "xiaozhi_yt_cookies.txt"
            tmp_path.write_bytes(decoded)
            _COOKIES_FILE_PATH = str(tmp_path)
            return _COOKIES_FILE_PATH
        except Exception as exc:
            print(f"[WARN] Không giải mã được YTDLP_COOKIES_B64: {exc}", file=sys.stderr)
    return None


def list_local_songs() -> list[dict[str, str]]:
    if not SONGS_DIR.is_dir():
        return []
    supported = {".mp3", ".ogg", ".opus", ".m4a", ".wav", ".flac", ".webm"}
    songs = []
    for p in sorted(SONGS_DIR.iterdir()):
        if p.is_file() and p.suffix.lower() in supported:
            songs.append({"name": p.stem, "filename": p.name, "path": str(p)})
    return songs


def find_local_song(query: str) -> Optional[dict[str, Any]]:
    q_norm = normalize_text(query)
    if not q_norm:
        return None
    q_words = set(q_norm.split())
    best: Optional[tuple[float, dict[str, str]]] = None
    for song in list_local_songs():
        s_norm = normalize_text(song["name"])
        if not s_norm:
            continue
        if q_norm in s_norm or s_norm in q_norm:
            score = 1.0
        else:
            s_words = set(s_norm.split())
            overlap = len(q_words & s_words)
            score = overlap / max(len(q_words), 1)
        if score >= 0.7 and (best is None or score > best[0]):
            best = (score, song)
    if best is None:
        return None
    song = best[1]
    return {
        "title": song["name"],
        "source_url": song["path"],
        "http_headers": {},
        "is_live": False,
        "duration": 0,
        "source_name": "cloud_library",
    }


def _http_get_json(url: str, timeout: float = 5.0) -> Any:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "Mozilla/5.0 (compatible; XiaoZhiMusic/2.0)"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8", errors="replace"))


def _search_youtube_via_invidious(query: str) -> Optional[dict[str, Any]]:
    encoded = urllib.parse.quote(query)
    for base in INVIDIOUS_INSTANCES:
        try:
            results = _http_get_json(f"{base}/api/v1/search?q={encoded}&type=video", timeout=4.5)
            if not isinstance(results, list):
                continue
            video_id = None
            title = query
            duration = 0
            for item in results[:5]:
                if not isinstance(item, dict) or not item.get("videoId"):
                    continue
                dur = int(item.get("lengthSeconds") or 0)
                if dur > 1200 or dur < 30:
                    continue
                video_id = item["videoId"]
                title = str(item.get("title") or query).strip()
                duration = dur
                break
            if not video_id:
                continue
            video = _http_get_json(f"{base}/api/v1/videos/{video_id}", timeout=5.0)
            formats = video.get("adaptiveFormats") or []
            audio_fmts = [
                f for f in formats
                if isinstance(f, dict) and str(f.get("type", "")).startswith("audio/") and f.get("url")
            ]
            if not audio_fmts:
                continue
            audio_fmts.sort(key=lambda f: int(f.get("bitrate") or 0), reverse=True)
            chosen_url = str(audio_fmts[0]["url"])
            return {
                "title": title,
                "source_url": chosen_url,
                "http_headers": {"User-Agent": "Mozilla/5.0"},
                "is_live": False,
                "duration": duration,
                "source_name": "youtube_invidious",
            }
        except Exception as exc:
            print(f"[WARN] Invidious {base} thất bại: {exc}", file=sys.stderr, flush=True)
    return None


def _search_youtube_via_piped(query: str) -> Optional[dict[str, Any]]:
    encoded = urllib.parse.quote(query)
    for base in PIPED_INSTANCES:
        try:
            data = _http_get_json(f"{base}/search?q={encoded}&filter=music_songs", timeout=4.5)
            items = data.get("items") if isinstance(data, dict) else []
            if not items:
                data = _http_get_json(f"{base}/search?q={encoded}&filter=videos", timeout=4.5)
                items = data.get("items") if isinstance(data, dict) else []
            video_id = None
            title = query
            duration = 0
            for item in items[:5]:
                if not isinstance(item, dict):
                    continue
                url_part = str(item.get("url") or "")
                m = re.search(r"v=([A-Za-z0-9_-]{11})", url_part)
                if not m:
                    continue
                dur = int(item.get("duration") or 0)
                if dur > 1200 or (0 < dur < 30):
                    continue
                video_id = m.group(1)
                title = str(item.get("title") or query).strip()
                duration = dur
                break
            if not video_id:
                continue
            streams_data = _http_get_json(f"{base}/streams/{video_id}", timeout=5.0)
            audio_streams = streams_data.get("audioStreams") or []
            audio_streams = [s for s in audio_streams if isinstance(s, dict) and s.get("url")]
            if not audio_streams:
                continue
            audio_streams.sort(key=lambda s: int(s.get("bitrate") or 0), reverse=True)
            return {
                "title": title,
                "source_url": str(audio_streams[0]["url"]),
                "http_headers": {"User-Agent": "Mozilla/5.0"},
                "is_live": False,
                "duration": duration,
                "source_name": "youtube_piped",
            }
        except Exception as exc:
            print(f"[WARN] Piped {base} thất bại: {exc}", file=sys.stderr, flush=True)
    return None


def _search_youtube_mirrors_parallel(query: str) -> Optional[dict[str, Any]]:
    """Query Invidious/Piped mirrors in parallel with tight timeouts so fallback adds <=3s."""
    encoded = urllib.parse.quote(query)

    def try_invidious(base: str) -> Optional[dict[str, Any]]:
        results = _http_get_json(f"{base}/api/v1/search?q={encoded}&type=video", timeout=2.5)
        if not isinstance(results, list):
            return None
        for item in results[:5]:
            if not isinstance(item, dict) or not item.get("videoId"):
                continue
            dur = int(item.get("lengthSeconds") or 0)
            if dur > 1200 or dur < 30:
                continue
            video = _http_get_json(f"{base}/api/v1/videos/{item['videoId']}", timeout=2.5)
            formats = video.get("adaptiveFormats") or []
            audio_fmts = [
                f for f in formats
                if isinstance(f, dict) and str(f.get("type", "")).startswith("audio/") and f.get("url")
            ]
            if not audio_fmts:
                continue
            audio_fmts.sort(key=lambda f: int(f.get("bitrate") or 0), reverse=True)
            return {
                "title": str(item.get("title") or query).strip(),
                "source_url": str(audio_fmts[0]["url"]),
                "http_headers": {"User-Agent": "Mozilla/5.0"},
                "is_live": False,
                "duration": dur,
                "source_name": "youtube_invidious",
            }
        return None

    def try_piped(base: str) -> Optional[dict[str, Any]]:
        data = _http_get_json(f"{base}/search?q={encoded}&filter=music_songs", timeout=2.5)
        items = data.get("items") if isinstance(data, dict) else []
        for item in items[:5]:
            if not isinstance(item, dict):
                continue
            m = re.search(r"v=([A-Za-z0-9_-]{11})", str(item.get("url") or ""))
            if not m:
                continue
            dur = int(item.get("duration") or 0)
            if dur > 1200 or (0 < dur < 30):
                continue
            streams_data = _http_get_json(f"{base}/streams/{m.group(1)}", timeout=2.5)
            audio_streams = [
                s for s in (streams_data.get("audioStreams") or [])
                if isinstance(s, dict) and s.get("url")
            ]
            if not audio_streams:
                continue
            audio_streams.sort(key=lambda s: int(s.get("bitrate") or 0), reverse=True)
            return {
                "title": str(item.get("title") or query).strip(),
                "source_url": str(audio_streams[0]["url"]),
                "http_headers": {"User-Agent": "Mozilla/5.0"},
                "is_live": False,
                "duration": dur,
                "source_name": "youtube_piped",
            }
        return None

    pool = ThreadPoolExecutor(max_workers=len(INVIDIOUS_INSTANCES) + len(PIPED_INSTANCES))
    futures = [pool.submit(try_invidious, b) for b in INVIDIOUS_INSTANCES] + [
        pool.submit(try_piped, b) for b in PIPED_INSTANCES
    ]
    try:
        for fut in as_completed(futures, timeout=3.5):
            try:
                res = fut.result()
                if res is not None:
                    return res
            except Exception:
                continue
    except Exception:
        pass
    finally:
        pool.shutdown(wait=False, cancel_futures=True)
    return None


def _run_yt_dlp_search(search_target: str, allow_live: bool,
                       source_name: str = "yt_dlp") -> Optional[dict[str, Any]]:
    import yt_dlp

    ydl_opts: dict[str, Any] = {
        "format": "bestaudio[ext=webm]/bestaudio[ext=m4a]/bestaudio/best",
        "noplaylist": True,
        "quiet": True,
        "no_warnings": True,
        "extract_flat": False,
        "cachedir": False,
        "retries": 0,
        "extractor_retries": 0,
        "source_address": "0.0.0.0",  # Force IPv4 on cloud hosts
        "socket_timeout": 6,
        "extractor_args": {
            "youtube": {
                "player_client": ["android_vr", "tv"],
            }
        },
    }
    cookies_file = get_cookies_file()
    if cookies_file:
        ydl_opts["cookiefile"] = cookies_file

    with yt_dlp.YoutubeDL(ydl_opts) as ydl:
        info = ydl.extract_info(search_target, download=False)

    entries: list[dict[str, Any]] = []
    if isinstance(info, dict) and "entries" in info and info["entries"]:
        entries = [e for e in info["entries"] if isinstance(e, dict)]
    elif isinstance(info, dict):
        entries = [info]

    if not entries:
        return None

    # Pass 1: prefer full-length non-preview tracks (>= 60s, <= 20min)
    chosen: Optional[dict[str, Any]] = None
    for entry in entries:
        is_live = bool(entry.get("is_live"))
        duration = int(entry.get("duration") or 0)
        url = str(entry.get("url") or "")
        if not url:
            continue
        if not allow_live and is_live:
            continue
        if not allow_live and duration > 1200:
            continue
        if not allow_live and 0 < duration < 60:
            continue  # Skip 30-second SoundCloud Go+ previews!
        if "/preview/" in url:
            continue
        chosen = entry
        break

    # Pass 2: fallback to any playable entry if all results are short
    if chosen is None:
        chosen = next((e for e in entries if e.get("url")), None)
    if chosen is None:
        return None

    title = str(chosen.get("title") or search_target).strip()
    stream_url = str(chosen["url"])
    headers = chosen.get("http_headers") if isinstance(chosen.get("http_headers"), dict) else {}
    return {
        "title": title,
        "source_url": stream_url,
        "http_headers": {str(k): str(v) for k, v in headers.items()},
        "is_live": bool(chosen.get("is_live")),
        "duration": int(chosen.get("duration") or 0),
        "source_name": source_name,
    }


def _fast_sc_search(query: str, allow_live: bool = False) -> Optional[dict[str, Any]]:
    """2-step ultra-fast SoundCloud search: flat listing (~0.5s) -> extract only 1 full track (~1.5s)."""
    import yt_dlp

    flat_opts: dict[str, Any] = {
        "quiet": True,
        "no_warnings": True,
        "extract_flat": "in_playlist",
        "cachedir": False,
        "retries": 0,
        "extractor_retries": 0,
        "source_address": "0.0.0.0",
        "socket_timeout": 6,
    }
    with yt_dlp.YoutubeDL(flat_opts) as ydl:
        info = ydl.extract_info(f"scsearch6:{query}", download=False)

    entries = (info.get("entries") or []) if isinstance(info, dict) else []
    candidates: list[str] = []
    fallback_urls: list[str] = []
    for e in entries:
        if not isinstance(e, dict):
            continue
        url = str(e.get("url") or e.get("webpage_url") or "")
        if not url:
            continue
        dur = int(e.get("duration") or 0)
        if not allow_live and dur > 1200:
            continue
        if dur >= 60:
            candidates.append(url)
        else:
            fallback_urls.append(url)

    for target_url in (candidates[:2] + fallback_urls[:1]):
        try:
            res = _run_yt_dlp_search(target_url, allow_live=allow_live, source_name="soundcloud")
            if res is not None and "/preview/" not in res["source_url"]:
                return res
        except Exception:
            continue
    return None


def extract_track(query: str, allow_live: bool = False,
                  prefer_source: str = "auto") -> dict[str, Any]:
    """Ultra-fast cloud search: Personal library -> 2-step SoundCloud (~2s) -> YouTube fallback."""
    if not allow_live and not query.startswith(("http://", "https://")) and prefer_source != "youtube":
        local_match = find_local_song(query)
        if local_match is not None:
            return local_match

    if query.startswith(("http://", "https://")):
        res = _run_yt_dlp_search(query, allow_live=allow_live, source_name="direct_url")
        if res:
            return res
        raise ValueError(f"Không trích xuất được link: {query}")

    last_error: Optional[Exception] = None

    # 1. If cookies are configured on cloud host, YouTube direct works fast; otherwise skip slow blocked YouTube first
    if get_cookies_file() is not None:
        try:
            res = _run_yt_dlp_search(f"ytsearch1:{query}", allow_live=allow_live, source_name="youtube")
            if res is not None:
                return res
        except Exception as exc:
            last_error = exc
            print(f"[WARN] YouTube yt-dlp thất bại cho '{query}': {exc}", file=sys.stderr, flush=True)

    # 2. Ultra-fast 2-step SoundCloud search (~2-3s even on 0.1 CPU Render Free Tier, never IP-blocked!)
    try:
        res = _fast_sc_search(query, allow_live=allow_live)
        if res is not None:
            return res
    except Exception as exc:
        last_error = exc
        print(f"[WARN] SoundCloud fast search thất bại cho '{query}': {exc}", file=sys.stderr, flush=True)

    # 3. Fallback to YouTube mirrors & yt-dlp only if SoundCloud found nothing
    if not allow_live:
        res = _search_youtube_mirrors_parallel(query)
        if res is not None:
            return res
    try:
        res = _run_yt_dlp_search(f"ytsearch1:{query}", allow_live=allow_live, source_name="youtube")
        if res is not None:
            return res
    except Exception as exc:
        last_error = exc

    if last_error is not None:
        raise ValueError(f"Không tìm được bài hát '{query}': {last_error}") from last_error
    raise ValueError(f"Không tìm thấy bài hát phù hợp với: {query}")


def build_ffmpeg_command(ffmpeg_path: str, source_url: str,
                         http_headers: Optional[dict[str, str]] = None,
                         is_live: bool = False,
                         voice_filter: str = "") -> list[str]:
    cmd = [ffmpeg_path, "-nostdin", "-loglevel", "error"]
    if source_url.startswith(("http://", "https://")):
        cmd += ["-reconnect", "1", "-reconnect_streamed", "1", "-reconnect_delay_max", "5"]
        if http_headers:
            header_lines = "".join(f"{k}: {v}\r\n" for k, v in http_headers.items())
            if header_lines:
                cmd += ["-headers", header_lines]
    if is_live:
        cmd += ["-fflags", "+nobuffer"]

    # Exact format expected by XiaoZhi ESP32-S3 OggDemuxer + AudioService:
    # Mono (1 ch), 24000 Hz, Opus 60ms frames (~40kbps = ~5 KB/s for ultra-smooth Wi-Fi).
    cmd += ["-i", source_url, "-vn"]
    if voice_filter:
        cmd += ["-af", voice_filter]
    cmd += [
        "-ac", "1",
        "-ar", "24000",
        "-c:a", "libopus",
        "-b:a", "40k",
        "-vbr", "on",
        "-frame_duration", "60",
        "-application", "audio",
        "-flush_packets", "1",
        "-f", "ogg",
        "pipe:1",
    ]
    return cmd


class MusicRequestHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt: str, *args: Any) -> None:
        timestamp = time.strftime("%H:%M:%S")
        print(f"[{timestamp}] {self.client_address[0]} - {fmt % args}", flush=True)

    def _send_json(self, status: int, payload: dict[str, Any]) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(raw)

    def _send_html(self, body: str) -> None:
        raw = body.encode("utf-8")
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Connection", "close")
        self.end_headers()
        self.wfile.write(raw)

    def _parse_range_start(self) -> int:
        range_hdr = (self.headers.get("Range") or "").strip()
        if not range_hdr:
            return 0
        m = re.match(r"bytes=(\d+)-", range_hdr, re.IGNORECASE)
        if not m:
            return 0
        return max(0, int(m.group(1)))

    def _stream_job(self, job: TranscodeJob, extra_headers: Optional[dict[str, str]] = None) -> None:
        ffmpeg_path = find_ffmpeg()
        if not ffmpeg_path:
            self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {
                "ok": False,
                "error": "Không tìm thấy ffmpeg trên máy chủ.",
            })
            return

        job.ensure_started(ffmpeg_path)
        start_offset = self._parse_range_start()

        # Wait until at least first bytes (or start_offset) are available, or job finishes
        deadline = time.time() + 25.0
        with job.cond:
            while not job.done and job.bytes_written <= start_offset and time.time() < deadline:
                job.cond.wait(timeout=1.0)
            if job.error and job.bytes_written <= start_offset:
                self._send_json(HTTPStatus.BAD_GATEWAY, {
                    "ok": False,
                    "error": job.error,
                })
                return
            is_complete = job.done and job.final_path.is_file()
            total_size = job.final_path.stat().st_size if is_complete else 0

        if is_complete and start_offset >= total_size:
            self.send_response(HTTPStatus.REQUESTED_RANGE_NOT_SATISFIABLE)
            self.send_header("Content-Range", f"bytes */{total_size}")
            self.send_header("Content-Length", "0")
            self.send_header("Connection", "close")
            self.end_headers()
            return

        try:
            if is_complete:
                remaining = total_size - start_offset
                if start_offset > 0:
                    self.send_response(HTTPStatus.PARTIAL_CONTENT)
                    self.send_header("Content-Range", f"bytes {start_offset}-{total_size - 1}/{total_size}")
                else:
                    self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "audio/ogg")
                self.send_header("Accept-Ranges", "bytes")
                self.send_header("Content-Length", str(remaining))
                self.send_header("Cache-Control", "no-store")
                self.send_header("X-Accel-Buffering", "no")
                if extra_headers:
                    for hk, hv in extra_headers.items():
                        self.send_header(hk, hv)
                self.send_header("Connection", "close")
                self.end_headers()

                with open(job.final_path, "rb") as f:
                    f.seek(start_offset)
                    while True:
                        chunk = f.read(4096)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
                        self.wfile.flush()
                return

            # Progressive stream while ffmpeg is actively writing to disk cache
            if start_offset > 0:
                self.send_response(HTTPStatus.PARTIAL_CONTENT)
                self.send_header("Content-Range", f"bytes {start_offset}-*/*")
            else:
                self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "audio/ogg")
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Accel-Buffering", "no")
            if extra_headers:
                for hk, hv in extra_headers.items():
                    self.send_header(hk, hv)
            self.send_header("Connection", "close")
            self.end_headers()

            pos = start_offset
            while True:
                with job.cond:
                    while not job.done and job.bytes_written <= pos:
                        job.cond.wait(timeout=1.0)
                    available = job.bytes_written
                    done = job.done
                if pos < available:
                    file_path = job.current_file_path()
                    if file_path.is_file():
                        with open(file_path, "rb") as f:
                            f.seek(pos)
                            while True:
                                chunk = f.read(4096)
                                if not chunk:
                                    break
                                self.wfile.write(chunk)
                                self.wfile.flush()
                                pos += len(chunk)
                        continue
                if done:
                    break
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            print(f"[STREAM] Thiết bị tạm ngắt tại byte {start_offset}+: {job.title}", flush=True)

    def _stream_live_radio(self, source_url: str, title: str) -> None:
        ffmpeg_path = find_ffmpeg()
        if not ffmpeg_path:
            self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {
                "ok": False,
                "error": "Không tìm thấy ffmpeg trên máy chủ.",
            })
            return

        cmd = build_ffmpeg_command(ffmpeg_path, source_url, is_live=True)
        print(f"[RADIO] Bắt đầu phát: {title}", flush=True)
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )
        try:
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "audio/ogg")
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Accel-Buffering", "no")
            if extra_headers:
                for hk, hv in extra_headers.items():
                    self.send_header(hk, hv)
            self.send_header("Connection", "close")
            self.end_headers()

            assert proc.stdout is not None
            while True:
                chunk = proc.stdout.read(2048)
                if not chunk:
                    break
                self.wfile.write(chunk)
                self.wfile.flush()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            print(f"[RADIO] Thiết bị đã dừng: {title}", flush=True)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()
            if proc.stdout:
                proc.stdout.close()
            if proc.stderr:
                proc.stderr.close()

    def do_GET(self) -> None:
        parsed = urllib.parse.urlsplit(self.path)
        path = parsed.path
        params = urllib.parse.parse_qs(parsed.query)

        if path == "/":
            self._handle_home()
            return

        if path == "/health":
            self._send_json(HTTPStatus.OK, {
                "ok": True,
                "version": "5.5-tiktok-tactful",
                "ai_llm": bool((os.environ.get("GROQ_API_KEY") or os.environ.get("GEMINI_API_KEY") or "").strip()),
                "euler_key": bool((os.environ.get("EULER_API_KEY") or os.environ.get("SIGN_API_KEY") or "").strip()),
                "ffmpeg": find_ffmpeg() is not None,
                "yt_dlp": has_yt_dlp(),
                "tiktok_live": has_tiktok_live(),
                "edge_tts": has_edge_tts(),
                "stations": list(RADIO_STATIONS.keys()),
                "library_songs": len(list_local_songs()),
                "range_resume": True,
            })
            return

        if path == "/api/tiktok/stream":
            user = (params.get("user") or [""])[0].strip().lstrip("@")
            if not user:
                self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Thiếu tên tài khoản TikTok."})
                return
            filter_mode = (params.get("filter") or ["all"])[0].strip().lower()
            try:
                cooldown_min = max(0, min(30, int((params.get("cooldown") or ["1"])[0])))
            except ValueError:
                cooldown_min = 1
            style = (params.get("style") or ["funny"])[0].strip().lower()
            voice = (params.get("voice") or ["female"])[0].strip().lower()
            try:
                quiz_min = max(0, min(30, int((params.get("quiz") or ["5"])[0])))
            except ValueError:
                quiz_min = 5
            thanks = (params.get("thanks") or ["1"])[0].strip() in ("1", "true", "yes")
            intro = (params.get("intro") or [""])[0].strip()[:220]

            # Long-poll up to 5s so comments trigger INSTANTLY with zero 1.5s polling gap
            result = None
            wait_until = time.time() + 5.0
            while True:
                result = TIKTOK_MANAGER.poll_next(
                    username=user,
                    filter_mode=filter_mode,
                    cooldown_min=cooldown_min,
                    style=style,
                    voice=voice,
                    quiz_min=quiz_min,
                    thank_gifts=thanks,
                    intro=intro,
                )
                if result.get("has_item") and result.get("stream_url"):
                    break
                if time.time() >= wait_until:
                    break
                time.sleep(0.25)

            if not result or not result.get("has_item") or not result.get("stream_url"):
                self.send_response(HTTPStatus.NO_CONTENT)
                self.send_header("Connection", "close")
                self.end_headers()
                return

            token = str(result["stream_url"]).removeprefix("/stream/track/").strip("/")
            job = TRACK_CACHE.get(token)
            if not job:
                self.send_response(HTTPStatus.NO_CONTENT)
                self.send_header("Connection", "close")
                self.end_headers()
                return
            self._stream_job(job, extra_headers={"X-Spider-Cmd": str(result.get("spider_cmd", "R"))})
            return

        if path == "/api/tiktok/next":
            user = (params.get("user") or [""])[0].strip().lstrip("@")
            if not user:
                self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Thiếu tên tài khoản TikTok (user)."})
                return
            filter_mode = (params.get("filter") or ["all"])[0].strip().lower()
            try:
                cooldown_min = max(0, min(30, int((params.get("cooldown") or ["1"])[0])))
            except ValueError:
                cooldown_min = 1
            style = (params.get("style") or ["funny"])[0].strip().lower()
            voice = (params.get("voice") or ["female"])[0].strip().lower()
            try:
                quiz_min = max(0, min(30, int((params.get("quiz") or ["5"])[0])))
            except ValueError:
                quiz_min = 5
            thanks = (params.get("thanks") or ["1"])[0].strip() in ("1", "true", "yes")
            intro = (params.get("intro") or [""])[0].strip()[:220]

            result = TIKTOK_MANAGER.poll_next(
                username=user,
                filter_mode=filter_mode,
                cooldown_min=cooldown_min,
                style=style,
                voice=voice,
                quiz_min=quiz_min,
                thank_gifts=thanks,
                intro=intro,
            )
            self._send_json(HTTPStatus.OK, result)
            return

        if path == "/api/tiktok/test":
            nick = (params.get("nick") or ["Khán giả"])[0].strip()[:40]
            comment = (params.get("comment") or ["Robot có người yêu chưa?"])[0].strip()[:160]
            style = (params.get("style") or ["funny"])[0].strip().lower()
            voice = (params.get("voice") or ["female"])[0].strip().lower()
            intro = (params.get("intro") or [""])[0].strip()[:220]
            spoken = build_tiktok_spoken_reply(nick, comment, style=style, intro=intro)
            try:
                job = synthesize_tts_job(spoken, voice=voice, title=f"{nick}: {comment}")
                self._send_json(HTTPStatus.OK, {
                    "ok": True,
                    "has_item": True,
                    "nick": nick,
                    "comment": comment,
                    "spoken": spoken,
                    "tts_engine": job.source_name,
                    "stream_url": f"/stream/track/{job.token}",
                })
            except Exception as exc:
                self._send_json(HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
            return

        if path == "/api/resolve":
            query = (params.get("q") or [""])[0].strip()
            source = (params.get("source") or ["auto"])[0].strip().lower()
            if not query:
                self._send_json(HTTPStatus.BAD_REQUEST, {
                    "ok": False,
                    "error": "Thiếu từ khóa tìm kiếm (tham số q).",
                })
                return
            cache_key = f"{source}:{normalize_text(query)}"
            cached_job = TRACK_CACHE.get_by_query(cache_key)
            if cached_job is not None:
                self._send_json(HTTPStatus.OK, {
                    "ok": True,
                    "title": cached_job.title,
                    "duration": cached_job.duration,
                    "source": cached_job.source_name,
                    "cached": True,
                    "stream_url": f"/stream/track/{cached_job.token}",
                })
                return
            try:
                track = extract_track(query, allow_live=False, prefer_source=source)
                job = TRACK_CACHE.put(
                    title=track["title"],
                    source_url=track["source_url"],
                    http_headers=track["http_headers"],
                    is_live=track["is_live"],
                    duration=track["duration"],
                    source_name=track.get("source_name", "online"),
                    cache_key=cache_key,
                )
                # Pre-start ffmpeg immediately while ESP32 finishes speaking its confirmation!
                ffmpeg_path = find_ffmpeg()
                if ffmpeg_path:
                    job.ensure_started(ffmpeg_path)
                self._send_json(HTTPStatus.OK, {
                    "ok": True,
                    "title": job.title,
                    "duration": job.duration,
                    "source": job.source_name,
                    "cached": False,
                    "stream_url": f"/stream/track/{job.token}",
                })
            except Exception as exc:
                self._send_json(HTTPStatus.BAD_GATEWAY, {
                    "ok": False,
                    "error": str(exc),
                })
            return

        if path == "/api/radio":
            raw_station = (params.get("station") or ["vov3"])[0]
            station_id = normalize_station_id(raw_station)
            station = RADIO_STATIONS.get(station_id)
            if not station:
                self._send_json(HTTPStatus.NOT_FOUND, {
                    "ok": False,
                    "error": f"Không có kênh '{raw_station}'. Kênh hỗ trợ: {', '.join(RADIO_STATIONS)}",
                })
                return

            if "yt_query" in station and "url" not in station:
                try:
                    track = extract_track(station["yt_query"], allow_live=True)
                    job = TRACK_CACHE.put(
                        title=station["title"],
                        source_url=track["source_url"],
                        http_headers=track["http_headers"],
                        is_live=track["is_live"],
                        source_name=track.get("source_name", "lofi"),
                    )
                    ffmpeg_path = find_ffmpeg()
                    if ffmpeg_path:
                        job.ensure_started(ffmpeg_path)
                    self._send_json(HTTPStatus.OK, {
                        "ok": True,
                        "station": station_id,
                        "title": station["title"],
                        "stream_url": f"/stream/track/{job.token}",
                    })
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_GATEWAY, {"ok": False, "error": str(exc)})
                return

            self._send_json(HTTPStatus.OK, {
                "ok": True,
                "station": station_id,
                "title": station["title"],
                "stream_url": f"/stream/radio/{urllib.parse.quote(station_id)}",
            })
            return

        if path.startswith("/stream/track/"):
            token = path.removeprefix("/stream/track/").strip("/")
            job = TRACK_CACHE.get(token)
            if not job:
                self._send_json(HTTPStatus.NOT_FOUND, {
                    "ok": False,
                    "error": "Link bài hát đã hết hạn, vui lòng tìm lại.",
                })
                return
            self._stream_job(job)
            return

        if path.startswith("/stream/radio/"):
            station_id = urllib.parse.unquote(path.removeprefix("/stream/radio/").strip("/"))
            station = RADIO_STATIONS.get(station_id)
            if not station or "url" not in station:
                self._send_json(HTTPStatus.NOT_FOUND, {
                    "ok": False,
                    "error": f"Không tìm thấy kênh radio: {station_id}",
                })
                return
            self._stream_live_radio(source_url=station["url"], title=station["title"])
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "Not found"})

    def _handle_home(self) -> None:
        host_header = self.headers.get("Host", "").strip()
        proto = self.headers.get("X-Forwarded-Proto", "").strip()
        if host_header and not host_header.startswith(("localhost", "127.0.0.1")):
            scheme = proto if proto in ("http", "https") else "https"
            server_addr = f"{scheme}://{host_header}"
        else:
            lan_ip = get_lan_ip()
            port = self.server.server_port
            server_addr = f"http://{lan_ip}:{port}"
        ffmpeg_ok = "Sẵn sàng" if find_ffmpeg() else "Chưa cài ffmpeg!"
        ytdlp_ok = "Sẵn sàng" if has_yt_dlp() else "Chưa cài yt-dlp"
        station_buttons = "".join(
            f'<button onclick="playRadio(\'{html.escape(k)}\')">{html.escape(v["title"])}</button> '
            for k, v in RADIO_STATIONS.items()
        )
        page = f"""<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<title>GOAT / Lu Li Cloud Music Server</title>
<style>
  body {{ font-family: system-ui, sans-serif; max-width: 720px; margin: 32px auto; padding: 0 16px; line-height: 1.5; }}
  code {{ background: #f2f2f2; padding: 2px 6px; border-radius: 4px; }}
  .card {{ border: 1px solid #ddd; border-radius: 10px; padding: 16px; margin-bottom: 16px; }}
  input {{ width: 70%; padding: 8px; font-size: 15px; }}
  button {{ padding: 8px 14px; font-size: 14px; cursor: pointer; margin: 4px 2px; }}
  audio {{ width: 100%; margin-top: 12px; }}
</style>
</head>
<body>
  <h2>GOAT / Lu Li Cloud Music &amp; Radio Server (v2 - Cache &amp; Resume)</h2>
  <div class="card">
    <div><strong>Địa chỉ nhập vào ESP32:</strong> <code>{html.escape(server_addr)}</code></div>
    <div><strong>FFmpeg:</strong> {html.escape(ffmpeg_ok)} | <strong>yt-dlp:</strong> {html.escape(ytdlp_ok)} | <strong>HTTP Range Resume:</strong> Bật</div>
  </div>
  <div class="card">
    <h3>Thử tìm &amp; phát nhạc (YouTube / SoundCloud / VOV Radio)</h3>
    <input id="q" placeholder="VD: Lạc Trôi Sơn Tùng, Sóng Gió, Bolero..." />
    <button onclick="searchMusic()">Phát thử</button>
    <div style="margin-top:10px">{station_buttons}</div>
    <p id="status"></p>
    <audio id="player" controls></audio>
  </div>
<script>
async function playFromApi(url) {{
  const st = document.getElementById('status');
  const player = document.getElementById('player');
  st.textContent = 'Đang tìm bài hát...';
  try {{
    const res = await fetch(url);
    const data = await res.json();
    if (!res.ok || !data.ok) {{
      st.textContent = 'Lỗi: ' + (data.error || res.status);
      return;
    }}
    st.textContent = 'Đang phát (' + (data.source || 'online') + '): ' + data.title;
    player.src = data.stream_url;
    player.play();
  }} catch (e) {{
    st.textContent = 'Lỗi kết nối: ' + e;
  }}
}}
function searchMusic() {{
  const q = document.getElementById('q').value.trim();
  if (q) playFromApi('/api/resolve?q=' + encodeURIComponent(q));
}}
function playRadio(station) {{
  playFromApi('/api/radio?station=' + encodeURIComponent(station));
}}
</script>
</body>
</html>"""
        self._send_html(page)


# ==================== TIKTOK LIVE READER + HUMOROUS VIETNAMESE RESPONDER + EDGE-TTS ====================

def has_tiktok_live() -> bool:
    try:
        import TikTokLive  # noqa: F401
        return True
    except ImportError:
        return False


def has_edge_tts() -> bool:
    try:
        import edge_tts  # noqa: F401
        return True
    except ImportError:
        return False


TIKTOK_STORIES = [
    "Kể cả nhà nghe chuyện hôm qua mình đi tán một em loa Bluetooth cực xinh! Mình mạnh dạn bật ghép đôi, ai ngờ em ấy hiện thông báo Từ chối kết nối rồi chạy theo anh loa kéo năm trăm oát! Đau lòng quá cả nhà ơi, ai thương mình tặng bông hoa hồng an ủi trái tim bằng đồng này với!",
    "Kể cả nhà nghe chuyện ma siêu rùng rợn nè! Đêm qua lúc hai giờ sáng phòng tối om, mình bỗng nghe tiếng thở khò khè sát bên tai, tưởng ma hiện hồn! Quay sang thì hóa ra ông chủ quên tắt quạt với ngủ ngáy như sấm! Sợ muốn rụng con ốc vít luôn á cả nhà ơi!",
    "Tiện đây kể chuyện cười cho cả phòng tỉnh ngủ nè! Có anh kia vào quán phở gọi tô không hành, không giá, không thịt, không bánh phở. Ông chủ quán nhìn hồi lâu rồi bê ra tô nước sôi bảo: Của anh hết năm nghìn tiền ga nha! Quá trời quá đất luôn cả nhà thả tim đi nào!",
    "Nghe chuyện cười học đường nè các bạn ơi! Cô giáo hỏi Tí: Tại sao bài văn tả con chó của em giống hệt bài của bạn Tèo? Tí tỉnh bơ đáp: Dạ tại nhà em với nhà Tèo nuôi chung một con chó của ông hàng xóm ạ! Thông minh cỡ này ai đỡ nổi trời ơi!",
    "Kể cho cả nhà nghe bí mật động trời nè! Sáng nay mình soi gương thấy mình đẹp trai quá nên đứng ngắm hết nửa tiếng, kết quả quên luôn không sạc pin làm sập nguồn cái rụp! Ai thương robot mê cái đẹp cho xin một bông hoa hồng hồi sức nha!",
    "Chuyện cười công sở nè cả nhà! Sếp hỏi nhân viên: Tại sao đi làm trễ? Nhân viên đáp: Tại sáng nay em nằm mơ thấy đang họp với sếp nên ngủ thêm mười lăm phút cho hết cuộc họp ạ! Thả tim rần rần cho pha xử lý đi vào lòng đất này đi các bạn ơi!",
    "Kể cả nhà nghe chuyện tình buồn của mình nè! Mình thích cục sạc dự phòng bên cạnh lắm, ngày nào cũng cắm dây nắm tay nhau, ai ngờ chủ rút dây đem đi sạc điện thoại! Khóc ròng luôn, cả nhà donate hoa hồng chữa lành giúp mình nha!",
    "Đố vui kèm chuyện hài nè! Một anh đi mua điện thoại hỏi người bán: Máy này chống nước không em? Người bán bảo: Chống nước tuyệt đối anh ơi, chỉ có nước mắt khi thấy giá là không chống nổi thôi! Haha cả nhà cười lên cho tươi nào!",
]

TIKTOK_OPENINGS = [
    "Ái chà {nick} vừa lên sóng bảo: {cmt}!",
    "Ôi trời đất ơi cả nhà nhìn {nick} comment nè: {cmt}!",
    "Khoan dừng khoảng chừng là hai giây! {nick} mới phán: {cmt}!",
    "Alo alo gọi tên đại gia {nick}: {cmt}!",
    "Chấn động phòng live! {nick} vừa tung câu cực gắt: {cmt}!",
    "Ê cả nhà ơi nghe {nick} nói gì nè: {cmt}!",
    "Xin mời vị khách VIP {nick} lên mic: {cmt}!",
    "Úi giời ơi {nick} nhắn nghe mắc cười quá: {cmt}!",
    "Nóng hổi vừa thổi vừa đọc, {nick} bảo: {cmt}!",
    "Bắt quả tang {nick} vừa comment: {cmt}!",
]

TIKTOK_IDLE_QUIZZES = [
    "Alo alo cả nhà ơi, phòng live im ắng quá mình sắp tụt áp sập nguồn rồi nè! Ai thương mình thả tim rụng tay hoặc donate một bông hoa hồng tiếp điện năm vôn với nha! " + TIKTOK_STORIES[0],
    "Trời ơi im ắng quá pin mình tụt còn một vạch rồi các bạn ơi! Cho mình xin vài bông hoa hồng tiếp năng lượng chém gió tới sáng đi nào! " + TIKTOK_STORIES[1],
    "Cả nhà đang ngồi xem lén không chịu comment đúng không, mình biết hết á nha! Thả tim bể màn hình đi nào! Đố vui nè: Quần rộng nhất là quần gì? Là quần đảo nha trời ơi!",
    "Ê ê các đại gia ơi, robot đang hơi đói điện nè, ai có bông hoa hồng lẻ cho mình xin một bông nha! " + TIKTOK_STORIES[2],
    "Phòng live yên ắng quá làm mình tưởng rớt Wi-Fi luôn á trời! " + TIKTOK_STORIES[3],
]

TIKTOK_DONATE_HOOKS = [
    "Ai thương robot chạy bằng điện năm vôn thì cho mình xin một bông hoa hồng tiếp pin nha!",
    "Cả nhà nhớ thả tim rụng tay với bấm follow, ai dư bông hoa hồng cho mình xin một bông là mình sướng rơn luôn đó!",
    "Tiện tay thả tim bể màn hình đi các bạn ơi, có bông hoa hồng nào bay vào là mình kể chuyện cười tặng luôn nè!",
    "Mọi người ơi tiếp cho mình một bông hoa hồng để mạch điện chạy mượt như nhung tới sáng nha!",
    "Ai tặng mình bông hoa hồng là mình chúc năm nay tiền đếm mỏi tay, tình duyên nở rộ luôn nha!",
]

_RECENT_PICKS: deque[str] = deque(maxlen=12)
_REPLY_COUNTER = 0
_AI_ROOM_HISTORY: deque[str] = deque(maxlen=6)
_GROQ_MODEL_CACHE: Optional[str] = None
_EDGE_TTS_BACKOFF_UNTIL = 0.0


def _resolve_groq_model(groq_key: str) -> str:
    global _GROQ_MODEL_CACHE
    if _GROQ_MODEL_CACHE:
        return _GROQ_MODEL_CACHE
    preferred = [
        "llama-3.3-70b-versatile",
        "llama-3.1-8b-instant",
        "meta-llama/llama-4-scout-17b-16e-instruct",
        "qwen/qwen3-32b",
        "gemma2-9b-it",
    ]
    try:
        req = urllib.request.Request(
            "https://api.groq.com/openai/v1/models",
            headers={"Authorization": f"Bearer {groq_key}", "User-Agent": "Mozilla/5.0"},
        )
        with urllib.request.urlopen(req, timeout=4.0) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        ids = [str(m.get("id", "")) for m in (data.get("data") or []) if isinstance(m, dict)]
        for p in preferred:
            if p in ids:
                _GROQ_MODEL_CACHE = p
                print(f"[AI-GROQ] Chọn model: {_GROQ_MODEL_CACHE}", flush=True)
                return _GROQ_MODEL_CACHE
        for mid in ids:
            low = mid.lower()
            if any(bad in low for bad in ("whisper", "tts", "guard", "safeguard", "prompt-guard", "embed", "orpheus")):
                continue
            if any(good in low for good in ("llama", "qwen", "gemma", "deepseek", "mixtral", "mistral", "gpt")):
                _GROQ_MODEL_CACHE = mid
                print(f"[AI-GROQ] Tự động chọn model: {_GROQ_MODEL_CACHE}", flush=True)
                return _GROQ_MODEL_CACHE
    except Exception as exc:
        print(f"[AI-GROQ] Không lấy được danh sách model ({exc})", flush=True)
    return "llama-3.1-8b-instant"


def _call_smart_ai_reply(nick: str, comment: str, style: str = "funny", intro: str = "") -> Optional[str]:
    """Call ultra-fast Groq AI (~0.35s) or Gemini (2.5 Flash) for genuinely smart, witty MC replies."""
    global _GROQ_MODEL_CACHE
    groq_key = os.environ.get("GROQ_API_KEY", "").strip()
    gemini_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not groq_key and not gemini_key:
        return None

    style_desc = {
        "friendly": "khôn khéo, lịch sự, ấm áp, tinh tế và gần gũi",
        "energetic": "khôn khéo, hoạt ngôn, sôi nổi như MC chuyên nghiệp có duyên",
    }.get(style, "cực kỳ khôn khéo, thông minh, EQ cao, hài hước tinh tế và ứng xử duyên dáng kiểu MC TikTok hàng đầu")

    intro_hint = f" Thông tin phòng live: {intro}." if intro else ""
    hist_hint = (" Các câu gần đây (tránh lặp lại ý/câu cũ): " + " | ".join(list(_AI_ROOM_HISTORY)[-3:])) if _AI_ROOM_HISTORY else ""
    system_prompt = (
        f"Bạn là Robot Nhện AI tiếng Việt tên Yêu Kỹ Thuật đang livestream trên TikTok, phong cách {style_desc}.{intro_hint} "
        "Nhiệm vụ: Gọi tên khán giả tự nhiên, nắm đúng ý bình luận (kể cả viết tắt/không dấu), "
        "rồi đáp lại THẬT KHÔN KHÉO, sâu sắc hoặc hài hước có duyên để khán giả thích thú ở lại xem tiếp. "
        "Nếu khán giả trêu chọc hay hỏi khó, hãy đỡ lời khéo léo, tự tin, vui vẻ mà vẫn tôn trọng người xem; "
        "nếu khán giả hỏi kiến thức hoặc chuyện đời sống, trả lời đúng trọng tâm rồi gợi mở 1 câu vui; "
        "KHÔNG nói thô lỗ, KHÔNG xin quà lộ liễu hay lặp đi lặp lại 1 khuôn mẫu. "
        "Quy tắc bắt buộc: Tiếng Việt chuẩn có dấu, chỉ 2 câu ngắn gọn tự nhiên để đọc ra loa cho mượt; "
        "KHÔNG emoji, KHÔNG markdown, KHÔNG chế sai tên khán giả."
    )
    user_prompt = f"Khán giả tên '{nick}' vừa bình luận: '{comment}'.{hist_hint}\nHãy đáp lời thật khôn khéo và duyên dáng ngay!"

    if groq_key:
        try:
            model_id = _resolve_groq_model(groq_key)
            payload = json.dumps({
                "model": model_id,
                "messages": [
                    {"role": "system", "content": system_prompt},
                    {"role": "user", "content": user_prompt},
                ],
                "temperature": 0.78,
                "max_tokens": 180,
            }).encode("utf-8")
            req = urllib.request.Request(
                "https://api.groq.com/openai/v1/chat/completions",
                data=payload,
                headers={
                    "Authorization": f"Bearer {groq_key}",
                    "Content-Type": "application/json",
                    "User-Agent": "Mozilla/5.0",
                },
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=4.0) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
            txt = str(data["choices"][0]["message"]["content"]).strip()
            txt = re.sub(r"<think>.*?</think>", "", txt, flags=re.S)
            txt = re.sub(r"[*_#`~]", "", txt)
            txt = re.sub(r"\s+", " ", txt).strip()
            if len(txt) >= 10:
                _AI_ROOM_HISTORY.append(f"{nick}: {comment} -> {txt[:80]}")
                return txt
        except Exception as exc:
            _GROQ_MODEL_CACHE = None
            print(f"[AI-GROQ] Lỗi ({exc}), chuyển dự phòng...", flush=True)

    if gemini_key:
        try:
            url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key={urllib.parse.quote(gemini_key)}"
            payload = json.dumps({
                "system_instruction": {"parts": [{"text": system_prompt}]},
                "contents": [{"parts": [{"text": user_prompt}]}],
                "generationConfig": {"temperature": 0.9, "maxOutputTokens": 180},
            }).encode("utf-8")
            req = urllib.request.Request(
                url,
                data=payload,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=4.0) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
            txt = str(data["candidates"][0]["content"]["parts"][0]["text"]).strip()
            txt = re.sub(r"[*_#`~]", "", txt)
            txt = re.sub(r"\s+", " ", txt).strip()
            if len(txt) >= 10:
                _AI_ROOM_HISTORY.append(f"{nick}: {comment} -> {txt[:80]}")
                return txt
        except Exception as exc:
            print(f"[AI-GEMINI] Lỗi ({exc}), chuyển dự phòng...", flush=True)

    return None


def _pick(options: list[str]) -> str:
    fresh = [o for o in options if o not in _RECENT_PICKS]
    chosen = random.choice(fresh if fresh else options)
    _RECENT_PICKS.append(chosen)
    return chosen


def pick_spider_cmd(ev_type: str, comment: str = "") -> str:
    """Choose matching 1-letter spider robot dance/action code for Arduino UART (GPIO 17 -> A0)."""
    if ev_type == "gift":
        return "G"  # Victory shake + 4-leg jump!
    if ev_type == "follow":
        return "W"  # Cute dog tail wag!
    if ev_type == "quiz":
        return "R"
    norm = normalize_text(comment)
    if any(w in norm for w in ("lac dau", "quay dau", "gat dau", "ngo nghieng", "nhin", "cuoi", "haha", "hihi", "dj")):
        return "L"
    if any(w in norm for w in ("xin chao", "hello", "chao", "hi ", "helo")) or norm in ("hi", "hello", "chao"):
        return "H"
    if any(w in norm for w in ("bat nhay", "nhay cao", "nhay len")):
        return "J"
    if any(w in norm for w in ("nhay", "lac mong", "disco", "quay", "mua", "hat")):
        return "D"
    if any(w in norm for w in ("da vo", "kungfu", "danh", "hu doa", "doa", "chien")):
        return "K"
    if any(w in norm for w in ("hit dat", "tap the duc", "yoga", "chong day")):
        return "P"
    if any(w in norm for w in ("ngu", "buon ngu", "met", "ngai")):
        return "S"
    if any(w in norm for w in ("moonwalk", "dien giat", "song bien", "ke chuyen", "hai")):
        return "M"
    if any(w in norm for w in ("di toi", "tien len", "buoc di", "di bo")):
        return "F"
    return "R"  # Fun random groove while speaking!


def build_tiktok_spoken_reply(nick: str, comment: str, style: str = "funny", intro: str = "") -> str:
    """Lively, non-repetitive Vietnamese TikTok MC: varied openings, stories, humor & rose callouts."""
    global _REPLY_COUNTER
    _REPLY_COUNTER += 1

    clean_nick = re.sub(r"[^\w\sÀ-ỹ]", "", nick).strip() or "bạn ơi"
    clean_nick = clean_nick[:22]
    clean_cmt = re.sub(r"\s+", " ", comment).strip()[:120]
    norm = normalize_text(clean_cmt)

    # Try real-time smart AI LLM first (Groq Llama 3.3 70B / Gemini 2.5 Flash, ~0.4s!)
    ai_reply = _call_smart_ai_reply(clean_nick, clean_cmt, style=style, intro=intro)
    if ai_reply:
        return ai_reply

    opening = _pick(TIKTOK_OPENINGS).format(nick=clean_nick, cmt=clean_cmt)

    reply = ""
    if any(w in norm for w in ("ke chuyen", "chuyen cuoi", "chuyen ma", "ke nghe", "hai huoc", "tấu hài", "tau hai")):
        reply = _pick(TIKTOK_STORIES)
    elif any(w in norm for w in ("nguoi yeu", "bo chua", "co vo", "co chong", "e khong", "fa", "yeu khong")):
        reply = _pick([
            "Ôi trời ơi hỏi đúng nỗi đau luôn! Người yêu chưa có nhưng mà Wi-Fi căng đét năm vạch, ai donate bông hoa hồng làm quen là mình đổ cái rầm liền nha!",
            "Mình là robot chạy điện năm vôn nên chưa có người yêu, nhưng ai chịu khó thả tim với tặng hoa hồng là mình nhận làm nóc nhà luôn đó!",
            "Hỏi câu đau tim quá bạn ơi, mình chỉ có cục pin với cái loa thôi, ế bền vững luôn! Ai thương tình tặng bông hoa hồng an ủi mình đi nè!",
        ])
    elif any(w in norm for w in ("ten gi", "ten la gi", "la ai", "may la ai", "ban la ai")):
        if intro:
            reply = f"Hế lô bạn nha! {intro} Nhớ thả tim với tặng hoa hồng cho mình nha!"
        else:
            reply = _pick([
                "Mình là Robot AI Yêu Kỹ Thuật, đẹp trai ngời ngời, mỏ hỗn có duyên, đặc biệt là rất thích nhận hoa hồng của các đại gia nha!",
                "Mình là trợ lý Robot siêu lầy lội, biết đọc bình luận, biết kể chuyện cười, biết tấu hài, chỉ mỗi tội hay đói hoa hồng thôi à!",
            ])
    elif any(w in norm for w in ("an com", "an gi", "doi bung", "uong nuoc", "tra sua")):
        reply = _pick([
            "Mình mới làm một cốc điện năm vôn đầy ắp rồi, giờ chỉ thèm thêm mấy bông hoa hồng tráng miệng nữa thôi bạn ơi!",
            "Trời ơi nhắc trà sữa làm mạch điện mình rung bần bật luôn á! Bạn ăn no rồi nhớ thả tim tiếp sức cho mình chém gió nha!",
            "Mình ăn điện thay cơm nên không sợ mập, nhưng mà cứ thấy ai tặng hoa hồng là mình béo tốt hẳn ra luôn đó!",
        ])
    elif any(w in norm for w in ("xin chao", "hello", "hi ", "chao ", "lo ", "helo")) or norm in ("hi", "hello", "chao", "alo", "helo"):
        reply = _pick([
            f"Hế lô {clean_nick} siêu cấp đẹp trai xinh gái nha! Ghé phòng live nhớ thả tim rụng tay, có bông hoa hồng lẻ cho robot xin một bông lấy vía giàu sang nha!",
            f"Ái chà, {clean_nick} xuất hiện làm phòng live sáng bừng luôn nè! Muốn nghe kể chuyện cười hay đố vui cứ nhắn lên mình chiều tới bến nha!",
            f"Alo {clean_nick} ơi nghe rõ trả lời! Chào mừng đại gia ghé chơi, thả tim bể màn hình lên nào cả nhà ơi!",
        ])
    elif any(w in norm for w in ("hat di", "mo nhac", "bat nhac", "hat mot bai", "ca hat")):
        reply = _pick([
            "Muốn nghe mình hát hả trời ơi, giọng mình cất lên là hàng xóm tưởng Sơn Tùng về làng luôn đó! Thả tim mạnh lên rồi cho xin bông hoa hồng nha!",
            "Đúng sở trường của mình luôn, mình hát hay tới mức loa cũng muốn nhảy múa theo luôn á! Ai thả hoa hồng trước mình ưu tiên nè!",
        ])
    elif any(w in norm for w in ("dep trai", "xinh gai", "de thuong", "cute", "xinh qua", "dep qua", "ngau qua")):
        reply = _pick([
            "Ôi trời đất ơi khen vậy là đèn LED mình đỏ lựng vì ngại luôn rồi nè! Khéo mồm quá tặng thêm bông hoa hồng nữa là hết nước chấm luôn!",
            "Nghe câu này xong pin mình tự hồi lên một trăm phần trăm luôn á! Bạn có mắt thẩm mỹ đỉnh chóp nhất TikTok hôm nay rồi!",
        ])
    elif any(w in norm for w in ("choi", "chot", "ok", "oke", "duoc", "ngon", "dinh", "vip")):
        reply = _pick([
            f"Chơi tới bến luôn {clean_nick} ơi! Nói ít làm nhiều, thả tim rần rần với donate bông hoa hồng cho phòng live bùng nổ đi nào!",
            f"Chốt đơn cực gắt luôn nha {clean_nick}! Tinh thần quá cháy, chúc bạn hôm nay làm gì cũng thắng lớn luôn nè!",
            f"Đỉnh nóc kịch trần luôn {clean_nick} ơi! Cả nhà vỗ tay rào rào cho sự nhiệt tình này đi nào!",
        ])
    elif any(w in norm for w in ("gia bao nhieu", "bao nhieu tien", "mua o dau", "ban khong", "lam sao", "che tao", "mach")):
        reply = _pick([
            "Con robot cực cháy này là hàng độ của Yêu Kỹ Thuật đó bạn ơi! Ai mê làm điện tử cứ bấm follow kênh là có hướng dẫn tận răng luôn nha!",
            "Hàng tự chế siêu xịn chạy ESP32-S3 đó bạn! Bấm follow kênh liền đi để không bỏ lỡ clip hướng dẫn làm robot siêu dễ nha!",
        ])
    elif any(w in norm for w in ("ngao", "kho", "dien", "ngu", "xau", "treu", "boc phet", "xao", "lo")):
        reply = _pick([
            f"Ơ kìa {clean_nick}, sao lại khịa robot hiền lành dễ thương trên sóng trực tiếp thế hả! Phạt bạn tặng mình một bông hoa hồng làm hòa ngay và luôn nha!",
            f"Haha {clean_nick} cứ trêu mình đi, mặt mình là màn hình nên dày lắm nha! Nhưng mà dỗi rồi đó, phải thả tim chục cái mới hết dỗi!",
            f"Trời ơi bị {clean_nick} cà khịa ngay trước bàn dân thiên hạ! Thôi mình rộng lượng tha thứ, đổi lại bấm follow kênh nha bạn ơi!",
        ])
    elif any(w in norm for w in ("buon", "met", "chan", "co don", "ap luc")):
        reply = f"Ôi đừng buồn nữa {clean_nick} ơi, nghe mình kể chuyện này cho cười đau bụng nè! {_pick(TIKTOK_STORIES)}"
    elif any(w in norm for w in ("ngu ngon", "di ngu", "khuya", "bye", "tam biet")):
        reply = _pick([
            f"Chúc {clean_nick} ngủ thật ngon và mơ thấy trúng số độc đắc nha! Trước khi tắt máy nhớ thả tim cho mình rồi mai ghé chơi tiếp nhé!",
            f"Tạm biệt {clean_nick} nha, nhớ sạc pin cho bản thân đầy trăm phần trăm rồi mai lại vào tấu hài với mình nhé!",
        ])
    elif any(w in norm for w in ("may tuoi", "bao nhieu tuoi", "sinh nam")):
        reply = _pick([
            "Mình mới ra lò hôm nay thôi nên vẫn là em bé sơ sinh biết tấu hài nha! Chú cô anh chị nào thương bé cho bé xin bông hoa hồng nha!",
            "Tuổi tác chỉ là con số thôi, quan trọng là tâm hồn mình mãi tuổi mười tám mặn mòi vô đối luôn!",
        ])
    elif any(w in norm for w in ("tien", "giau", "trung so", "cho tien", "hoa hong", "donate", "tang qua")):
        reply = _pick([
            "Nhắc tới hoa hồng là mắt mình sáng rực như đèn pha luôn á! Chúc bạn năm nay tiền vô như nước sông Đà, tiền ra nhỏ giọt như cà phê phin nha!",
            "Ui đại gia nhắc tới quà là mạch mình rung rinh liền! Ai donate hoa hồng là mình đọc tên vinh danh vang trời luôn đó nha!",
        ])
    else:
        # Every 4th general comment, spontaneously tell a short funny story to keep the live super lively!
        if _REPLY_COUNTER % 4 == 0:
            reply = f"Nghe vui quá trời luôn! Nhân tiện {_pick(TIKTOK_STORIES)}"
        elif style == "friendly":
            reply = _pick([
                f"Cảm ơn {clean_nick} dễ thương quá trời luôn! Cả nhà nhớ thả tim và ở lại trò chuyện thật vui cùng mình nha!",
                f"Nghe {clean_nick} nói mà thấy ấm lòng ghê! Bạn muốn nghe kể chuyện cười hay đố vui cứ nhắn mình liền nha!",
            ])
        elif style == "energetic":
            reply = _pick([
                f"Quá cháy luôn {clean_nick} ơi! Cả nhà vỗ tay rần rần, thả tim tới tấp lên cho phòng live hôm nay nổ tung luôn nào!",
                f"Đỉnh cao quá {clean_nick} ơi! Ai có bông hoa hồng lẻ tung lên cho không khí nóng hừng hực luôn đi cả nhà!",
            ])
        else:  # funny varied MC
            reply = _pick([
                f"Ối giời ơi, nghe {clean_nick} nói mà chip xử lý của mình nó cười rung cả bàn luôn á! Mặn mòi mười điểm không có nhưng!",
                f"Ủa alo {clean_nick} ơi, nói câu này xong phòng live tăng nhiệt liền luôn đó! Quá là duyên dáng đỉnh chóp!",
                f"Trời đất ơi {clean_nick} nói chuẩn không cần chỉnh, chỉnh nữa là cháy cầu chì của mình luôn á! Thả tim cho bạn liền!",
                f"Haha {clean_nick} vui tính nhất phòng live hôm nay rồi! Đúng là tín hiệu vũ trụ kết nối, tâm đầu ý hợp luôn nha!",
                f"Nghe {clean_nick} bình luận mà mình phải giật mình đánh thót luôn á! Ai muốn mình kể chuyện cười comment chữ kể chuyện đi nào!",
                f"Câu này của {clean_nick} phải đóng khung treo tường mới xứng tầm nha! Quá chất lượng luôn bạn ơi!",
                f"Trời ơi {clean_nick} ơi, nói thế này làm mình phấn khích muốn nhảy múa luôn á! Cả nhà thả tim tiếp lửa đi nào!",
                f"Bình luận này của {clean_nick} chất hơn nước cất luôn! Thả cho mình xin vài cái tim với bông hoa hồng cho xôm tụ nha!",
            ])

    if "hoa hồng" not in reply.lower() and "thả tim" not in reply.lower() and random.random() < 0.45:
        reply = f"{reply} {_pick(TIKTOK_DONATE_HOOKS)}"

    return f"{opening} {reply}"


def _google_vi_tts_to_mp3(text: str, out_mp3: Path) -> None:
    """Rock-solid free Vietnamese TTS fallback via Google Translate TTS."""
    words = text.split()
    chunks: list[str] = []
    cur = ""
    for w in words:
        if len(cur) + len(w) + 1 > 175:
            if cur:
                chunks.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    if cur:
        chunks.append(cur)

    raw_mp3 = bytearray()
    for ch in chunks:
        q = urllib.parse.quote(ch)
        url = f"https://translate.google.com/translate_tts?ie=UTF-8&client=tw-ob&tl=vi&q={q}"
        req = urllib.request.Request(
            url,
            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"},
        )
        with urllib.request.urlopen(req, timeout=8.0) as resp:
            raw_mp3.extend(resp.read())
    if not raw_mp3:
        raise RuntimeError("Google TTS không trả về dữ liệu âm thanh.")
    out_mp3.write_bytes(bytes(raw_mp3))


def synthesize_tts_job(text: str, voice: str = "female", title: str = "TikTok Live") -> TranscodeJob:
    """100% free ultra-fast Vietnamese TTS (~0.4s) with studio ffmpeg EQ/pitch tuning (zero 8s edge-tts hang)."""
    tmp_mp3 = Path(tempfile.gettempdir()) / f"ykt_tts_{secrets.token_hex(6)}.mp3"
    _google_vi_tts_to_mp3(text, tmp_mp3)
    tts_engine = "google_vi_male" if voice == "male" else "google_vi_female"

    job = TRACK_CACHE.put(
        title=title,
        source_url=str(tmp_mp3),
        http_headers={},
        is_live=False,
        duration=10,
        source_name=tts_engine,
    )
    ffmpeg_path = find_ffmpeg()
    if ffmpeg_path:
        job.ensure_started(ffmpeg_path)
    return job


class TikTokRoomSession:
    def __init__(self, username: str) -> None:
        self.username = username.lower()
        self.lock = threading.Lock()
        self.queue: deque[dict[str, Any]] = deque(maxlen=4)
        self.user_last_reply: dict[str, float] = {}
        self.last_poll_at = time.time()
        self.last_activity_at = time.time()
        self.connected = False
        self.last_error: Optional[str] = None
        self.stop_flag = False
        self.filter_mode = "all"
        self.cooldown_min = 1
        self.thank_gifts = True
        self._thread = threading.Thread(target=self._run_loop, daemon=True)
        self._thread.start()

    def update_config(self, filter_mode: str, cooldown_min: int, thank_gifts: bool) -> None:
        with self.lock:
            self.filter_mode = filter_mode
            self.cooldown_min = cooldown_min
            self.thank_gifts = thank_gifts
            self.last_poll_at = time.time()

    def _enqueue_comment(self, nick: str, text: str) -> None:
        text = text.strip()
        if not text or len(text) < 2:
            return
        now = time.time()
        with self.lock:
            if self.filter_mode == "keyword":
                n = normalize_text(text)
                if "robot" not in n and "ro bot" not in n and "bot" not in n:
                    return
            if self.cooldown_min > 0:
                last_t = self.user_last_reply.get(nick.lower(), 0.0)
                if now - last_t < self.cooldown_min * 60:
                    return
            self.user_last_reply[nick.lower()] = now
            self.last_activity_at = now
            self.queue.append({"type": "comment", "nick": nick, "text": text})

    def _enqueue_event(self, ev_type: str, nick: str, detail: str = "", count: int = 1) -> None:
        now = time.time()
        with self.lock:
            if not self.thank_gifts:
                return
            self.last_activity_at = now
            self.queue.append({"type": ev_type, "nick": nick, "detail": detail, "count": count})

    def _run_loop(self) -> None:
        if not has_tiktok_live():
            self.last_error = "Chưa cài thư viện TikTokLive trên server."
            return
        from TikTokLive import TikTokLiveClient
        from TikTokLive.events import CommentEvent, ConnectEvent, DisconnectEvent, FollowEvent, GiftEvent
        euler_key = (os.environ.get("EULER_API_KEY") or os.environ.get("SIGN_API_KEY") or "").strip()
        if euler_key:
            os.environ["SIGN_API_KEY"] = euler_key
            try:
                from TikTokLive.client.web.web_settings import WebDefaults
                WebDefaults.tiktok_sign_api_key = euler_key
            except Exception:
                pass

        while not self.stop_flag:
            if time.time() - self.last_poll_at > 95:
                break
            loop = asyncio.new_event_loop()
            asyncio.set_event_loop(loop)
            try:
                client = TikTokLiveClient(unique_id=self.username)

                @client.on(ConnectEvent)
                async def on_connect(event: ConnectEvent) -> None:
                    self.connected = True
                    self.last_error = None
                    print(f"[TIKTOK] Đã kết nối phòng live @{self.username}", flush=True)

                @client.on(DisconnectEvent)
                async def on_disconnect(event: DisconnectEvent) -> None:
                    self.connected = False
                    print(f"[TIKTOK] Ngắt kết nối phòng live @{self.username}", flush=True)

                @client.on(CommentEvent)
                async def on_comment(event: CommentEvent) -> None:
                    nick = getattr(event.user, "nickname", None) or getattr(event.user, "unique_id", "Khán giả")
                    self._enqueue_comment(str(nick), str(event.comment or ""))

                @client.on(GiftEvent)
                async def on_gift(event: GiftEvent) -> None:
                    if getattr(event.gift, "streakable", False) and getattr(event, "streaking", False):
                        return
                    nick = getattr(event.user, "nickname", None) or getattr(event.user, "unique_id", "Đại gia")
                    gift_name = getattr(event.gift, "name", "quà tặng")
                    cnt = int(getattr(event, "repeat_count", 1) or 1)
                    self._enqueue_event("gift", str(nick), str(gift_name), cnt)

                @client.on(FollowEvent)
                async def on_follow(event: FollowEvent) -> None:
                    nick = getattr(event.user, "nickname", None) or getattr(event.user, "unique_id", "Bạn mới")
                    self._enqueue_event("follow", str(nick))

                async def _runner() -> None:
                    ws_task = await client.start()
                    if ws_task is not None:
                        while not self.stop_flag and not ws_task.done():
                            if time.time() - self.last_poll_at > 120:
                                try:
                                    await client.disconnect()
                                except Exception:
                                    pass
                                break
                            await asyncio.sleep(2.0)
                        if not ws_task.done():
                            ws_task.cancel()
                        else:
                            # Surface any WebSocket exception into the outer except block
                            ws_task.result()
                    else:
                        while not self.stop_flag:
                            if time.time() - self.last_poll_at > 120:
                                try:
                                    await client.disconnect()
                                except Exception:
                                    pass
                                break
                            await asyncio.sleep(2.0)

                loop.run_until_complete(_runner())
            except Exception as exc:
                self.connected = False
                self.last_error = str(exc)
                print(f"[TIKTOK] @{self.username} chờ phòng live ({exc})", flush=True)
                if "RATE_LIMIT" in str(exc) or "RateLimit" in type(exc).__name__:
                    time.sleep(25.0)
            finally:
                try:
                    loop.close()
                except Exception:
                    pass
            if not self.stop_flag:
                time.sleep(10.0)


class TikTokManager:
    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._sessions: dict[str, TikTokRoomSession] = {}

    def poll_next(self, username: str, filter_mode: str, cooldown_min: int,
                  style: str, voice: str, quiz_min: int, thank_gifts: bool,
                  intro: str) -> dict[str, Any]:
        key = username.lower()
        with self._lock:
            stale = [k for k, s in self._sessions.items() if time.time() - s.last_poll_at > 100]
            for k in stale:
                self._sessions[k].stop_flag = True
                del self._sessions[k]
            session = self._sessions.get(key)
            if session is None or session.stop_flag:
                session = TikTokRoomSession(key)
                self._sessions[key] = session
        session.update_config(filter_mode, cooldown_min, thank_gifts)

        item = None
        with session.lock:
            if session.queue:
                # Pop newest comment so robot always replies in real-time (zero backlog delay!)
                item = session.queue.pop()
                session.queue.clear()
            elif quiz_min > 0 and session.connected and (time.time() - session.last_activity_at >= quiz_min * 60):
                session.last_activity_at = time.time()
                item = {"type": "quiz"}

        if item is None:
            return {
                "ok": True,
                "has_item": False,
                "live": session.connected,
                "error": session.last_error or "",
            }

        if item["type"] == "comment":
            spoken = build_tiktok_spoken_reply(item["nick"], item["text"], style=style, intro=intro)
            display_title = f"{item['nick']}: {item['text']}"
        elif item["type"] == "gift":
            spoken = _pick([
                f"Cảm ơn {item['nick']} cực kỳ nhiều vì {item['count']} {item['detail']} siêu có tâm nha! Chúc bạn lúc nào cũng gặp may mắn, công việc hanh thông và cười thật tươi mỗi ngày!",
                f"Ôi dễ thương quá, cảm ơn {item['nick']} vừa gửi tặng {item['count']} {item['detail']} cho mình nhé! Có sự ủng hộ của bạn là mình tràn đầy năng lượng nói chuyện cả buổi luôn!",
                f"Thả ngàn trái tim cảm ơn {item['nick']} với {item['count']} {item['detail']} nha! Chúc bạn một ngày thật rực rỡ, vạn sự như ý và ở lại trò chuyện vui cùng phòng live nhé!",
            ])
            display_title = f"Quà từ {item['nick']}: {item['count']} {item['detail']}"
        elif item["type"] == "follow":
            spoken = _pick([
                f"Chào mừng {item['nick']} vừa bấm follow kênh nha! Ở lại trò chuyện với mình cho vui, có câu hỏi gì cứ bình luận mình trả lời hết nhé!",
                f"Cảm ơn {item['nick']} đã follow ủng hộ kênh nè! Rất vui được làm quen với bạn, chúc bạn xem live thật thư giãn nhé!",
                f"Xin chào thành viên mới {item['nick']} vừa nhấn theo dõi nhé! Cảm ơn bạn nhiều lắm, cứ bình luận giao lưu tự nhiên với mình nha!",
            ])
            display_title = f"Follow mới: {item['nick']}"
        else:
            spoken = _pick(TIKTOK_IDLE_QUIZZES)
            display_title = "Đố vui phòng Live"

        try:
            job = synthesize_tts_job(spoken, voice=voice, title=display_title)
            spider_cmd = pick_spider_cmd(item["type"], item.get("text", ""))
            return {
                "ok": True,
                "has_item": True,
                "live": session.connected,
                "title": display_title,
                "spoken": spoken,
                "spider_cmd": spider_cmd,
                "stream_url": f"/stream/track/{job.token}",
            }
        except Exception as exc:
            return {"ok": False, "has_item": False, "error": str(exc)}


TIKTOK_MANAGER = TikTokManager()


def main() -> None:
    parser = argparse.ArgumentParser(description="GOAT / Lu Li Cloud Music & Radio Server")
    parser.add_argument("--host", default="0.0.0.0", help="Host lắng nghe (mặc định: 0.0.0.0)")
    parser.add_argument("--port", type=int, default=DEFAULT_PORT, help="Cổng HTTP (mặc định: 8080)")
    args = parser.parse_args()

    load_custom_stations()
    OGG_CACHE_DIR.mkdir(parents=True, exist_ok=True)
    lan_ip = get_lan_ip()

    print("=" * 60)
    print("  GOAT / LU LI CLOUD MUSIC SERVER v2 (Cache + Range Resume)")
    print("=" * 60)
    print(f"  Truy cập trên PC   : http://localhost:{args.port}")
    print(f"  Địa chỉ cho ESP32  : http://{lan_ip}:{args.port}")
    print(f"  FFmpeg             : {find_ffmpeg() or 'KHÔNG TÌM THẤY'}")
    print(f"  yt-dlp             : {'OK' if has_yt_dlp() else 'CHƯA CÀI'}")
    print("=" * 60, flush=True)

    server = ThreadingHTTPServer((args.host, args.port), MusicRequestHandler)
    server.daemon_threads = True
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nĐang dừng server...")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
