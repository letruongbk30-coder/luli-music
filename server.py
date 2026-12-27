#!/usr/bin/env python3
"""
Xiaozhi ESP32-S3 Vietnamese Music & Radio Server.

Searches YouTube / Vietnamese music via yt-dlp and live VOV radio stations,
transcoding on-the-fly with ffmpeg into mono 24kHz 60ms Ogg Opus streams
compatible with XiaoZhi ESP32's built-in OggDemuxer and AudioService.
"""

import argparse
import base64
import html
import json
import os
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Optional

DEFAULT_PORT = int(os.environ.get("PORT", "8080"))
TRACK_CACHE_TTL_SEC = 1800  # 30 minutes
MAX_CACHE_ITEMS = 64
_COOKIES_FILE_PATH: Optional[str] = None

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
        "yt_query": "lofi hip hop radio beats to relax study to",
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


class TrackCache:
    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._items: dict[str, dict[str, Any]] = {}

    def put(self, title: str, source_url: str, http_headers: Optional[dict[str, str]] = None,
            is_live: bool = False, duration: int = 0) -> str:
        token = secrets.token_hex(8)
        now = time.time()
        with self._lock:
            self._prune_locked(now)
            self._items[token] = {
                "title": title,
                "source_url": source_url,
                "http_headers": http_headers or {},
                "is_live": is_live,
                "duration": duration,
                "created_at": now,
            }
        return token

    def get(self, token: str) -> Optional[dict[str, Any]]:
        now = time.time()
        with self._lock:
            self._prune_locked(now)
            return self._items.get(token)

    def _prune_locked(self, now: float) -> None:
        expired = [k for k, v in self._items.items() if now - v["created_at"] > TRACK_CACHE_TTL_SEC]
        for k in expired:
            del self._items[k]
        while len(self._items) >= MAX_CACHE_ITEMS:
            oldest_key = min(self._items, key=lambda k: self._items[k]["created_at"])
            del self._items[oldest_key]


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


def _run_yt_dlp_search(search_target: str, allow_live: bool) -> Optional[dict[str, Any]]:
    import yt_dlp

    ydl_opts: dict[str, Any] = {
        "format": "bestaudio[ext=webm]/bestaudio[ext=m4a]/bestaudio/best",
        "noplaylist": True,
        "quiet": True,
        "no_warnings": True,
        "extract_flat": False,
        "socket_timeout": 12,
        "extractor_args": {
            "youtube": {
                "player_client": ["android_vr", "ios", "web"],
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

    chosen: Optional[dict[str, Any]] = None
    for entry in entries:
        is_live = bool(entry.get("is_live"))
        duration = int(entry.get("duration") or 0)
        if not allow_live and is_live:
            continue
        if not allow_live and duration > 1200:
            continue
        if entry.get("url"):
            chosen = entry
            break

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
    }


def extract_with_yt_dlp(query: str, allow_live: bool = False) -> dict[str, Any]:
    """Search YouTube (with SoundCloud fallback on cloud IPs) and return title + audio URL."""
    try:
        import yt_dlp  # noqa: F401
    except ImportError as exc:
        raise RuntimeError(
            "Chưa cài yt-dlp trên máy chủ nhạc. Hãy chạy: pip install yt-dlp"
        ) from exc

    targets = [query] if query.startswith(("http://", "https://")) else [
        f"ytsearch5:{query}",
        f"scsearch3:{query}",
    ]

    last_error: Optional[Exception] = None
    for target in targets:
        try:
            result = _run_yt_dlp_search(target, allow_live=allow_live)
            if result is not None:
                return result
        except Exception as exc:
            last_error = exc
            print(f"[WARN] Tìm kiếm '{target}' thất bại: {exc}", file=sys.stderr, flush=True)

    if last_error is not None:
        raise ValueError(f"Không tìm được bài hát '{query}': {last_error}") from last_error
    raise ValueError(f"Không tìm thấy bài hát phù hợp với: {query}")


def build_ffmpeg_command(ffmpeg_path: str, source_url: str,
                         http_headers: Optional[dict[str, str]] = None,
                         is_live: bool = False) -> list[str]:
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
    # Mono (1 ch), 24000 Hz, Opus 60ms frames inside an Ogg container.
    cmd += [
        "-i", source_url,
        "-vn",
        "-ac", "1",
        "-ar", "24000",
        "-c:a", "libopus",
        "-b:a", "48k",
        "-vbr", "on",
        "-frame_duration", "60",
        "-application", "audio",
        "-flush_packets", "1",
        "-f", "ogg",
        "pipe:1",
    ]
    return cmd


class MusicRequestHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.0"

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

    def _stream_audio(self, source_url: str, title: str,
                      http_headers: Optional[dict[str, str]] = None,
                      is_live: bool = False) -> None:
        ffmpeg_path = find_ffmpeg()
        if not ffmpeg_path:
            self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {
                "ok": False,
                "error": "Không tìm thấy ffmpeg trên máy chủ.",
            })
            return

        cmd = build_ffmpeg_command(ffmpeg_path, source_url, http_headers, is_live=is_live)
        print(f"[STREAM] Bắt đầu phát: {title}", flush=True)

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
            print(f"[STREAM] Thiết bị đã dừng phát: {title}", flush=True)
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
                err_text = proc.stderr.read().decode("utf-8", errors="replace").strip()
                proc.stderr.close()
                if err_text and proc.returncode not in (0, None, -15):
                    print(f"[FFMPEG] {err_text}", file=sys.stderr, flush=True)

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
                "ffmpeg": find_ffmpeg() is not None,
                "yt_dlp": has_yt_dlp(),
                "stations": list(RADIO_STATIONS.keys()),
            })
            return

        if path == "/api/resolve":
            query = (params.get("q") or [""])[0].strip()
            if not query:
                self._send_json(HTTPStatus.BAD_REQUEST, {
                    "ok": False,
                    "error": "Thiếu từ khóa tìm kiếm (tham số q).",
                })
                return
            try:
                track = extract_with_yt_dlp(query, allow_live=False)
                token = TRACK_CACHE.put(
                    title=track["title"],
                    source_url=track["source_url"],
                    http_headers=track["http_headers"],
                    is_live=track["is_live"],
                    duration=track["duration"],
                )
                self._send_json(HTTPStatus.OK, {
                    "ok": True,
                    "title": track["title"],
                    "duration": track["duration"],
                    "stream_url": f"/stream/track/{token}",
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
                    track = extract_with_yt_dlp(station["yt_query"], allow_live=True)
                    token = TRACK_CACHE.put(
                        title=station["title"],
                        source_url=track["source_url"],
                        http_headers=track["http_headers"],
                        is_live=True,
                    )
                    self._send_json(HTTPStatus.OK, {
                        "ok": True,
                        "station": station_id,
                        "title": station["title"],
                        "stream_url": f"/stream/track/{token}",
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
            item = TRACK_CACHE.get(token)
            if not item:
                self._send_json(HTTPStatus.NOT_FOUND, {
                    "ok": False,
                    "error": "Link bài hát đã hết hạn, vui lòng tìm lại.",
                })
                return
            self._stream_audio(
                source_url=item["source_url"],
                title=item["title"],
                http_headers=item["http_headers"],
                is_live=item["is_live"],
            )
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
            self._stream_audio(source_url=station["url"], title=station["title"], is_live=True)
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "Not found"})

    def _handle_home(self) -> None:
        host_header = self.headers.get("Host", "").strip()
        proto = self.headers.get("X-Forwarded-Proto", "").strip()
        if host_header and not host_header.startswith(("localhost", "127.0.0.1")):
            scheme = proto if proto in ("http", "https") else "http"
            server_addr = f"{scheme}://{host_header}"
        else:
            lan_ip = get_lan_ip()
            port = self.server.server_port
            server_addr = f"http://{lan_ip}:{port}"
        ffmpeg_ok = "Sẵn sàng" if find_ffmpeg() else "Chưa cài ffmpeg!"
        ytdlp_ok = "Sẵn sàng" if has_yt_dlp() else "Chưa cài yt-dlp (chạy: pip install yt-dlp)"
        station_buttons = "".join(
            f'<button onclick="playRadio(\'{html.escape(k)}\')">{html.escape(v["title"])}</button> '
            for k, v in RADIO_STATIONS.items()
        )
        page = f"""<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<title>Xiaozhi ESP32 Music Server</title>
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
  <h2>Xiaozhi ESP32-S3 Music &amp; Radio Server</h2>
  <div class="card">
    <div><strong>Địa chỉ nhập vào ESP32:</strong> <code>{html.escape(server_addr)}</code></div>
    <div><strong>FFmpeg:</strong> {html.escape(ffmpeg_ok)} | <strong>yt-dlp:</strong> {html.escape(ytdlp_ok)}</div>
  </div>
  <div class="card">
    <h3>Thử tìm &amp; phát nhạc (Ogg Opus 24kHz mono)</h3>
    <input id="q" placeholder="VD: Lạc Trôi Sơn Tùng, Bolero, Nhạc trẻ..." />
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
    st.textContent = 'Đang phát: ' + data.title;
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


def main() -> None:
    parser = argparse.ArgumentParser(description="Xiaozhi ESP32-S3 Music & Radio Server")
    parser.add_argument("--host", default="0.0.0.0", help="Host để lắng nghe (mặc định: 0.0.0.0)")
    parser.add_argument("--port", type=int, default=DEFAULT_PORT, help="Cổng HTTP (mặc định: 8080)")
    args = parser.parse_args()

    load_custom_stations()
    lan_ip = get_lan_ip()

    print("=" * 60)
    print("  XIAOZHI ESP32-S3 MUSIC & RADIO SERVER")
    print("=" * 60)
    print(f"  Truy cập trên PC   : http://localhost:{args.port}")
    print(f"  Địa chỉ cho ESP32  : http://{lan_ip}:{args.port}")
    print(f"  FFmpeg             : {find_ffmpeg() or 'KHÔNG TÌM THẤY'}")
    print(f"  yt-dlp             : {'OK' if has_yt_dlp() else 'CHƯA CÀI (chạy: pip install yt-dlp)'}")
    print("=" * 60)
    print("  Nhấn Ctrl+C để dừng server.\n", flush=True)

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
