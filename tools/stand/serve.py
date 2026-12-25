"""Стенд черновиков сцен: http://127.0.0.1:8790. Правила — DESIGN.md.

  python3 tools/stand/serve.py --drafts ПАПКА [--port 8790]

ПАПКА — временная папка агента с черновиками *.js, вне проекта. Только стандартная библиотека Python 3.8+.
"""
import argparse
import http.server
import json
import pathlib
import re
import sys
import urllib.parse

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WEB = ROOT / "web"
TYPES = {".html": "text/html", ".js": "text/javascript", ".json": "application/json"}
HOOK = json.loads(re.search(r'export const HOOK = (".*");', (HERE / "limits.js").read_text(encoding="utf-8")).group(1))


class Handler(http.server.BaseHTTPRequestHandler):
    drafts = None

    def do_GET(self):
        host = (self.headers.get("Host") or "").rsplit(":", 1)[0]
        if host not in ("localhost", "127.0.0.1"):  # против DNS rebinding
            return self.reply(403, b"403")
        path = urllib.parse.unquote(urllib.parse.urlsplit(self.path).path)
        if path == "/":
            return self.file(HERE, "index.html")
        if path == "/drafts/":
            items = [{"name": f.name, "mtime": f.stat().st_mtime_ns} for f in sorted(self.drafts.glob("*.js"))]
            return self.reply(200, json.dumps(items).encode(), TYPES[".json"])
        for prefix, base in (("/drafts/", self.drafts), ("/web/", WEB), ("/stand/", HERE)):
            if path.startswith(prefix):
                return self.file(base, path[len(prefix):])
        return self.reply(404, b"404")

    def file(self, base, name):
        f = (base / name).resolve()
        if base.resolve() not in f.parents or f.suffix not in TYPES or not f.is_file():
            return self.reply(404, b"404")
        body = f.read_bytes()
        if f == WEB / "scenes.js":
            body += HOOK.encode()
        return self.reply(200, body, TYPES[f.suffix])

    def reply(self, code, body, ctype="text/plain"):
        self.send_response(code)
        self.send_header("Content-Type", f"{ctype}; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_args):
        pass


def main():
    ap = argparse.ArgumentParser(description="Стенд черновиков сцен espdisp")
    ap.add_argument("--drafts", type=pathlib.Path, required=True, help="временная папка с черновиками *.js, вне проекта")
    ap.add_argument("--port", type=int, default=8790)
    a = ap.parse_args()
    drafts = a.drafts.expanduser().resolve()
    if drafts == ROOT or (ROOT in drafts.parents and ROOT / "evaluation" not in drafts.parents):
        sys.exit("Черновики хранятся вне проекта (DESIGN.md, раздел «Черновики»): укажите временную папку.")
    if not drafts.is_dir():
        sys.exit(f"Нет папки {drafts}")
    Handler.drafts = drafts
    try:
        srv = http.server.ThreadingHTTPServer(("127.0.0.1", a.port), Handler)
    except OSError as e:
        sys.exit(f"Порт {a.port} занят ({e.strerror}): возможно, это стенд другого агента. Возьмите другой: --port {a.port + 1}")
    print(f"Стенд: http://127.0.0.1:{a.port}  черновики: {drafts}", flush=True)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
