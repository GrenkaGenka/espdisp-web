#!/usr/bin/env python3
"""Запуск браузерной трансляции espdisp: раздаёт страницу на localhost и открывает страницу в браузере по умолчанию (--chromium — в Chrome/Edge).

  python start_web.py                # macOS/Linux: python3 start_web.py; в Windows — двойной щелчок по файлу
  python start_web.py --port 8800 --no-open

Файл самодостаточный: страница (web/index.html, espd.js, encoder.js) вшита внутрь. Нужен только Python 3.8+
(стандартная библиотека), venv, пакеты и папка web/ не нужны. Если рядом лежит web/ (разработка в проекте) —
берётся она; вшитую копию обновляет tools/embed_web.py.
Страница одним файлом (tools/build_web_single.py -> espdisp_web.html) — для правки и отладки вне проекта:
положить рядом с этим скриптом (берётся первой) или указать --page путь/espdisp_web.html; правки видны по F5.
Web Serial есть только в Chromium-браузерах (Chrome, Edge) и только на https/localhost; ES-модули страницы
не грузятся с file://, поэтому нужен локальный сервер. Если сервер на этом порту уже запущен — просто открываем страницу.

Wi-Fi: браузер не умеет UDP, поэтому сервер работает мостом — страница шлёт пакеты ESPD по WebSocket (/ws),
сервер пересылает их плате по UDP и возвращает ответы. /api/discover ищет платы в сети (широковещательный HELLO).
Мост принимает подключения только от этой страницы (Origin) и шлёт только на адреса локальной сети.
"""

import argparse
import base64
import hashlib
import http.server
import ipaddress
import json
import os
import pathlib
import select
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import webbrowser
import zlib

WEB_DIR = pathlib.Path(__file__).resolve().parent / "web"  # если есть — приоритетнее вшитой копии
PAGE = pathlib.Path(__file__).resolve().parent / "espdisp_web.html"  # страница одним файлом — приоритетнее всего; --page
UDP_PORT = 5005  # = ESPD_UDP_PORT в reference/proto.h (include/proto.h прошивки)
HOSTNAME = "espdisp.local"

# ---------- протокол ESPD: ровно столько, сколько нужно для поиска (пара к reference/proto.h) ----------

HDR = struct.Struct("<2sBBHBBHHHHBBHI")  # ESPD v2, 24 байта
CAPS_FMT = struct.Struct("<HHBBBBI24s16s")
HELLO_T, CAPS_T, FRAME_T = 1, 2, 3


def build_hello():
    body = HDR.pack(b"ED", 2, HELLO_T, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)
    return body + struct.pack("<I", zlib.crc32(body) & 0xFFFFFFFF)


def parse_caps(data):
    if len(data) < HDR.size + CAPS_FMT.size + 4:
        return None
    body, crc = data[:-4], struct.unpack("<I", data[-4:])[0]
    if zlib.crc32(body) & 0xFFFFFFFF != crc or body[:2] != b"ED" or body[3] != CAPS_T:
        return None
    w, h, rot, _m, _b, pace, _mp, prof, fw = CAPS_FMT.unpack(body[HDR.size: HDR.size + CAPS_FMT.size])
    cs = lambda b: b.split(b"\0")[0].decode("utf-8", "replace")  # noqa: E731
    return {"width": w, "height": h, "rotation": rot, "profile": cs(prof), "firmware": cs(fw), "udp_pace": pace}


def pause(s):
    """Пауза с точностью ~0.1 мс: sleep на основную часть, остаток — ожиданием (sleep на Windows ~1 мс)."""
    end = time.perf_counter() + s
    if s > 0.0015:
        time.sleep(s - 0.0015)
    while time.perf_counter() < end:
        pass


def is_lan(ip):
    try:
        a = ipaddress.ip_address(ip)
    except ValueError:
        return False
    return a.version == 4 and (a.is_private or a.is_link_local) and not a.is_loopback


def local_ipv4():
    ips = set()
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ips.add(info[4][0])
    except OSError:
        pass
    try:  # адрес интерфейса маршрута по умолчанию (пакеты не уходят — UDP connect только выбирает маршрут)
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("192.0.2.1", 9))
        ips.add(s.getsockname()[0])
        s.close()
    except OSError:
        pass
    return sorted(ip for ip in ips if is_lan(ip))


def resolve(name, timeout=1.5):
    """gethostbyname с ограничением времени (mDNS-имя может долго не разрешаться)."""
    out = {}

    def work():
        try:
            out.setdefault("ip", socket.gethostbyname(name))
        except OSError:  # имя не разрешается: плата не в сети или её радио выключено (режим USB)
            pass

    t = threading.Thread(target=work, daemon=True)
    t.start()
    t.join(timeout)
    return out.get("ip")


def discover(timeout=1.2):
    """Платы в локальной сети: HELLO на широковещательные адреса каждого интерфейса + espdisp.local.
    Возвращает [{ip, firmware, profile, width, height, rotation, name?}]."""
    hello, socks = build_hello(), []
    targets = ["255.255.255.255"]
    mdns_ip = resolve(HOSTNAME)
    for ip in local_ipv4() or ["0.0.0.0"]:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            s.bind((ip, 0))  # через этот интерфейс (Windows шлёт 255.255.255.255 только в один)
            dsts = targets + ([ip.rsplit(".", 1)[0] + ".255"] if ip != "0.0.0.0" else [])
            if mdns_ip and is_lan(mdns_ip):
                dsts.append(mdns_ip)
            for d in dsts:
                try:
                    s.sendto(hello, (d, UDP_PORT))
                except OSError:
                    pass
            socks.append(s)
        except OSError:
            continue
    found, end = {}, time.time() + timeout
    while socks and time.time() < end:
        r, _, _ = select.select(socks, [], [], max(0.0, end - time.time()))
        for s in r:
            try:
                data, (ip, _p) = s.recvfrom(2048)
            except OSError:
                continue
            caps = parse_caps(data)
            if caps and is_lan(ip):
                found[ip] = {"ip": ip, **caps, **({"name": HOSTNAME} if ip == mdns_ip else {})}
    for s in socks:
        s.close()
    return sorted(found.values(), key=lambda d: d["ip"])


# ---------- WebSocket (RFC 6455, только то, что нужно мосту) ----------

WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"


class WsClosed(Exception):
    pass


def ws_read(rfile):
    """Одно сообщение: (opcode, payload). Склеивает продолжения, снимает маску клиента."""
    msg, op0 = b"", None
    while True:
        hdr = rfile.read(2)
        if len(hdr) < 2:
            raise WsClosed
        fin, op = hdr[0] & 0x80, hdr[0] & 0x0F
        n = hdr[1] & 0x7F
        if n == 126:
            n = struct.unpack(">H", rfile.read(2))[0]
        elif n == 127:
            n = struct.unpack(">Q", rfile.read(8))[0]
        mask = rfile.read(4) if hdr[1] & 0x80 else b""
        data = rfile.read(n)
        if len(data) < n:
            raise WsClosed
        if mask:  # XOR целым числом — в разы быстрее побайтового цикла
            k = (mask * (n // 4 + 1))[:n]
            data = (int.from_bytes(data, "little") ^ int.from_bytes(k, "little")).to_bytes(n, "little")
        if op >= 0x8:  # управляющие кадры не фрагментируются и могут идти между частями сообщения
            return op, data
        if op0 is None:
            op0 = op
        msg += data
        if fin:
            return op0, msg


def ws_frame(op, payload=b""):
    n = len(payload)
    if n < 126:
        hdr = struct.pack("!BB", 0x80 | op, n)
    elif n < 65536:
        hdr = struct.pack("!BBH", 0x80 | op, 126, n)
    else:
        hdr = struct.pack("!BBQ", 0x80 | op, 127, n)
    return hdr + payload


# ---------- вшитая страница (генерируется tools/embed_web.py, руками не править) ----------

# <<EMBED
ASSETS = {
    "index.html": (
        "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"
        "cWuLfnSGaz348f8BCWzzoA=="
    ),
    "espd.js": (
        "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"
    ),
    "encoder.js": (
        "eNptUtGO0kAUfd+Ef7jLU0m6BX0yEEwW1I0mRrNZ44PxYRamUC1taYcthG3CLuoLRqPxL3whG3BZQDbZL5j5Bb/EezusQjRpO7d3"
        "7pxz7rmTz8OT5w8P9uRcruREztQA1ws5lj/lTE5BXsBLP3zLwyJgZgxypc4woBL6LkFeY+ocwzlW13zvhIfiyK+4/jHIH3Kivqhz"
        "uPkurwlXnVGl+nyzAAoxldKoD2pkZnbyeUACNQT1DuE0x0peoQTEXmDpBNcZGMSI0Tillgv1UV5qyQg+pX8El0tShQQzpMf9sXqv"
        "K9QobW4ql2qoPuVgUxhxzQCjsbxCgKkaqBH8GnyDVOgleYHIUzlXQ5Q3UUNLi/6K4OhdEfpO3YTYhKYJbRMCp8vdqAj7Ych6lY5t"
        "8xAODyr7SQmR1Gjr0JuAN7YqTWhFCeJndlwuoMa8ExZBGbyO65pQE911XKKKiLu25XstHkWswXGHRT2vBkYf6kwwZID/6IIEkhyU"
        "70M/swM0uEiAKODhgIe2H7aYV+OW58dGrkQFjg3G7lrG6elakBU7ddGE3XIZ4o1skzuNpkjTzZzGh40WeAzPbDuqhZx71TRrkDbN"
        "A+vm1lANLqq+J3hXGNm79ayJvcSO6x5yVn8U8naHe8LtFUGEHY7tpAhJ2o/oWkFHPG6hIQ/QBINYt/9eOJ64V3VZK+D11HhDG5PT"
        "VuFSwEdjanuO6VKjuzFzbkdibd14dFz0Al6ErENUeZoqam53mOsIlNmGPNwpFG6ValQq+oNKFBb7ew3W7qcTDvxIPNUzNvRI6Shd"
        "lOK/Q4M9mmZiwisqek0wCb6/AQPnqu8="
    ),
}
# EMBED>>

CONTENT_TYPES = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8"}


def load_asset(name):
    """Байты файла страницы: страница одним файлом, web/ рядом или вшитая копия. None — нет такого файла."""
    if PAGE.is_file():
        return PAGE.read_bytes() if name == "index.html" else None
    if (WEB_DIR / "index.html").is_file():
        f = (WEB_DIR / name).resolve()
        return f.read_bytes() if f.is_file() and WEB_DIR.resolve() in f.parents else None
    blob = ASSETS.get(name)
    return zlib.decompress(base64.b64decode(blob)) if blob else None


# ---------- HTTP ----------


class Server(http.server.ThreadingHTTPServer):
    # HTTPServer включает SO_REUSEADDR, а в Windows это даёт второму процессу слушать тот же порт —
    # повторный запуск не замечал работающий сервер. Без него занятый порт даёт OSError.
    allow_reuse_address = sys.platform != "win32"
    daemon_threads = True


class Handler(http.server.BaseHTTPRequestHandler):

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")  # правки страницы видны без жёсткой перезагрузки
        super().end_headers()

    def log_message(self, fmt, *args):
        pass

    def _origin_ok(self):
        # WebSocket не ограничен CORS: без проверки любой открытый сайт мог бы слать UDP через этот мост
        port = self.server.server_address[1]
        return self.headers.get("Origin") in (f"http://localhost:{port}", f"http://127.0.0.1:{port}")

    def _json(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        url = urllib.parse.urlsplit(self.path)
        if url.path == "/api/discover":
            return self._json(200, {"devices": discover(), "local": local_ipv4()})
        if url.path == "/ws":
            return self._bridge(urllib.parse.parse_qs(url.query))
        name = urllib.parse.unquote(url.path).lstrip("/") or "index.html"
        data = load_asset(name)
        if data is None:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", CONTENT_TYPES.get(pathlib.PurePosixPath(name).suffix, "application/octet-stream"))
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def _bridge(self, q):
        if not self._origin_ok() or self.headers.get("Upgrade", "").lower() != "websocket":
            # статус — только ASCII (строка статуса HTTP в latin-1), пояснение — в теле
            return self.send_error(403, "Forbidden", "мост принимает подключения только от страницы espdisp")
        host = (q.get("host") or [""])[0].strip()
        ip = host if is_lan(host) else (resolve(host) if host.endswith(".local") else None)
        if not ip or not is_lan(ip):
            return self.send_error(400, "Bad Request", f"не адрес локальной сети: {host!r}")

        key = self.headers.get("Sec-WebSocket-Key", "")
        accept = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
        self.send_response(101)
        self.send_header("Upgrade", "websocket")
        self.send_header("Connection", "Upgrade")
        self.send_header("Sec-WebSocket-Accept", accept)
        self.end_headers()
        self.wfile.flush()
        self.close_connection = True

        udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        udp.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 20)
        udp.connect((ip, UDP_PORT))
        udp.settimeout(0.5)
        lock, stop = threading.Lock(), threading.Event()
        # Темп фрагментов FRAME (CAPS.udp_pace) выдерживает мост, а не страница: таймеры фоновой вкладки
        # Chrome урезает до раза в секунду и реже — кадр уходил секундами, поток падал до 0 fps
        udp_pace = [0]

        def send_ws(op, payload=b""):
            with lock:
                self.connection.sendall(ws_frame(op, payload))

        def udp_to_ws():
            while not stop.is_set():
                try:
                    data = udp.recv(2048)
                except socket.timeout:
                    continue
                except OSError:  # ICMP «порт недоступен» и т. п. — плата перезагружается; не рвём мост
                    time.sleep(0.05)
                    continue
                caps = parse_caps(data)
                if caps:
                    udp_pace[0] = caps["udp_pace"]
                try:
                    send_ws(0x2, data)
                except OSError:
                    break
            stop.set()

        print(f"[web] Wi-Fi мост: страница <-> {ip}:{UDP_PORT}" + (f" ({host})" if host != ip else ""))
        send_ws(0x1, json.dumps({"ip": ip}).encode())  # первым сообщением — куда подключились
        th = threading.Thread(target=udp_to_ws, daemon=True)
        th.start()
        try:
            while not stop.is_set():
                op, data = ws_read(self.rfile)
                if op == 0x2:  # один бинарный кадр = одна датаграмма ESPD (страница сама режет кадры на фрагменты)
                    group, frag = udp_pace[0] & 0x0F, data[6] if len(data) >= HDR.size else 0
                    if group and frag and frag % group == 0 and data[3] == FRAME_T:
                        pause((udp_pace[0] >> 4) / 1000)
                    try:
                        udp.send(data)
                    except OSError:
                        pass
                elif op == 0x9:
                    send_ws(0xA, data)
                elif op == 0x8:
                    try:
                        send_ws(0x8, data[:2])
                    except OSError:
                        pass
                    break
        except (WsClosed, OSError, struct.error):
            pass
        finally:
            stop.set()
            th.join(1)
            udp.close()
            print(f"[web] Wi-Fi мост к {ip} закрыт")


# ---------- запуск ----------


def chromium_candidates():
    """Пути/команды Chrome и Edge для текущей ОС (в порядке предпочтения)."""
    if sys.platform == "win32":
        roots = [os.environ.get(k) for k in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA")]
        rel = [r"Google\Chrome\Application\chrome.exe", r"Microsoft\Edge\Application\msedge.exe"]
        return [os.path.join(r, p) for p in rel for r in roots if r]
    if sys.platform == "darwin":
        return ["/Applications/Google Chrome.app", "/Applications/Microsoft Edge.app", "/Applications/Chromium.app"]
    return [shutil.which(n) for n in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser",
                                      "microsoft-edge") if shutil.which(n)]


def open_page(url, chromium=False):
    """По умолчанию — браузер, выбранный в системе; chromium=True — принудительно Chrome/Edge."""
    if not chromium:
        print("[web] открываю в браузере по умолчанию")
        webbrowser.open(url)
        return
    for c in chromium_candidates():
        if not os.path.exists(c):
            continue
        try:
            if sys.platform == "darwin":
                subprocess.Popen(["open", "-a", c, url])
            else:
                subprocess.Popen([c, url])
            print(f"[web] открываю в {pathlib.Path(c).stem}")
            return
        except OSError:
            continue
    print("[web] Chrome/Edge не найдены — открываю браузер по умолчанию (Web Serial нужен Chromium)")
    webbrowser.open(url)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-open", action="store_true", help="не открывать браузер")
    ap.add_argument("--chromium", action="store_true",
                    help="открыть в Chrome/Edge, а не в браузере по умолчанию (USB через Web Serial есть только там)")
    ap.add_argument("--discover", action="store_true", help="только найти платы в сети и выйти")
    ap.add_argument("--page", type=pathlib.Path, metavar="FILE",
                    help="раздавать страницу одним файлом (tools/build_web_single.py) вместо web/ и вшитой")
    args = ap.parse_args()
    global PAGE
    if args.page:
        if not args.page.is_file():
            sys.exit(f"[web] нет файла {args.page}")
        PAGE = args.page.resolve()
    if args.discover:
        devs = discover()
        print(f"[web] интерфейсы: {', '.join(local_ipv4()) or 'нет'}")
        for d in devs:
            print(f"  {d['ip']:<15} {d['firmware']}, {d['profile']} {d['width']}x{d['height']}" + (f"  ({d['name']})" if "name" in d else ""))
        if not devs:
            print("  плат не найдено (плата в той же сети? Wi-Fi задан? — блок «Wi-Fi платы» на странице, плата по USB)")
        return
    if not ASSETS and not (WEB_DIR / "index.html").is_file():
        sys.exit("[web] в файле нет вшитой страницы — запустите tools/embed_web.py")

    url = f"http://localhost:{args.port}/"
    try:
        srv = Server(("127.0.0.1", args.port), Handler)
    except OSError:
        # порт занят — скорее всего, сервер уже запущен из другого окна
        print(f"[web] порт {args.port} занят — сервер, видимо, уже работает; открываю {url}")
        if not args.no_open:
            open_page(url, args.chromium)
        return

    source = ("файл " + str(PAGE) if PAGE.is_file() else
              "папка " + str(WEB_DIR) if (WEB_DIR / "index.html").is_file() else "вшитая страница")
    print(f"[web] {url}  ({source})")
    print("[web] Не закрывайте это окно, пока идёт трансляция. Ctrl+C — выход.")
    if not args.no_open:
        open_page(url, args.chromium)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n[web] остановлено")
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
