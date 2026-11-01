#!/usr/bin/env python3
"""Запуск браузерной трансляции espdisp: раздаёт страницу на localhost и открывает страницу в браузере по умолчанию (--chromium — в Chrome/Edge).

  python start_web.py                # macOS/Linux: python3 start_web.py; в Windows — двойной щелчок по файлу
  python start_web.py --port 8800 --no-open

Файл самодостаточный: страница (web/index.html, espd.js, scenes.js, encoder.js) вшита внутрь. Нужен только Python 3.8+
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
    ),
    "espd.js": (
        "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"
    ),
    "scenes.js": (
        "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"
        "euHtZcWOSZw/2z/zxqDlz77Xuz3qfQsr115O9txcRKWRIyrU9xkFauMivq/puplQ8LkTo+QvGs1lbv7lXpukz0b38xIfOdea7iev"
        "zHvxKYRkyNfRDDMsl4lpNTIMl8WMYwbfzG5x+c0RzxbML3ipufCOMDcc/kc8EIvjQk9fdEi4n0vYc6/wa63Kpr2T9rjKde2Ndivz"
        "TYyXm3yTIyHgp4zjbrCp3ulG7SIyL95rdbAYHT/K54LuzLk3+EJH+BcBGxkWPyVOFfhh5nWOlRleaHvho3kmLgMtDp02JvTaBt8Z"
        "wnBhMQuKsBU0SXjEVWUKVg+UW0QBP+2kKQ4KdsYzFo4TUz8hPxMJulCjgPjczEx1ZkZgtlcryb8oHGWk/yKoyqbDNLzFF2Em8Ya9"
        "mcCSZHYlilDn3KjeDqqygXEtw3plju9DWS9XHFS+17sCQFKmuzJuXIaSCBRbcMgoGhbBxSS9CMPkvOIdv70RTNzKCJZxeHMB3HTg"
        "uoRt2jnxuzC5rkRubj1Bt9R7XdMBTfZEWblXhcj70/H7r37522QNd8G2Vd2P6uuEeb2Ykvyp+H45spVzCX9S1uGYYy/JmU5RlJhz"
        "WTt9YS5ZaqvzYaDKYd4Woe64geXHpZPfk9NFRjwkN1z7P+e8l3iJYqANzLiQ9Xv0/E+e3qpM8f8L7yS6SKp2qXDywkIKu1Pzz16O"
        "4KSE8EdHwPCpucxku5SSthrfhXSYFpSl43z5VM28rla2DAfdXs2+mCiWRjr4rl1qOldvgJSEHDEAuWtudmX5P3VXZz25Gtbyi7DV"
        "yXsecECIyb/Z67UDv5uo5F73sGJgQj7jML7wIXcmh+t/huZeO3qULkbcxciMQ7xgxVaapUr9Xj/vFcOg3/ZJjM7emCUzBbfiFdRQ"
        "+7v1pFyBYq6rjK9hdK9n32EnbVXdlkP7P49TTVKeYiosFYtllS/H974j+v0FLi/4nY6x668K7BnPntybIJ8d4Dt43kfWE7zK6euC"
        "JLlo4kJMoo/jimtzWvlj80WHFwcP+L4FJw8GbuvPpnWvb+unzlNXQ7oeaucimfpGyI5/xxXt3qDZaiTNdns1jOcmb0tq4aa1Dp2L"
        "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"
    ),
    "encoder.js": (
        "eNqFVNFuEkEUfW/Sf7jt05JsAU1MDASTtmqjidE0NT4YH7YwwOqyu+zOCqRdU0DbB0wbjX/hCzZgKdA26RfM/IJf4r0zWwu1xgTY"
        "4e6Zc869Z2czGXj64tHGihiLczEQI7mH12PRF2diJIYgjuGVF7xjQQ6w0gdxLtu4IAj9TkFcYKmDyzGii577ngV8y1tzvG0QP8VA"
        "fpEduPwuLohXtgkpjy4nQEssKRm5L3vm4kImAygguyA/Ip3WOBenaAG5Jwgd4HUEBiniqq+kxUR+FifaMpIP6T+Siym5QoERyuP9"
        "vvykEbKnmhuKqezKwxTMGiOtEeCqL06RYCj3ZA9+7X0DZfSEZoHMQzGWXbQ3kN20Nv0VyXF2OdixSyY0TKiaUDfBt5vMCXOwGgRW"
        "ay0ql1kAmxtrq3EemWRvbtNbn1XmkCbUwljzK0DoMOZjBlPZjrWnGZs0zX00dpYDFcYxFju0LwZ5QAC8d6IpFEMaPSex3mwXGxti"
        "BnoLDuwQR9aWRybQxMX4v/Eox8a/BmaqhK8tfbiHfvA5O0PFDmHHZAItjeTRjclf42Q3lSOSPhrr4aY5DYQjEAiLgAP1BKt0+yr3"
        "Cd37IXs42cUFh3EoWu57K4QCuJHjmFDkzWSdJ0TInHLac2ssDK0KwztW2HKLYOxAyeIWZge3JJ6EBTHEKSg8gJ3FBQC7DIYuLxUK"
        "ELklVrZdVkohRcj4ll1jXsQNQ21Qqr4X8mda1yAZJEuIU3kIGI8CNw8xUeOhCznwLNrzWVD2gprlFlna9RpGKn+lvZQ0urubtJxu"
        "2CVeVW4aM9UqsytVrsrVlLYOM0NiDXheLofFgDF3XVUN6l7rQDK+hKrC+LrnctbkxvLd0rKJrTZsx9lkVulxwOoRc7nTygEPIobN"
        "KQbdD2+m/Yg/qWHrD3HMBqnO/3tpu/z+umPVfFZSh8bQo0/pMPCSxY/m1OPZphcS5tew7KvQ03NvKxwyb/ksB8s2SWXoRKLnemQ5"
        "NkebdcjAnWz2yqlmJdAfVpJIW9dHOJn+rWnqE0+HPPd3aLBCacYmvCbQG6KJ8fsbtt6coA=="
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
