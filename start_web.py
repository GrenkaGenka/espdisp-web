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
не грузятся с file://, поэтому нужен локальный сервер. Перед запуском останавливаются прежние копии этого сервера
(процессы Python с этим же файлом — забытое окно, другая папка, старая версия): иначе они держат порт и отдают старую
страницу. --keep-others — не трогать их: если порт занят, просто открыть страницу.

Wi-Fi: браузер не умеет UDP, поэтому сервер работает мостом — страница шлёт пакеты ESPD по WebSocket (/ws),
сервер пересылает их плате по UDP и возвращает ответы. /api/discover ищет платы в сети (широковещательный HELLO).
Мост принимает подключения только от этой страницы (Origin) и шлёт только на адреса локальной сети.

Сцены «Сейчас играет» и «Уведомления»: /api/events (Server-Sent Events) отдаёт странице данные ПК, /api/cover?id= — обложку
текущего трека. Windows: PyWinRT (необязательный пакет, без него источники просто недоступны), macOS: AppleScript и база
Notification Center (нужен Full Disk Access). Только для страницы: проверяются Host, Origin и Sec-Fetch-Site.
"""

import argparse
import base64
import collections
import hashlib
import http.server
import importlib
import inspect
import ipaddress
import json
import os
import pathlib
import plistlib
import queue
import re
import select
import shutil
import signal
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
        "//vwYh+bSwP3TOoRo2D8X9iXp8M="
    ),
    "scenes.js": (
        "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"
        "jTi/oTshTgPSMGA0hXHRBdRjWBg9kDzLmBpnpFA7rT9xaM0jr1snF0xcOpf6Vrr1xICdJ1u2P2MkD2ogeEZSFmeJ2uynVGR6GjHD"
        "bj+PG92rCzf+9XrJ3zOw3P6z2GgTmA2TGlIqyu/HEl7aOe4m6K0m1a6+rVJk3rV1qlkZci+9RvVfg6eib2WckmU4wrnQFl4KPRfD"
        "uUkuhtq/v3Ryau9C36fQ8yXMWfQqc8RAWTgDtsfiiRI+qsvcJTOk+S2Ripe82kzKPiSeZjwcN31ki89jFwIPFgqJdcBRSnGhQM8n"
        "FP6G7WBGWwqkgI1rOzgRzBaOMJAkuMhVkr3iKm69AzG6KkfURy4SLsk0Ug1AR4h/yTbvqUuER9wfB8Q0uiDMRQG66htjEo0eW9P7"
        "oYFeRPfWOy9ci2Qi2aLBvZvYZlx1NdLwsWLPp2ai/0pjzifbv3WSH4b0xD4XJhnpH8FvbirPM8XLnrP80aOxstk/u5OcVtk8HR85"
        "09uTuciZqiD/frRu4Wrraqv+sqiMYC/7lIi5CuSxigbRQtzgaIo9sAOHP0KlLnhwMUOA6hF3Q53MWtIsiSPYhwG/Jul2owm4nAgl"
        "PxBJJXP8NfL764z+CQn9Tbr9aHSVSqv6eWIufvAuSHiZkFg/oscwGX91SmpoNlJyx5+O5o5XHA9GclPqX62dzSPr+mmbmv983Uus"
        "f7Vmtd9HpJ6H80tp7kmSz7tJ5W2pAAl/U73beegsk3bPZBNzx6sXufyLSXrVW4di2gWHKCpNHuJlGniNzgd81AdrVfV4Sb2IFJQK"
        "+2T+ZpX/yyAkocjFNmbBCsFpJEvUtlhagO1dKtMV53FS1/iicLKEi2qoCsKoSAQBuiSir5edZTGID1Nwk8XSdXJq7H+R0B0OHL+v"
        "g4yS8mL/WqwpOgXZfRUppUK1dmTv3ufYdOVNAYP/LufGvq1cLPf4FN4TpvzwugTuGdWntcjoJNooe/GJm+taFRfpjRp/y7Uhsl02"
        "qnWRpfZ8nRNU4ydXzzub0UjlVyxKSXI8HfIX/wjMFPnaHvBN1JgRbw+WPH7Cibw/MmmYb0u9GChn4RD6BZfNSQIlnfjfsUOJlJ9T"
        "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"
    ),
    "encoder.js": (
        "eNqFVFFv0lAUfudXnO2pJF1BExNTgsk2ddHEaJYZH4wPHdxCtbTQ3g7IVjNAtwfMFo3/whdcwDFgW7JfcO9f8Jd4zm11MGdMCL09"
        "/e73fed8vc3l4OmLRxsrYiIuxFCM5T5eT8RAnIuxGIE4gVd+8I4FJmBlAOJCdnBBEPqfgbjEUheXE0SXfG+HBXzLX3P9bRA/xFB+"
        "ll24+iYuiVd2CCmPr6ZASywpGXkg+3omlwPklz2QH5AtkbgQZ+gAqaeIHOJ1DBoJ4mqglMVUfhKniWPkHtE9cosZmUL+Marj84H8"
        "mCBkX/U2EjPZk0dZmPdFWmPA1UCcIcFI7ss+/Nz/CsrnKY0CmUdiIntobyh7hvL8BblxcibsOmUdmjpUdWjoUHdazA1NWA0Cq70W"
        "2TYLYHNjbTUuIJHsL2x6W2eVBaQOtTBW9Op56DJWxwBmshMnjuZM0igP0Na5CSqJEyx2aV8M8pAA+Ow0oVAMBlpOM73ZLLY1wgSS"
        "LTiuIxxYRx7rQPMWk/+GQ4a1f01LV/FeO3p/D+3gO3aOgl3CTsgDOhrL4xtjv8bJXtYkkgH66uOmBQ2EIxAIi4BD9faqaAcq9Ck9"
        "+y77RibjMg4ly9uxQiiCF7muDiXeSteFTCZkrm34Xo2FoVVhWLfCtlcCbRfKFrcwNbgl6zQniCHOQvEB7GYAHBu0pLpULELklZnt"
        "eKycRYaQ8S2nxvyIa5rCK9G6H/JniaxGKsiV8mYLEDAeBV4BYmTGoxZy4Hk0V2eB7Qc1yysxw/ObWraQKi+lPe7tpd0aTafMq8pL"
        "c65aZU6lylW5mlW+YW48rAnPbTssBYx566qqUedKBdK5pUQVxtd9j7MW15bvlpd1bLPpuO4ms8qPA9aImMfdtgk8iBg2RgSqFd4y"
        "6hF/UsOmH+J8NZJcvHvpePz+umvV6qyszomWzDybpICXPP4UYzKYbfoAYW5Ny/kdtbHwdcLp8nadmbDskFKOziAabkSW63D02IAc"
        "3MnnU5sJKWH+kJKCYV2f2WTst4aYnHA61ObfYcEKpRjr8JpAb5AlLmR+Aeflm5w="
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


# ---------- события: коллекторы данных ПК и шина для SSE ----------
# Страница открывает /api/events (Server-Sent Events). События: status (доступность источника), media («Сейчас играет»),
# notify (одно уведомление), notify-snapshot (последние при подключении, все с initial: true — старые, не новые).
# Коллекторы — потоки-демоны, стартуют при первом запросе и работают дальше. Текст уведомлений и треков в консоль не пишем.

SOURCES = ("media", "notify")
NOTES_KEEP, SNAPSHOT_N = 50, 20
MAC_EPOCH = 978307200  # 2001-01-01 (начало отсчёта времени в macOS) в секундах Unix

# Пакеты PyWinRT на источник: ровно то, что импортирует коллектор (необязательная зависимость)
PYWINRT = {
    "media": ["winrt-runtime", "winrt-Windows.Foundation", "winrt-Windows.Foundation.Collections",
              "winrt-Windows.Media.Control", "winrt-Windows.Storage.Streams"],
    # ApplicationModel нужен ради app_info: без него имя приложения у уведомления не читается
    "notify": ["winrt-runtime", "winrt-Windows.Foundation", "winrt-Windows.Foundation.Collections", "winrt-Windows.ApplicationModel",
               "winrt-Windows.UI.Notifications", "winrt-Windows.UI.Notifications.Management"],
}
FDA_REASON = "нужен Full Disk Access для Python/терминала"
FDA_HINT = ("Системные настройки → Конфиденциальность и безопасность → Полный доступ к диску: "
            "добавьте терминал (или Python), затем перезапустите start_web.py")


class Unavailable(Exception):
    """Источник сейчас недоступен: reason — коротко, hint — что сделать."""

    def __init__(self, reason, hint=""):
        super().__init__(reason)
        self.reason, self.hint = reason, hint


def now_ms():
    return int(time.time() * 1000)


def cover_id(data):
    """Короткий идентификатор обложки — по содержимому; страница перезапрашивает обложку, только когда он сменился."""
    return hashlib.sha1(data).hexdigest()[:12] if data else None


def sniff_image(data):
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png"
    if data[:3] == b"\xff\xd8\xff":
        return "image/jpeg"
    if data[:4] == b"GIF8":
        return "image/gif"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "image/webp"
    if data[:2] == b"BM":
        return "image/bmp"
    return "application/octet-stream"


def blank_media(available=True):
    """available и пустое название — «ничего не играет»; available False — источник недоступен."""
    return {"available": available, "app": "", "title": "", "artist": "", "album": "", "playing": False,
            "position": 0.0, "duration": 0.0, "at": now_ms(), "coverId": None}


def media_changed(prev, cur, jump=2.0):
    """Публиковать ли состояние cur: сменился трек/состояние/обложка, либо позиция ушла от досчитанной на jump с и более
    (перемотка). Просто идущее время событий не плодит: страница досчитывает позицию сама от поля at."""
    if prev is None:
        return True
    if any(prev.get(k) != cur.get(k) for k in ("available", "app", "title", "artist", "album", "playing", "duration", "coverId")):
        return True
    expect = prev["position"] + ((cur["at"] - prev["at"]) / 1000 if prev["playing"] else 0)
    if prev["duration"]:
        expect = min(expect, prev["duration"])
    return abs(cur["position"] - expect) > jump


class Hub:
    """Шина событий. Коллекторы публикуют, у каждого SSE-клиента своя очередь; тут же — последнее состояние
    (оно уходит новому клиенту при подключении) и текущая обложка."""

    def __init__(self):
        self.lock = threading.Lock()
        self.clients = set()
        # starting: коллектор ещё не ответил — страница ждёт, а не пугает «недоступно»
        self.status = {s: {"source": s, "available": False, "reason": "запуск…", "hint": "", "starting": True} for s in SOURCES}
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""

    def _put(self, name, data):  # замок взят
        for q in list(self.clients):
            try:
                q.put_nowait((name, data))
            except queue.Full:  # клиент не читает: отключаем, EventSource переподключится и получит свежий снимок
                self.clients.discard(q)
                while not q.empty():
                    try:
                        q.get_nowait()
                    except queue.Empty:
                        break
                q.put_nowait(None)

    def subscribe(self):
        """(очередь, события для начала): снимок и подписка — под одним замком, ничего не потеряется и не задвоится."""
        q = queue.Queue(maxsize=256)
        with self.lock:
            init = [("status", dict(s)) for s in self.status.values()]
            init.append(("media", dict(self.media)))
            init.append(("notify-snapshot", [dict(n, initial=True) for n in list(self.notes)[-SNAPSHOT_N:]]))
            self.clients.add(q)
        return q, init

    def unsubscribe(self, q):
        with self.lock:
            self.clients.discard(q)

    def set_status(self, source, available, reason="", hint=""):
        st = {"source": source, "available": available, "reason": reason, "hint": hint}
        with self.lock:
            if self.status[source] == st:
                return
            self.status[source] = st
            self._put("status", dict(st))
            if source == "media" and not available and self.media["available"]:
                self.media = blank_media(False)
                self._put("media", dict(self.media))

    def set_cover(self, data):
        """Обложка текущего трека (None — нет). Вызывать до push_media: к моменту события /api/cover уже отдаёт."""
        with self.lock:
            self.cover, self.cover_id = data or b"", cover_id(data)
            return self.cover_id

    def get_cover(self, cid):
        with self.lock:
            return self.cover if cid and cid == self.cover_id else None

    def push_media(self, state):
        with self.lock:
            state["coverId"] = self.cover_id
            if media_changed(self.media, state):
                self.media = state
                self._put("media", dict(state))

    def add_note(self, note):
        with self.lock:
            self.notes.append(note)
            self._put("notify", dict(note))


HUB = Hub()


def sse_bytes(name, data):
    return f"event: {name}\ndata: {json.dumps(data, ensure_ascii=False, separators=(',', ':'))}\n\n".encode()


# --- Windows (PyWinRT) ---


WIN_BROWSERS = (("msedge", "Edge"), ("chrome", "Chrome"), ("firefox", "Firefox"), ("brave", "Brave"), ("opera", "Opera"))


def win_app_label(aumid):
    """Имя приложения из AppUserModelID: «SpotifyAB.SpotifyMusic_zpdnekdrzrea0!Spotify» -> «Spotify», «chrome.exe» -> «chrome»."""
    s = (aumid or "").split("!")[-1]
    if s.lower().endswith(".exe"):
        s = s[:-4]
    for prefix, name in WIN_BROWSERS:  # у браузеров AUMID вида «MSEdge.127.0.0.1_index.html.профиль.Default»
        if s.lower().startswith(prefix):
            return name
    return s.split(".")[-1] or s


def win_note(n, toast_generic):
    """Уведомление WinRT -> наше; None, если текста нет. app_info у некоторых уведомлений бросает исключение — тогда пусто."""
    try:
        binding = n.notification.visual.get_binding(toast_generic)
        texts = [t.text for t in binding.get_text_elements()] if binding else []
    except Exception:
        texts = []
    texts = [t for t in texts if t]
    if not texts:
        return None
    app_id = app = ""
    try:
        app_id = n.app_info.app_user_model_id or ""
        app = n.app_info.display_info.display_name or ""
    except Exception:
        pass
    try:
        t = int(n.creation_time.timestamp() * 1000)
    except Exception:
        t = now_ms()
    return {"id": f"w{n.id}", "appId": app_id, "app": app or win_app_label(app_id), "title": texts[0],
            "body": "\n".join(texts[1:]), "time": t}


async def win_read_bytes(ref, DataReader, limit=8 << 20):
    """Байты потока WinRT (IRandomAccessStreamReference.open_read_async); None — пусто или больше limit."""
    stream = await ref.open_read_async()
    size = int(stream.size)
    if not 0 < size <= limit:
        return None
    reader = DataReader(stream.get_input_stream_at(0))
    await reader.load_async(size)
    buf = bytearray(size)
    reader.read_bytes(buf)
    return bytes(buf)


def win_pick_session(mgr, playing):
    """Сессия для экрана: играющая, а если такой нет — текущая по мнению Windows. Текущей Windows считает ту, с которой
    пользователь работал последней: она может стоять на паузе, пока музыка идёт в другом плеере."""
    def plays(s):
        try:
            return s.get_playback_info().playback_status == playing
        except Exception:
            return False
    cur = mgr.get_current_session()
    if cur is not None and plays(cur):
        return cur
    sessions = list(mgr.get_sessions())
    return next((s for s in sessions if plays(s)), cur if cur is not None else next(iter(sessions), None))


async def win_media_loop(state):
    import asyncio
    from winrt.windows.media.control import (
        GlobalSystemMediaTransportControlsSessionManager as Manager,
        GlobalSystemMediaTransportControlsSessionPlaybackStatus as PStatus)
    from winrt.windows.storage.streams import DataReader
    mgr = await Manager.request_async()
    HUB.set_status("media", True)
    key, tries = None, 0
    while True:
        ses = win_pick_session(mgr, PStatus.PLAYING)
        if ses is None:
            key = None
            HUB.set_cover(None)
            HUB.push_media(blank_media())
            await asyncio.sleep(1)
            continue
        try:
            props = await ses.try_get_media_properties_async()
        except Exception:
            props = None
        app = win_app_label(ses.source_app_user_model_id)
        title, artist, album = ((props.title or ""), (props.artist or ""), (props.album_title or "")) if props else ("", "", "")
        k = (app, title, artist, album)
        if k != key:
            key, tries = k, 0
            HUB.set_cover(None)
        # обложка приходит не всегда сразу вместе с названием (браузеры, Spotify): повторить несколько опросов
        if props and props.thumbnail and HUB.cover_id is None and tries < 6:
            tries += 1
            try:
                HUB.set_cover(await win_read_bytes(props.thumbnail, DataReader))
            except Exception:
                pass
        s = {"available": True, "app": app, "title": title, "artist": artist, "album": album, "playing": False,
             "position": 0.0, "duration": 0.0, "at": now_ms()}
        try:
            s["playing"] = ses.get_playback_info().playback_status == PStatus.PLAYING
            tl = ses.get_timeline_properties()
            start = tl.start_time.total_seconds()
            pos = tl.position.total_seconds() - start
            s["duration"] = round(max(0.0, tl.end_time.total_seconds() - start), 1)
            if s["playing"]:  # позиция снята в last_updated_time; у приложений без таймлайна там 0001 год — не досчитываем
                age = time.time() - tl.last_updated_time.timestamp()
                if 0 <= age < 3600:
                    pos += age
            s["position"] = round(min(max(0.0, pos), s["duration"]) if s["duration"] else max(0.0, pos), 1)
        except Exception:
            pass
        HUB.push_media(s)
        await asyncio.sleep(1)


async def win_notify_loop(state):
    import asyncio
    from winrt.windows.ui.notifications import KnownNotificationBindings, NotificationKinds
    from winrt.windows.ui.notifications.management import UserNotificationListener, UserNotificationListenerAccessStatus
    lst = UserNotificationListener.current
    if not state.get("asked"):
        state["asked"] = True
        try:
            await lst.request_access_async()
        except Exception:
            pass
    toast = KnownNotificationBindings.toast_generic
    seen = state.get("seen")  # None — первый опрос: то, что уже лежит в центре уведомлений, не «новое»
    while True:
        if lst.get_access_status() != UserNotificationListenerAccessStatus.ALLOWED:
            HUB.set_status("notify", False, "нет доступа к уведомлениям",
                           "Параметры → Конфиденциальность → Уведомления: разрешить доступ к уведомлениям")
            await asyncio.sleep(5)
            continue
        HUB.set_status("notify", True)
        cur = {n.id: n for n in await lst.get_notifications_async(NotificationKinds.TOAST)}
        first = seen is None
        fresh = sorted((n for i, n in cur.items() if i not in (seen or ())), key=lambda n: (n.creation_time, n.id))
        for n in fresh:
            note = win_note(n, toast)
            if note:
                if first:
                    note["initial"] = True
                HUB.add_note(note)
        seen = state["seen"] = set(cur)
        await asyncio.sleep(1.5)


# --- macOS ---


def mac_abs_ms(t):
    """Время macOS (секунды с 2001-01-01) -> миллисекунды Unix."""
    return int((float(t) + MAC_EPOCH) * 1000)


MAC_NAMES = {"com.apple.mobilesms": "Сообщения", "com.apple.mail": "Почта", "com.apple.ical": "Календарь",
             "com.apple.reminders": "Напоминания", "com.apple.facetime": "FaceTime", "com.tinyspeck.slackmacgap": "Slack",
             "ru.keepcoder.telegram": "Telegram", "com.hnc.discord": "Discord", "net.whatsapp.whatsapp": "WhatsApp"}


def mac_app_name(ident):
    """Идентификатор пакета -> имя: известные по таблице, остальные — последняя часть («com.foo.Bar» -> «Bar»)."""
    ident = ident or ""
    return MAC_NAMES.get(ident.lower()) or ident.split(".")[-1] or ident


def mac_record(rec_id, ident, data, delivered, now=None):
    """Строка таблицы record базы Notification Center -> уведомление; None, если текста нет или plist не разобрался."""
    try:
        req = plistlib.loads(bytes(data)).get("req") or {}
    except Exception:
        return None
    title, sub, body = (str(req.get(k) or "") for k in ("titl", "subt", "body"))
    if not (title or sub or body):
        return None
    ident = ident or ""
    t = mac_abs_ms(delivered) if delivered else (now or now_ms())
    return {"id": f"m{rec_id}", "appId": ident, "app": mac_app_name(ident), "title": title or sub,
            "body": "\n".join(x for x in ((sub if title else ""), body) if x), "time": t}


def mac_db_candidates():
    paths = [pathlib.Path.home() / "Library/Group Containers/group.com.apple.usernoted/db2/db"]  # macOS 15+
    try:
        r = subprocess.run(["getconf", "DARWIN_USER_DIR"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=5)
        d = r.stdout.decode().strip()
        if d:
            paths.append(pathlib.Path(d) / "com.apple.notificationcenter/db2/db")
    except (OSError, subprocess.SubprocessError):
        pass
    return paths


def mac_pick_db(paths, stat=os.stat):
    """(путь, отказано): первая существующая база; отказано — к какой-то из баз нет доступа (Full Disk Access)."""
    denied = False
    for p in paths:
        try:
            stat(p)
            return p, denied
        except PermissionError:
            denied = True
        except OSError:
            pass
    return None, denied


MAC_NOTE_SQL = ("SELECT r.rec_id, a.identifier, r.data, r.delivered_date FROM record r "
                "LEFT JOIN app a ON a.app_id = r.app_id WHERE r.rec_id > ? ORDER BY r.rec_id")


def mac_notify_loop(state):
    import sqlite3
    path, denied = mac_pick_db(mac_db_candidates())
    if not path:
        raise Unavailable(FDA_REASON, FDA_HINT) if denied else Unavailable("база уведомлений не найдена")
    try:
        db = sqlite3.connect("file:" + urllib.parse.quote(str(path)) + "?mode=ro", uri=True, timeout=2)
        db.execute("SELECT 1 FROM record LIMIT 1")
    except (sqlite3.OperationalError, PermissionError) as e:
        if isinstance(e, PermissionError) or "unable to open" in str(e) or "not authorized" in str(e):
            raise Unavailable(FDA_REASON, FDA_HINT)
        raise
    HUB.set_status("notify", True)
    try:
        while True:
            first = "rec" not in state
            rows = db.execute(MAC_NOTE_SQL, (state.get("rec", 0),)).fetchall()
            state["rec"] = rows[-1][0] if rows else state.get("rec", 0)
            for row in rows[-SNAPSHOT_N:] if first else rows:
                note = mac_record(*row)
                if note:
                    if first:
                        note["initial"] = True
                    HUB.add_note(note)
            time.sleep(2)
    finally:
        db.close()


# Только Spotify, Music и Chrome и только когда уже запущены (pgrep): сам скрипт приложение запускать не должен
# Chrome: вкладки опрашиваются через AppleScript (navigator.mediaSession), для этого в меню Chrome
# «Вид → Разработчикам → Разрешить JavaScript из событий Apple» должно быть включено (иначе ошибка 12).
# Позиция: у большинства сайтов — currentTime/duration первого audio/video; Яндекс Музыка играет не через них, у неё
# время только в ползунке плеера (input[type=range], max — длительность в секундах), поэтому запасной вариант — он.
CHROME_JS = ("(function(){var s=navigator.mediaSession;if(!s||!s.metadata)return '';var m=s.metadata,"
             "l=[].slice.call(document.querySelectorAll('audio,video')),e=l.filter(function(x){return !x.paused})[0]||l[0],"
             "g=String.fromCharCode(31),a=m.artwork&&m.artwork.length?new URL(m.artwork[m.artwork.length-1].src,location.href).href:'',"
             "p=s.playbackState!=='none'?s.playbackState:(e&&!e.paused?'playing':'paused'),"
             "t=e&&isFinite(e.duration)&&e.duration>0?e.currentTime:-1,d=t<0?0:e.duration;"
             "if(t<0){var r=[].slice.call(document.querySelectorAll('input[type=range]')).filter(function(x){"
             "return +x.max>1&&!/volume/i.test(x.className)}).sort(function(x,y){"
             "return /timecode|progress|seek/i.test(y.className)-/timecode|progress|seek/i.test(x.className)})[0];"
             "t=r?+r.value:0;d=r?+r.max:0}"
             "return [p,m.title,m.artist,m.album,t,d,a].join(g)})()")
MAC_PLAYERS = {
    "Spotify": ['tell application "Spotify"', 'if player state is stopped then return ""', "set t to current track",
                "set us to character id 31",
                "return (player state as text) & us & (name of t) & us & (artist of t) & us & (album of t) & us"
                " & (player position as text) & us & ((duration of t) as text) & us & (artwork url of t)", "end tell"],
    "Music": ['tell application "Music"', 'if player state is stopped then return ""', "set t to current track",
              "set us to character id 31",
              "return (player state as text) & us & (name of t) & us & (artist of t) & us & (album of t) & us"
              ' & (player position as text) & us & ((duration of t) as text) & us & ""', "end tell"],
    "Google Chrome": ['tell application "Google Chrome"', 'set best to ""', "repeat with w in windows", "repeat with t in tabs of w",
                      'if (URL of t) starts with "http" then', "try", f'set r to execute t javascript "{CHROME_JS}"',
                      'if r is not missing value and r is not "" then', 'if r starts with "playing" then return r',
                      'if best is "" then set best to r', "end if", "on error number n", "if n is 12 then error number 12",
                      "end try", "end if", "end repeat", "end repeat", "return best", "end tell"],
}


def parse_mac_media(app, out, now=None):
    """Строка osascript («состояние US название US исполнитель US альбом US позиция US длительность US обложка») ->
    состояние media + поле artwork (ссылка); None — не играет/не разобралось. Spotify отдаёт длительность в мс, Music — в с."""
    f = out.strip("\r\n").split("\x1f")
    if len(f) < 6 or not f[1]:
        return None
    try:
        pos, dur = (float(x.replace(",", ".")) for x in f[4:6])  # в русской локали запятая
    except ValueError:
        return None
    if app == "Spotify":
        dur /= 1000
    art = f[6].strip() if len(f) > 6 else ""
    return {"available": True, "app": app, "title": f[1], "artist": f[2], "album": f[3], "playing": f[0].strip().lower() == "playing",
            "position": round(pos, 1), "duration": round(dur, 1), "at": now or now_ms(), "artwork": art if art.startswith("https://") else ""}


def mac_running(name):
    return subprocess.run(["pgrep", "-x", name], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0


def mac_media_loop(state):
    import urllib.request
    while True:
        best = None
        chrome_js_off = False
        for app, lines in MAC_PLAYERS.items():
            if not mac_running(app):
                continue
            r = subprocess.run(["osascript"] + [a for ln in lines for a in ("-e", ln)], stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=20 if app == "Google Chrome" else 8)
            if r.returncode != 0:
                if app == "Google Chrome" and b"(12)" in r.stderr:
                    chrome_js_off = True  # скажем об этом, только если трек не нашёлся в другом плеере
                    continue
                if b"-1743" in r.stderr:  # пользователь отказал в «Автоматизации» (или ещё не отвечал)
                    raise Unavailable("нет разрешения «Автоматизация» для Spotify/Music",
                                      "Системные настройки → Конфиденциальность и безопасность → Автоматизация: "
                                      "разрешить терминалу управлять Spotify/Music")
                continue
            info = parse_mac_media(app, r.stdout.decode("utf-8", "replace"))
            if info and (best is None or (info["playing"] and not best["playing"])):
                best = info
        if best is None and chrome_js_off:
            raise Unavailable("Chrome не отдаёт данные о треке",
                              "в Chrome: меню Вид → Разработчикам → Разрешить JavaScript из событий Apple")
        if best is None:
            state.pop("art", None)
            HUB.set_cover(None)
            HUB.push_media(blank_media())
        else:
            art = best.pop("artwork")
            if art != state.get("art"):
                state["art"] = art
                data = None
                if art:
                    try:
                        with urllib.request.urlopen(art, timeout=5) as resp:
                            data = resp.read(8 << 20)
                    except Exception:
                        pass
                HUB.set_cover(data)
            HUB.push_media(best)
        HUB.set_status("media", True)  # дошли до конца без отказа в «Автоматизации»; повтор того же — пустая операция
        time.sleep(2)


# --- запуск коллекторов ---

_collectors_lock = threading.Lock()
_collectors_started = False


def collector(source, loop, pyw=False):
    """Тело потока коллектора: loop(state) крутится вечно; недоступность и сбои — в status, повтор через несколько секунд.
    state переживает перезапуск цикла (что уже видели). Корутина запускается в собственном цикле asyncio."""
    state = {}
    while True:
        try:
            if inspect.iscoroutinefunction(loop):
                import asyncio
                asyncio.run(loop(state))
            else:
                loop(state)
        except Unavailable as e:
            HUB.set_status(source, False, e.reason, e.hint)
            time.sleep(5)
        except ImportError as e:
            if pyw and isinstance(e, ModuleNotFoundError):
                HUB.set_status(source, False, "нет пакета PyWinRT", "pip install " + " ".join(PYWINRT[source]))
            else:
                HUB.set_status(source, False, "не загрузился " + (e.name or "модуль"))
            time.sleep(15)  # поставили пакет — подхватится без перезапуска сервера
            importlib.invalidate_caches()
        except Exception as e:  # текст исключения может содержать данные — в статус только тип
            HUB.set_status(source, False, "сбой: " + type(e).__name__)
            time.sleep(5)


def start_collectors():
    """Запустить коллекторы один раз — при первом запросе /api/events."""
    global _collectors_started
    with _collectors_lock:
        if _collectors_started:
            return
        _collectors_started = True
    if sys.platform == "win32":
        loops = {"media": (win_media_loop, True), "notify": (win_notify_loop, True)}
    elif sys.platform == "darwin":
        loops = {"media": (mac_media_loop, False), "notify": (mac_notify_loop, False)}
    else:
        for s in SOURCES:
            HUB.set_status(s, False, "пока только Windows и macOS")
        return
    for source, (loop, pyw) in loops.items():
        threading.Thread(target=collector, args=(source, loop, pyw), daemon=True, name=f"collect-{source}").start()
    print(f"[web] события: коллекторы {', '.join(loops)} запущены")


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

    def _local_only(self):
        """Для /api/events и /api/cover: данные ПК (треки, уведомления) не должны уходить чужому сайту. SSE не ограничен CORS,
        как и WebSocket: чужой Origin и межсайтовый запрос отклоняем; Host — против DNS rebinding (чужое имя на 127.0.0.1)."""
        port = self.server.server_address[1]
        if self.headers.get("Host") not in (f"localhost:{port}", f"127.0.0.1:{port}"):
            return False
        if self.headers.get("Origin") is not None and not self._origin_ok():
            return False
        return self.headers.get("Sec-Fetch-Site", "same-origin") in ("same-origin", "none")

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
        if url.path in ("/api/events", "/api/cover"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            if url.path == "/api/events":
                return self._events()
            data = HUB.get_cover((urllib.parse.parse_qs(url.query).get("id") or [""])[0])
            if not data:
                return self.send_error(404)
            self.send_response(200)
            self.send_header("Content-Type", sniff_image(data))
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            return self.wfile.write(data)
        name = urllib.parse.unquote(url.path).lstrip("/") or "index.html"
        data = load_asset(name)
        if data is None:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Type", CONTENT_TYPES.get(pathlib.PurePosixPath(name).suffix, "application/octet-stream"))
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def _events(self):
        """Server-Sent Events: при подключении — status обоих источников, media, notify-snapshot; дальше — что публикуют
        коллекторы. Раз в 15 с комментарий-пинг: так видно оборвавшегося клиента, и прокси не закрывают молчащий поток."""
        q, init = HUB.subscribe()
        start_collectors()
        self.close_connection = True
        try:
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("X-Accel-Buffering", "no")
            self.end_headers()
            self.wfile.write(b"retry: 3000\n\n")
            for name, data in init:
                self.wfile.write(sse_bytes(name, data))
            while True:
                try:
                    item = q.get(timeout=15)
                except queue.Empty:
                    self.wfile.write(b": ping\n\n")
                    continue
                if item is None:
                    break
                self.wfile.write(sse_bytes(*item))
        except OSError:
            pass
        finally:
            HUB.unsubscribe(q)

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


# ---------- прежние копии сервера ----------
# Сервер, запущенный раньше (в забытом окне, из другой папки, старой версии), держит порт и раздаёт старую страницу —
# новый запуск его останавливает. Копия — процесс Python, в командной строке которого этот же файл (по имени).


def is_duplicate(cmd, name):
    """Командная строка cmd — запуск скрипта name интерпретатором Python (путь и кавычки любые)."""
    cmd = cmd or ""
    if "python" not in cmd.lower():
        return False
    return re.search(r'(^|[\\/\s"\'])' + re.escape(name) + r'(?=["\'\s]|$)', cmd, re.I) is not None


def parse_process_list(text):
    """Строки «PID<таб или пробел>командная строка» -> [(pid, cmd)]; лишнее пропускается."""
    out = []
    for line in text.splitlines():
        m = re.match(r"\s*(\d+)\s+(.*\S)", line)
        if m:
            out.append((int(m.group(1)), m.group(2)))
    return out


def list_processes():
    """[(pid, командная строка)] процессов Python; пусто, если список получить не удалось (тогда копии не ищем)."""
    try:
        if sys.platform == "win32":
            # psutil не в стандартной библиотеке, wmic в новых Windows убран — Get-CimInstance через PowerShell
            ps = ("[Console]::OutputEncoding = [Text.Encoding]::UTF8; Get-CimInstance Win32_Process -Filter "
                  "\"Name like 'python%'\" | ForEach-Object { \"$($_.ProcessId)`t$($_.CommandLine)\" }")
            r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps], stdout=subprocess.PIPE,
                               stderr=subprocess.DEVNULL, timeout=15, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        else:
            r = subprocess.run(["ps", "-axo", "pid=,command="], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return []
    return parse_process_list(r.stdout.decode("utf-8", "replace"))


def stop_duplicates():
    """Остановить другие запущенные копии этого сервера. Возвращает [(pid, cmd)] остановленных."""
    me = {os.getpid(), os.getppid()}  # родитель — например, лаунчер py.exe с той же командной строкой
    name = pathlib.Path(__file__).name
    stopped = []
    for pid, cmd in list_processes():
        if pid in me or not is_duplicate(cmd, name):
            continue
        try:
            os.kill(pid, signal.SIGTERM)  # в Windows — TerminateProcess
            stopped.append((pid, cmd))
        except OSError:
            pass  # уже завершился или чужой пользователь
    return stopped


def bind_server(port, wait=5.0):
    """Сервер на 127.0.0.1:port; порт только что освободила остановленная копия — дать ОС до wait с. None — занят."""
    end = time.monotonic() + wait
    while True:
        try:
            return Server(("127.0.0.1", port), Handler)
        except OSError:
            if time.monotonic() >= end:
                return None
            time.sleep(0.2)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--no-open", action="store_true", help="не открывать браузер")
    ap.add_argument("--chromium", action="store_true",
                    help="открыть в Chrome/Edge, а не в браузере по умолчанию (USB через Web Serial есть только там)")
    ap.add_argument("--discover", action="store_true", help="только найти платы в сети и выйти")
    ap.add_argument("--keep-others", action="store_true",
                    help="не останавливать уже запущенные копии этого сервера (порт занят — просто открыть страницу)")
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
    stopped = [] if args.keep_others else stop_duplicates()
    for pid, cmd in stopped:
        print(f"[web] остановлен прежний сервер: PID {pid} ({cmd})")
    srv = bind_server(args.port, 5.0 if stopped else 0)
    if srv is None:
        # копий не нашли (или --keep-others) — порт держит другое приложение или сервер, запущенный иначе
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
