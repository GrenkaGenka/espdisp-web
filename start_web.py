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
