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
        "PG4Cg9E78BdmIOP/W6Pt3jtn/gfqOWp6"
    ),
    "espd.js": (
        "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"
        "//vwYh+bSwP3TOoRo2D8X9iXp8M="
    ),
    "scenes.js": (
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
