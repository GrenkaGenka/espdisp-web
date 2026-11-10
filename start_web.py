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
