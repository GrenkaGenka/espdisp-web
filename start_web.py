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
По заказу страницы (/api/events?want=...) там же лента сенсоров ПК.

Скрипты и хуки с этого компьютера: POST /api/notify — своё уведомление («команда завершилась», CI);
только loopback и только Content-Type: application/json (примеры — в README.md).
"""

import argparse
import base64
import collections
import hashlib
import http.server
import importlib
import inspect
import itertools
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
        "ZtJHfvHiv/fmpS6tzpruhcwtRsb4/wDs/M1u"
    ),
    "scenes.js": (
        "eNrcvXt3XNdxJ/q/PsURLGX6iI1mvwE0RHGJkixpLIq6ojyKgyDW6QeAFhvdze4GAZhBlkhafiwp1sjOGmclcRxn5ubetfLHQBQh"
        "QXyAaylfAPgK/iS3flW1X6dPg6T8mlwlBvvss89+79pVtX9VdfZsdPybkx8dHxw/OPmoEZ3cOLl58sHx/vGD40NK3acEeriPHx9Q"
        "yo2TW8cHJzej47vH+ycfnNw8PqSMd09uRbmTH1PKjZOPouPD6PjOyQeFGL9OfnJ87+RTfPCAijh+eHyPct2k/PTpEb36mAo6oozH"
        "X1IdB6j0+DZ9c0iV3Dj5JKI8n/EnN1BV4amz1Ni/54cjqg+571Jl9B5VUEuP9N0n/O4gj7S7aGNEhX9ONfmdKETH/0rJ6NtvP/g7"
        "ruvkp/gsoo7fRg40+TYVcXDyoS2Jst3Ooyf7PEz3kY9G4iOXQYt7iOpunHzIVRxEw2SUbI4b3AW8oowHx19ljTcnHNEjdemH1JkP"
        "ju/TgKFg++7g+C61/n/a56+437d5KHWUqc9oRnvQGp8dtzr9zriw2ZYR/Cf64g6NAQ1/RON7cPxl9PKli43UDN9GQQeUdoARpupp"
        "fVCDyy/PY87o6SaagYoxzNyH29wpHno05O1XL9TqNRkNav3xnQiDTXlvYJp58A5p4dzkyb5JQ4ic253m2UlnPLGtxkNh8/1xHm03"
        "g4zx5gWH6Uh/d6XbH8+3eoPWFftxLD3/H7y+PkLzXJ8OohxG+PhL+k3LmnpzC9NPOY6ohfekRyef0Hp+yCP0IQ/fJ7riUjMoDZNh"
        "+zK6jC4U1jqd9rKsL+T7jOb0Jmoyy/vo+Av0ivfLD6mFNC8oMrMdNAPoLdVxKIOG5fpDyolt+CN6T7vkqdagP55El19883J0Lvov"
        "493xpLM5v9XNR3OXO+uDTvTd1+fy0XwyHPY68/I2H40TGrRxZ9Rd+y/LWsDFS29eQgFb3fnNQX8wHiatTj56id4NesmYSnspGbeS"
        "djeJLtLrOSQMtkbdzih6s7NNj/YjKpGH/19PPqWeyDrC0tY1im0rG+t4vyGUghJkB947+Yg2H5GHfRoBrBoQHkq4TQ93hKh8yetA"
        "smNUc1//+/GnNCK01mjP7399Tyq5Q2URRbl38jMa9ENevRjTr2RptLubdtviKyJCB3Z9nPwtZ2UKxQuVaRxvTZ27fNRKRm1Xwh1v"
        "WnOWWIJoIWWt1x3mI95G92hRfBT1uzvdTpyP2kl/nYaPi8EG+YKHBQv0S97/P6anu/lIKQ86S339uWRES7++pwv956BaPh3jRaNk"
        "U/p0i1uPLWt3aq6zk7Qm9CtuCBU50v12EM7AIVMvDAEINy127AYh2IchpUdFppojNGDflPfF8UHhqc7OcDCaRLLc3nntlYuvYMVe"
        "fyqiEVnfmDSi61E/2ew0ornjX6HtJx/Tsmqu0/O3ivwfPa7x4xr/h0W3Nem0kZLUkk6zRik0tXgul8rF8tKczBQSSoulxXKJEpIW"
        "bdOJlJJ0uFBJKiOtmrQqXLJMjmSrtCooam2A73ij7eWp1clmEzlcq/8300nM/ikt1zq9ltfbnGJavlRq8bPX8qLXTCmlXVlohi1f"
        "W6svSTl+y7XuVMsnndGm3/B/ZRp2Xw6043uzGl9ZokqafuPLpaVOtewaX1wsV0t+44vF0mJxMWh8s7a21uqEja+UWs2pYa+WuGhp"
        "PJMnbjytn8koGQfr5R/kjMJWAaF8/HWDZ3/0K6VKtVLyOsALKb1u9BuvA8Wilux3oJg9+sNkGK4bj37ZlnfW6P8WbMtLRfyf3/J6"
        "s16rV1zL2/V2pVX3Wt5ZaPvjzEPfrizyrvBaXi7V2kktaHmrg2mbavmeEPZ5+5/yEELLlRNwb83J9FaZdnmuH0fnXoguT0bd/jo9"
        "FIZJ+/IkGU1yZTpJinOxOYY26FBB/tfy0Ua5yh/l6Ed0PnotalBydCYqleLo2ahUxk/7HZqK71r5aLiTjyYbeWISQFYosVYsUl+S"
        "Tfo52SggJ5d7PWoV9LP3nrkuufeiZ65fTCjXZrKTq+cj/j0abPXbueFOHO8NdygDFbX33nK0Z+puJ5PO21uovc0FtwuTwRuDVtLr"
        "vExvtM9zo635t79Lg3qdGta50k52aah7g/46Dz0e+lubdCK35CydbJjX0R518qm1rX5r0h30o9F6M7fR2YnRfK69TxUTvznuvN6f"
        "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"
        "NU09deX5p/8GTc18y1Q/pw3Ue7VebYEfW3XzfIUf51brzZR4td/qzjeatXXpzHrT9Iwfe712t17XZudXG92o2aDVF1668sqlK9Js"
        "rVtr1OSltF5r1ZrycbU2bzuzWlurzfNjo5c2al3brwWdg3a7XtPOzHXr82l9WrOXX/ru5edfkWabXTeYdq/RSKXZhXazlU7t9rMv"
        "PPWs9nqum3a1U2vzzXltfn19oVtvF76+hMm+dOVvqBfGh9ef4ccrz7/4Xffh9WeWpfr6SjpXW5OZaJkZavHjysJcu9HVgTaNMJVp"
        "CTSbCG93lEyBvO/WXfZUEEnCl96ziTN/4tDbJXRFyKoCLkqk1aFHnRD/e3Ob/Qs3+j3FNbktd94zz159/rsvVq+vCc7ObxlMfyz5"
        "wBVWTSgqAFiPHf4ZY8vQt456QQdk1Zypw0RNBLcYRXnkIrksnAF9sBjltXgKQpLGXQaZiFzFh+zz8y9f7VgkAMcai+/kfZmaivVX"
        "vkWuGeFjP6uouyKoBcfzKav/wMeDVZNXXuwEHU0af37nV02hRfc1PPSuzXamNMe1J/6fx3aoDm5efSQls2mYzJtRGDHMP8Llg3Bi"
        "56zEazHkTgr9MrlJOiF2P9buj4avEExDs3bIrpRhFVxCV/hoKmDTHU0Y8KOqhcm8/Ppz33sWvtOMcBO44C7S6dRra20mcFnBt/lu"
        "Y9V8A/9oBaU/giCbPsDN9FxC3+f7jlfgDf4IPIiCKg0lbK3N2yoNqVjxVcqU4abgv9Nr7MKtJKhypcYTuaINdNO6VgmL20fYIYKL"
        "aWqUe8JMyyeWxzD1Ga554qrDIBdcdfV6dz7uoVghMV7iYmLL0SH3kQMbq/6P2Y3dOeuhqMKX91hTXQFCmTvFEgjvPkwwVJcJQpIJ"
        "B2niNRzqE9knCs2KjXhccTQkkRsSou6HaOKYe/VeDuxv63J3f7AzKXmcZLAsryZPJs9pYoMowpAJlwLm4FWayRpIJ7Sayef6HH9q"
        "zrXiAMC3kxt9BHUwfZvP+9JJ2k1gdO51krk6rNnja518bXPzpjprCl4ZDK7R/R6aWyojACK+AMmw2YAibA5pRPRJixoPJHZp4wnc"
        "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"
    ),
    "encoder.js": (
        "eNq9XOuPG8eR/66/omPgjBktlyKHb64kQ1pbthI5D1lGcFksBD6GWloUuUvOvuRsoEcc+6DERpIDDAR3FyTB3ZfDAWtZ61291oD8"
        "PUf+C/5Lrn6/6p4ZcinH8QGxteRMd1V1dVV1VfWLZ86Y7//4jTcXx0/Gx+NH46PJHfl+ON4fPx8fjQ/M+KH56WB4MxzWjZTsm/Hx"
        "5K48AASfz8z4Sym6J49PBLo16G+Fw+ja4GJv0DTjL8aPJr+d3DMv/nv8JehO7gJy8smLpwaPUsRmJr+aPMicOnPGCP3JfTP5pVDT"
        "Jo7Hj4UDIf1UIB/J95Hx0KA87bPl8dPJr8eHyrHQPsC70B4/A1NC/0hal/r9yQcKMXnAvh2Mn03uTz72TZovtHVk5Gl//FgIHEzu"
        "TB6Yr+/8qyGfhxCFUD4YP5ncF/YeTe5nyfPvhLZIrm7e77YzZjtj1jJmI2PWuzthb1Q3F4bDxu7FzU4nHJqrb168kDG3GjsXd6Nw"
        "9JrAvd3ty9eoWCzK141ht/3a3pI0NHkwRfS99fDGFCUhMmIr0bAbjvbICIgou3ed5FSl0hFTrMv/Ijso9YvxQcaE/dagHQqKDwGj"
        "t5TBtAbrZnltOLgVqpiOzIY5a/K5nJPaHRHGF0KQEhVBT34lj3jwivWgnvPJFjpFtkRdT6kkKFkFafGqZvyZauqRcDD5jVUGYOSR"
        "Si+VSiRSikGlixAUYD4wJCXmyRY+8Oto7ID8PaJ1KwDM8YHKxULTDOXhIWjK8ydOyYorfXs+uY9eWJkejD8Hh/ftIHkuCF4r7Efh"
        "8E3ppp+BrQHuuW31IQaNiJaagKk+AdeWMgyf9Qm3n8HUhI8HsUyl6kgs7q41bY5BeTtmySPq83HC0IGw9GuK3RmZEz0M4djSvyeE"
        "NmyhNW61d0v+ng7sL8AZRPUIvNVtlz7Tnkw+ktq4kbgDsRORMXJgRTq5a0AerAnWkZDewCgmy59zoB+SGY4mqAXD/RiSN72+l+bP"
        "h/u5B7uXHsOTfAgVxA2BCGzooTRuHdNdIeXkpEXS8ANa1f74GRRG+dthwfEIJ6Cl6a5eunzt+rWrl994x8x1lI/VF/xBpWXxZRif"
        "1KhyirFEIHGNwop0JK4U50hxwVrvJwoQdsdHWTP+d1Jmtw7Jqh2a4Jy6hjfWYSiCh+eYrzM6XOhMSq2pgd9D5XTy8eRf2C0z/g+K"
        "79i8JEAExdxXn8oHG89lSl/f+X1eOjC5S4nQfY16YbheZ+GeeqiUj62nORbwPSPCUGM6VEylJo7WRqJZF005cggc0NV/rHLMqOye"
        "/M2QAj69l/n4DINSwtEvStAO/QIlLJB3aFBHotbpYJHATe6LSyLXT4Dy5eQT4oq/xKh4wLDzK4xz8UjpaDXez54Cd4vxf3OdOwem"
        "evgEkvb4p5cANxujsNfthxaLfDvnLdZC0zrp4+GxPsnOBvmHcZCYGfyGUcAZqBjgxzTEZy6MUO7WDzy0AqahwQlZmvlSWUS33ISI"
        "lofWwNV92nzkCVl7pI7NBGKLGQjpC4326M1TzRegDlP96tOq8fLlrz7Nl6d8q/w9hjs40v4/ZaCQnnxCv/lMSHK8WCFBa86fPBUN"
        "f+gi4Icc7HCwMei+cv1cMxYNgQeMaGdK5ZJv49006QNj3RuCH70A+/cJTVq4usf4wcgYjtYLdfDWHrRGZ1rl60w8rjdarc1ho7Wb"
        "vSUD0PrQR+iYSN6XwfQpzeGuMDolXOdxvmC3EeymApAMqreX36UUY4fHwXGXQ/hYuxoPu163SQfk4fP6KIyub2w2et1oF8NBI68M"
        "MtujuN/71BmzQqfe54xJsQ2aC/1+uGN+kMEYg8A/UjQbHiSD+k8p/qWM+mdAAVcaxL9Nk5a2mKYdCAgZEDiGMwYnRupRHT4FXuip"
        "qvYXdHw5809T3jZD1wFLeQZxSt3kAaT/h5fl2ohecDi/IVNfjvep2vVhuN4Yhp4/M1KPzOvL15IB4VyPHRccFalMzwMZyRp9p6UT"
        "kgUPR7PC82z28Bm8QZI3SFfuCwyzBmvW1hfTMGxCICL/kLlVktEIyxDBH1Pj/okdJNth84yEpmh0BgYjLGfxlr313kgQ/g3Nimdh"
        "GmRVA6UgzN/RXtRVFuJEnHLszABJiHZAZw5HCHYf0a3x/SET6KgxjK4LD9n1XTP+nG7skK5aRTjMvjdCk4emydz43atXxAA/x0DS"
        "GPacCceRm4fQvB6b7q31wTCyUeoOTe2Y2hVhiHsXbzqKzM8uv/mzC2+ac6Yfbpt3u/2oymzfWzllJKiafMZU5bOcMbWMEQdXkBcU"
        "V+StKK9SFJTkHUACK0V4k9I84AWtIBhFwSgKRFEgCgISABtUpE5A5C2PUqkNqhlptyA0ikKjKDRKAlASiBJoCHxB3gPQRhsCF6BM"
        "6goCU0TzQqUkbZWACxoCU5D3AtqWsiLooV3BKQNWcIqgX0LLZcEoF1b9JWM0Jzx2+amEGBkbMM4jjsMDGvC+8XZfHFbNgtnxMYTE"
        "UZmbi+q+HiKiHsmzDF35PGBAHf/57/MyQkR9nPN0iFSp+a/GCcyAPTuxPaZ3ZkZa9a2Sf3L9yrtvi45XoEjoiTosqw6hHUgN0qDm"
        "AtWH0yCkCWmVSra8MIMr0iurpkSChKiofqAnUK7KexXyDtRSUAd9QbdlWE6uhg+hW3F2VdL2yvJcJb8gi5ZrAVqBZaCuUlXqRM4H"
        "7AG6lpOnSkBoUxM6Ndonms/lLHSttroUi2f5rasUT8UyaI2iVpv+Y11exVIun6wHHkU2p07+wHhlPqb7y2azGIg6BguBn+10ez2v"
        "VvOFWdrPtIu0hlI3dHaYc8Tp8rE69adMBR+YfDaLxOMIRvlcY6dLq2ZtUuKuxLX7ybz09beuZeIs8kMmDQzpcW6H4P25jSwWS5Ou"
        "fTs5EuJo9BMGw1TUG+8vvSw4MuCwMcSumdmilCD+nYj33xg5rbZfX7aj4X3T7EajullRP1fi58y/3Ml/qxmz1egleOoV1fOpN6vS"
        "W3KM5VfN3lLSsNpZuuHCvFbnN/+dG74Q91gsMGk6IJUC/wUkVCCtEp+Lrl2wsVNpr8J8bfvyJNFhJ8eqXMDPAj9z/ATuTl5rS3wm"
        "TMCSAj+LWltmLXFLLClreYXwxKqwJE+aBY5+tF1laY2fDcWpEoe0isRssryl+OSjxPI2SzrkNVC6xCpre/ysaq9q/GyQQtm1nSd3"
        "ebaXJ0SeEAHbCNinQHugPBEmIExB2yNkgZAFQhYIWSBkgZBF7QnhiyXXdpE4ReIUiVMkTpE4JZUkcUraY8KXCF8ifInwJcKXtd+E"
        "LxO+TPgy4cuEL9dc22XiVIhTIU6FOBXiVIhTIU6FbVQIXyV8lfBVwlcJXyV8lfBVwlcJX6Pka8SqFV3bNWLWiFkjZo2YNWLWiNkg"
        "ZoOYDbbXIFaDWA1iNYjVIFaDWE21FWI1idUkVjPWd5OYTWI2idkkZouYLWK2iNkiZovttYjVIlaLWC1itdUGidUmVptYbWK1idWu"
        "urbbxGwTM6TdhsQPiR8SPyR+SPyQ+CFbDYkbErejNk/cDnE7xO0Qt0PcDnE7cdsd4ncaMvTTvsQ6sTm+JHCeQ/1SZdqXKAAMZZ4v"
        "Uc9xwqNYL1JMfEnai1j/ESQepZTyH+pLrP8oJB6loCM87/qpnkM9jHqOtF9JexH1B+pj1GeoR1Ffoj4m7UXU08T+I/E3sV2rTtVz"
        "qI5e6l2+2a/8PR7F+RLi/IM9ivMlxPmOHiX4jn7F+RLnW/6RfsX5Eudb/pF+xfkS51tm/cp38yj/D18S7nBqqi7lrXcvXbp+7cLF"
        "K2+8w+RIE7SMzZcyNn3JONezZydnOtuKp0b7SaKJHbgHki6fPm0XPJDVTiXOmLhp7rzs1w3m2Ctbkl71wr58O9KzmbLZyprTZ051"
        "NvutqDvom+Zmt9deFtyRpxmd5mdmz6dz1M6Bdmp2nS9rah+Uyj7bOznzRtWS4PdCwZZqcS038YWyzmBoPFT0pCS/JF9n5bssDwsL"
        "2moKpkss+TpL7lZ6ZtHkV6WAsLbXwvDKzdVVAW0tLCypBFi2sMDS3pLZI9mWOYu2wAUKhmG0OexbMtoT0euejRJvUZHt1pV6Wkqq"
        "WOl3u7U8WyGalYrGDMYFh9GYwVBb8NEm5hRYjdIVVrc7gz0znQfohpqutOpSE6YW7VZ0NeyI8i95m6I3HwLwNv0Xhy1vyz9TNC8O"
        "zV//8te/mI63kzG7KB+MPC/YWcj7m/9750y+HBftStGWFnFro+XlQC1/5uuP/hDI7OpPuhCV3oSR6YvO1rmYe+HCD0VhdgbzXkc4"
        "6/SibKtuSgb7SezLF5b5x7rIVnXLtDIJm95GLRexmHxglyDcdu7U2qCdhDkx2cUK4WJlc/XFIb63VrGoYVf1uGanAkztVYrEr7+z"
        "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"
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
# Ленты FEEDS (сенсоры) клиент заказывает сам: /api/events?want=sensors. Их потоки
# работают, только пока ленту кто-то слушает; status по ним и сами данные получают только заказавшие.

SOURCES = ("media", "notify")
# лента -> имя события SSE
FEEDS = {"sensors": "sensors"}
NOTIFY_SEQ = itertools.count(1)  # номер в id уведомлений POST /api/notify (вместе с временем — уникален и после перезапуска)
LOCAL_APP = "espdisp.notify"  # appId уведомлений из POST /api/notify (скрипты, CI): в белом списке страницы — одной строкой
NOTES_KEEP, SNAPSHOT_N = 50, 20
ICON_PX, ICONS_KEEP = 128, 64  # значки приложений для уведомлений: сторона, сколько держать в памяти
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
# Окно «Полный доступ к диску». Запросить его программно macOS не даёт (диалога, как у камеры, нет) — только открыть.
FDA_SETTINGS_URL = "x-apple.systempreferences:com.apple.preference.security?Privacy_AllFiles"


class Unavailable(Exception):
    """Источник сейчас недоступен: reason — коротко, hint — что сделать, fix — что страница может сделать сама
    (кнопка; "fda" — открыть настройки Full Disk Access)."""

    def __init__(self, reason, hint="", fix=""):
        super().__init__(reason)
        self.reason, self.hint, self.fix = reason, hint, fix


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
        self.clients = {}  # очередь клиента -> ленты FEEDS, которые он заказал (?want=)
        # starting: коллектор ещё не ответил — страница ждёт, а не пугает «недоступно»
        starting = lambda s: {"source": s, "available": False, "reason": "запуск…", "hint": "", "starting": True}
        self.status = {s: starting(s) for s in SOURCES}
        self.feed_status = {f: starting(f) for f in FEEDS}
        self.feeds = dict.fromkeys(FEEDS)  # последнее значение ленты; None — ещё нет
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""
        self.icons = {}  # appId -> PNG значка приложения (b"" — значка нет); Windows кладёт сам коллектор, macOS — по запросу
        # «что-то поменялось» для потоков лент: подключился/ушёл клиент
        self.gen, self.cond = 0, threading.Condition()

    def _put(self, name, data, feed=None):  # замок взят; feed — только тем, кто заказал эту ленту
        for q, wants in list(self.clients.items()):
            if feed and feed not in wants:
                continue
            try:
                q.put_nowait((name, data))
            except queue.Full:  # клиент не читает: отключаем, EventSource переподключится и получит свежий снимок
                self.clients.pop(q, None)
                while not q.empty():
                    try:
                        q.get_nowait()
                    except queue.Empty:
                        break
                q.put_nowait(None)

    def subscribe(self, wants=()):
        """(очередь, события для начала): снимок и подписка — под одним замком, ничего не потеряется и не задвоится.
        wants — ленты FEEDS: по каждой ещё status и последнее значение."""
        q = queue.Queue(maxsize=256)
        wants = frozenset(f for f in wants if f in FEEDS)
        with self.lock:
            init = [("status", dict(s)) for s in self.status.values()]
            init.append(("media", dict(self.media)))
            init.append(("notify-snapshot", [dict(n, initial=True) for n in list(self.notes)[-SNAPSHOT_N:]]))
            for f in FEEDS:
                if f in wants:
                    init.append(("status", dict(self.feed_status[f])))
                    if self.feeds[f] is not None:
                        init.append((FEEDS[f], self.feeds[f]))
            self.clients[q] = wants
        self.changed()
        return q, init

    def unsubscribe(self, q):
        with self.lock:
            self.clients.pop(q, None)
        self.changed()

    def wants(self, feed):
        """Слушает ли ленту feed хоть один клиент."""
        with self.lock:
            return any(feed in w for w in self.clients.values())

    def changed(self):
        with self.cond:
            self.gen += 1
            self.cond.notify_all()

    def wait_change(self, gen, timeout):
        """Ждать до timeout с (None — без срока), пока не случится changed() после поколения gen. Возвращает текущее."""
        with self.cond:
            self.cond.wait_for(lambda: self.gen != gen, timeout)
            return self.gen

    def set_status(self, source, available, reason="", hint="", fix=""):
        st = {"source": source, "available": available, "reason": reason, "hint": hint}
        if fix:
            st["fix"] = fix
        feed = source if source in self.feed_status else None
        table = self.feed_status if feed else self.status
        with self.lock:
            if table[source] == st:
                return
            table[source] = st
            self._put("status", dict(st), feed)
            if source == "media" and not available and self.media["available"]:
                self.media = blank_media(False)
                self._put("media", dict(self.media))

    def push_feed(self, feed, data):
        """Новое значение ленты: тем, кто её заказал; то же самое повторно не шлётся."""
        with self.lock:
            if self.feeds[feed] == data:
                return
            self.feeds[feed] = data
            self._put(FEEDS[feed], data, feed)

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

    def has_icon(self, app_id):
        with self.lock:
            return app_id in self.icons

    def set_icon(self, app_id, data):
        with self.lock:
            if len(self.icons) >= ICONS_KEEP and app_id not in self.icons:
                self.icons.pop(next(iter(self.icons)))
            self.icons[app_id] = data or b""

    def get_icon(self, app_id):
        """PNG значка приложения app_id; на macOS при первом запросе достаётся из системы. None — значка нет."""
        if app_id == LOCAL_APP:  # уведомления скриптов: такого приложения в системе нет, спрашивать незачем
            return None
        with self.lock:
            data = self.icons.get(app_id)
        if data is None and sys.platform == "darwin" and valid_app_id(app_id):
            data = mac_app_icon(app_id)
            self.set_icon(app_id, data)
        return data or None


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


async def win_app_icon(n, Size, DataReader):
    """Значок приложения уведомления (app_info.display_info.get_logo) или b"". Бывает и не PNG — страница разберёт сама."""
    try:
        data = await win_read_bytes(n.app_info.display_info.get_logo(Size(ICON_PX, ICON_PX)), DataReader, 1 << 20)
    except Exception:
        return b""
    return data if data and sniff_image(data) != "application/octet-stream" else b""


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
    try:  # значки приложений — необязательно: без Storage.Streams уведомления идут без них
        from winrt.windows.foundation import Size
        from winrt.windows.storage.streams import DataReader
    except ImportError:
        Size = DataReader = None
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
                if DataReader and note["appId"] and not HUB.has_icon(note["appId"]):  # до события: страница сразу спросит значок
                    HUB.set_icon(note["appId"], await win_app_icon(n, Size, DataReader))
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
             "ru.keepcoder.telegram": "Telegram", "com.tdesktop.telegram": "Telegram", "com.hnc.discord": "Discord",
             "net.whatsapp.whatsapp": "WhatsApp", "com.anthropic.claudefordesktop": "Claude", "org.openvpn.client.app": "OpenVPN"}
# Последняя часть идентификатора, которая ничего не говорит: «org.openvpn.client.app» — тогда берётся предыдущая
MAC_GENERIC = {"app", "client", "desktop", "mac", "macos", "osx", "application"}


def mac_app_name(ident):
    """Идентификатор пакета -> имя: известные по таблице, остальные — последняя содержательная часть
    («com.foo.Bar» -> «Bar», «org.foo.client.app» -> «foo»)."""
    ident = ident or ""
    if ident.lower() in MAC_NAMES:
        return MAC_NAMES[ident.lower()]
    parts = [p for p in ident.split(".") if p]
    while len(parts) > 1 and parts[-1].lower() in MAC_GENERIC:
        parts.pop()
    return parts[-1] if parts else ident


def valid_app_id(app_id):
    """Идентификатор приложения из запроса страницы: bundle id или AUMID — без пробелов и управляющих знаков."""
    return bool(re.fullmatch(r"[\w.!\-]{1,200}", app_id or ""))


# Значок приложения по bundle id: NSWorkspace через JavaScript for Automation (только стандартные средства macOS),
# перерисовка в квадрат ICON_PX и PNG в base64 на stdout. Нет такого приложения — пустая строка.
MAC_ICON_JS = """ObjC.import('AppKit');
function run(argv) {
  const ws = $.NSWorkspace.sharedWorkspace, url = ws.URLForApplicationWithBundleIdentifier(argv[0]), n = Number(argv[1]);
  if (!url || url.isNil()) return "";
  const img = ws.iconForFile(url.path);
  const rep = $.NSBitmapImageRep.alloc.initWithBitmapDataPlanesPixelsWidePixelsHighBitsPerSampleSamplesPerPixelHasAlphaIsPlanarColorSpaceNameBytesPerRowBitsPerPixel(null, n, n, 8, 4, true, false, $.NSDeviceRGBColorSpace, 0, 0);
  $.NSGraphicsContext.saveGraphicsState;
  $.NSGraphicsContext.setCurrentContext($.NSGraphicsContext.graphicsContextWithBitmapImageRep(rep));
  img.drawInRectFromRectOperationFraction($.NSMakeRect(0, 0, n, n), $.NSZeroRect, $.NSCompositingOperationCopy, 1);
  $.NSGraphicsContext.restoreGraphicsState;
  return rep.representationUsingTypeProperties($.NSBitmapImageFileTypePNG, $()).base64EncodedStringWithOptions(0).js;
}"""


def mac_app_icon(bundle_id, run=subprocess.run):
    """PNG значка приложения bundle_id или b"" (нет приложения, ошибка osascript)."""
    try:
        r = run(["osascript", "-l", "JavaScript", "-e", MAC_ICON_JS, bundle_id, str(ICON_PX)],
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=10)
        data = base64.b64decode(r.stdout.strip() or b"", validate=True)
    except (OSError, subprocess.SubprocessError, ValueError):
        return b""
    return data if sniff_image(data) == "image/png" else b""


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
    return {"id": mac_note_id(rec_id, delivered), "appId": ident, "app": mac_app_name(ident), "title": title or sub,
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


def mac_note_id(rec_id, delivered):
    """Идентификатор уведомления: rec_id и время доставки. Одного rec_id мало: записи, убранные из Центра уведомлений
    (Telegram убирает прочитанные, пользователь смахивает), освобождают номера, и SQLite отдаёт их новым записям."""
    return f"m{rec_id}" + (f".{round(float(delivered) * 1000)}" if delivered else "")


MAC_KEYS_SQL = "SELECT rec_id, delivered_date FROM record"
MAC_NOTE_SQL = ("SELECT r.rec_id, a.identifier, r.data, r.delivered_date FROM record r "
                "LEFT JOIN app a ON a.app_id = r.app_id WHERE r.rec_id IN ({})")


def mac_poll(db, seen):
    """Один опрос базы: (новые уведомления от старых к новым, ключи всех записей). seen — ключи прошлого опроса
    (None — первый опрос: из того, что уже лежит в центре уведомлений, последние SNAPSHOT_N с initial).
    Новое ищется сравнением наборов, а не «rec_id больше последнего»: номера удалённых записей SQLite выдаёт снова."""
    keys = {mac_note_id(i, d): (i, d or 0) for i, d in db.execute(MAC_KEYS_SQL)}
    first = seen is None
    fresh = sorted((v for k, v in keys.items() if first or k not in seen), key=lambda v: (v[1], v[0]))
    if first:
        fresh = fresh[-SNAPSHOT_N:]
    notes = []
    if fresh:
        ids = [i for i, _ in fresh]
        rows = {r[0]: r for r in db.execute(MAC_NOTE_SQL.format(",".join("?" * len(ids))), ids)}
        for i, _ in fresh:
            note = i in rows and mac_record(*rows[i])
            if note:
                if first:
                    note["initial"] = True
                notes.append(note)
    return notes, set(keys)


def mac_notify_loop(state):
    import sqlite3
    path, denied = mac_pick_db(mac_db_candidates())
    if not path:
        raise Unavailable(FDA_REASON, FDA_HINT, "fda") if denied else Unavailable("база уведомлений не найдена")
    try:
        db = sqlite3.connect("file:" + urllib.parse.quote(str(path)) + "?mode=ro", uri=True, timeout=2)
        db.execute("SELECT 1 FROM record LIMIT 1")
    except (sqlite3.OperationalError, PermissionError) as e:
        if isinstance(e, PermissionError) or "unable to open" in str(e) or "not authorized" in str(e):
            raise Unavailable(FDA_REASON, FDA_HINT, "fda")
        raise
    HUB.set_status("notify", True)
    try:
        while True:
            notes, state["seen"] = mac_poll(db, state.get("seen"))
            for note in notes:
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


# --- ленты по заказу: сенсоры, погода, календарь, состояние ---


def feed_worker(feed, tick, wake=True):
    """Поток ленты feed. tick(state) — один шаг, возвращает паузу до следующего (с). Работает, только пока ленту кто-то
    слушает. wake — будить раньше срока, когда подключился клиент."""
    state = {}
    gen = HUB.gen
    while True:
        if not HUB.wants(feed):
            state.pop("prev", None)  # сенсоры: старые счётчики после простоя не годятся
            gen = HUB.wait_change(gen, None)
            continue
        try:
            delay = tick(state)
        except Unavailable as e:
            HUB.set_status(feed, False, e.reason, e.hint, e.fix)
            delay = 60
        except Exception as e:  # текст исключения может содержать данные — в статус только тип
            HUB.set_status(feed, False, "сбой: " + type(e).__name__)
            delay = 30
        if wake:
            gen = HUB.wait_change(gen, delay)
        else:
            time.sleep(delay)


# Сенсоры: снимок счётчиков раз в SENSORS_EVERY с; проценты и скорость сети — по разнице двух снимков.
# Снимок: {"t": time.monotonic(), "cpu": (простой, всего), "ram": %, "net": {интерфейс: (принято, отправлено)},
# необязательные "gpu", "cpuTemp", "gpuTemp"}. Что на этой ОС не достать — в снимке нет, и в ленте тоже.
SENSORS_EVERY = 1.5


def cpu_pct(prev, cur):
    """Загрузка процессора (%) между снимками (простой, всего); None — счётчики не сдвинулись."""
    total = cur[1] - prev[1]
    if total <= 0:
        return None
    return round(min(100.0, max(0.0, 100.0 * (1 - (cur[0] - prev[0]) / total))), 1)


def net_delta(prev, cur, wrap=None):
    """Байты (принято, отправлено) между снимками {интерфейс: (rx, tx)}. Счётчик уменьшился: wrap — разрядность
    переполнилась (macOS отдаёт 32 бита), без wrap — интерфейс пересоздан, его разницу не считаем."""
    rx = tx = 0
    for k, (r1, t1) in cur.items():
        if k not in prev:
            continue
        r0, t0 = prev[k]
        dr, dt = r1 - r0, t1 - t0
        rx += dr % wrap if wrap else max(0, dr)
        tx += dt % wrap if wrap else max(0, dt)
    return rx, tx


def sensors_reading(prev, cur, wrap=None, now=None):
    """Два снимка -> событие sensors: {cpu, ram, gpu?, cpuTemp?, gpuTemp?, netDown, netUp, time}; МБ/с — по 10^6 байт."""
    out = {}
    cpu = cpu_pct(prev["cpu"], cur["cpu"]) if "cpu" in cur and "cpu" in prev else None
    if cpu is not None:
        out["cpu"] = cpu
    for k in ("ram", "gpu", "cpuTemp", "gpuTemp"):
        if cur.get(k) is not None:
            out[k] = round(float(cur[k]), 1)
    dt = cur["t"] - prev["t"]
    if dt > 0 and "net" in cur and "net" in prev:
        rx, tx = net_delta(prev["net"], cur["net"], wrap)
        out["netDown"], out["netUp"] = round(rx / dt / 1e6, 3), round(tx / dt / 1e6, 3)
    out["time"] = now or now_ms()
    return out


# macOS: host_statistics (процессор, память), sysctl NET_RT_IFLIST2 (сеть), ioreg (загрузка GPU). Температуры без
# закрытых API (SMC/IOHID) не достать — их нет.
VM64 = struct.Struct("<4I9Q2I4Q4IQ")  # vm_statistics64 из <mach/vm_statistics.h>
IFM2_DATA = 32  # смещение if_data64 в if_msghdr2 (<net/if.h>)
RTM_IFINFO2, IFT_ETHER, IFT_CELLULAR, IFF_UP, IFF_LOOPBACK = 0x12, 0x06, 0xFF, 0x1, 0x8


def mac_ram_pct(raw, page, total):
    """«Использовано памяти» как в Мониторе системы: память приложений (internal − purgeable) + неснимаемая + сжатая."""
    v = VM64.unpack_from(raw)
    wire, purgeable, compressor, internal = v[3], v[13], v[19], v[22]
    return round(min(100.0, 100.0 * (internal - purgeable + wire + compressor) * page / total), 1) if total else None


def parse_iflist2(buf):
    """Ответ sysctl NET_RT_IFLIST2 -> {номер интерфейса: (принято, отправлено)}. Только поднятые Ethernet/Wi-Fi и сотовые:
    туннели VPN (utun) и мосты дублировали бы тот же трафик, петля — не сеть. macOS отдаёт байты обрезанными до 32 бит."""
    out, off = {}, 0
    while off + 4 <= len(buf):
        ln, _ver, typ = struct.unpack_from("<HBB", buf, off)
        if ln < 4:
            break
        if typ == RTM_IFINFO2 and off + IFM2_DATA + 112 <= len(buf):
            flags, = struct.unpack_from("<i", buf, off + 8)
            index, = struct.unpack_from("<H", buf, off + 12)
            ift = buf[off + IFM2_DATA]
            if flags & IFF_UP and not flags & IFF_LOOPBACK and ift in (IFT_ETHER, IFT_CELLULAR):
                out[index] = struct.unpack_from("<QQ", buf, off + IFM2_DATA + 64)  # ifi_ibytes, ifi_obytes
        off += ln
    return out


def parse_ioreg_gpu(text):
    """Вывод `ioreg -r -d 1 -c IOAccelerator` -> загрузка GPU (%) или None (наибольшая, если ускорителей несколько)."""
    vals = [int(x) for x in re.findall(r'"Device Utilization %"\s*=\s*(\d+)', text)]
    return min(100, max(vals)) if vals else None


class MacSensors:
    wrap = 1 << 32

    def __init__(self):
        import ctypes
        self.c = ctypes
        lib = self.lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
        lib.mach_host_self.restype = ctypes.c_uint
        self.host = lib.mach_host_self()  # один раз: каждый вызов — новая ссылка на порт
        self.page, self.total = self.sysctl_u64("hw.pagesize"), self.sysctl_u64("hw.memsize")
        self.n, self.gpu = 0, None

    def sysctl_u64(self, name):
        c = self.c
        v, size = c.c_uint64(), c.c_size_t(8)
        if self.lib.sysctlbyname(name.encode(), c.byref(v), c.byref(size), None, 0) != 0:
            raise Unavailable("сенсоры: sysctl не ответил")
        return v.value

    def read(self):
        c, lib = self.c, self.lib
        s = {"t": time.monotonic()}
        ticks, n = (c.c_uint * 4)(), c.c_uint(4)
        if lib.host_statistics(self.host, 3, ticks, c.byref(n)) == 0:  # HOST_CPU_LOAD_INFO: user, system, idle, nice
            s["cpu"] = (ticks[2], sum(ticks))
        vm, n = c.create_string_buffer(VM64.size), c.c_uint(VM64.size // 4)
        if lib.host_statistics64(self.host, 4, vm, c.byref(n)) == 0:  # HOST_VM_INFO64
            s["ram"] = mac_ram_pct(vm.raw, self.page, self.total)
        mib, size = (c.c_int * 6)(4, 17, 0, 0, 6, 0), c.c_size_t()  # CTL_NET, PF_ROUTE, 0, 0, NET_RT_IFLIST2, 0
        if lib.sysctl(mib, 6, None, c.byref(size), None, 0) == 0:
            size.value += 4096  # интерфейс мог появиться между вызовами
            buf = c.create_string_buffer(size.value)
            if lib.sysctl(mib, 6, buf, c.byref(size), None, 0) == 0:
                s["net"] = parse_iflist2(buf.raw[:size.value])
        if self.n % 2 == 0:  # ioreg — отдельный процесс (~25 мс): через раз
            try:
                r = subprocess.run(["ioreg", "-r", "-d", "1", "-w", "0", "-c", "IOAccelerator"], stdout=subprocess.PIPE,
                                   stderr=subprocess.DEVNULL, timeout=5)
                self.gpu = parse_ioreg_gpu(r.stdout.decode("utf-8", "replace"))
            except (OSError, subprocess.SubprocessError):
                self.gpu = None
        self.n += 1
        s["gpu"] = self.gpu
        return s


# Windows: GetSystemTimes, GlobalMemoryStatusEx, GetIfTable2 (ctypes). Температуры (WMI — только от администратора)
# и загрузки GPU нет.
IF_ROW2 = 1352  # sizeof(MIB_IF_ROW2); таблица MIB_IF_TABLE2: ULONG NumEntries, выравнивание, строки с 8-го байта


def parse_if_table2(raw):
    """Байты MIB_IF_TABLE2 -> {LUID: (InOctets, OutOctets)}: только поднятые аппаратные интерфейсы, без фильтров
    (у Windows на одну карту бывает несколько «фильтров» с теми же счётчиками) и без петли."""
    n, = struct.unpack_from("<I", raw, 0)
    out = {}
    for i in range(n):
        o = 8 + i * IF_ROW2
        if o + IF_ROW2 > len(raw):
            break
        luid, = struct.unpack_from("<Q", raw, o)
        typ, = struct.unpack_from("<I", raw, o + 1128)
        flags, oper = raw[o + 1152], struct.unpack_from("<I", raw, o + 1156)[0]
        if flags & 1 and not flags & 2 and typ != 24 and oper == 1:  # HardwareInterface, не FilterInterface, не петля, Up
            out[luid] = (struct.unpack_from("<Q", raw, o + 1208)[0], struct.unpack_from("<Q", raw, o + 1280)[0])
    return out


class WinSensors:
    wrap = None

    def __init__(self):
        import ctypes
        self.c = ctypes
        self.k32, self.ip = ctypes.WinDLL("kernel32"), ctypes.WinDLL("iphlpapi")
        self.ip.GetIfTable2.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
        self.ip.FreeMibTable.argtypes = [ctypes.c_void_p]

        class MemStatus(ctypes.Structure):
            _fields_ = [("dwLength", ctypes.c_uint32), ("dwMemoryLoad", ctypes.c_uint32)] + \
                       [(k, ctypes.c_uint64) for k in ("total", "avail", "pageTotal", "pageAvail", "virtTotal", "virtAvail", "extAvail")]
        self.MemStatus = MemStatus

    def read(self):
        c = self.c
        s = {"t": time.monotonic()}
        idle, kern, user = c.c_uint64(), c.c_uint64(), c.c_uint64()  # FILETIME: 100 нс; kernel включает простой
        if self.k32.GetSystemTimes(c.byref(idle), c.byref(kern), c.byref(user)):
            s["cpu"] = (idle.value, kern.value + user.value)
        m = self.MemStatus()
        m.dwLength = c.sizeof(m)
        if self.k32.GlobalMemoryStatusEx(c.byref(m)) and m.total:
            s["ram"] = round(100.0 * (m.total - m.avail) / m.total, 1)
        p = c.c_void_p()
        if self.ip.GetIfTable2(c.byref(p)) == 0 and p.value:
            try:
                n = c.c_uint32.from_address(p.value).value
                s["net"] = parse_if_table2(c.string_at(p.value, 8 + n * IF_ROW2))
            finally:
                self.ip.FreeMibTable(p)
        return s


# Linux: /proc и /sys.


def parse_proc_stat(text):
    """Первая строка /proc/stat -> (простой, всего): простой — idle + iowait; guest уже входит в user."""
    for line in text.splitlines():
        if line.startswith("cpu "):
            v = [int(x) for x in line.split()[1:9]]
            v += [0] * (8 - len(v))
            return v[3] + v[4], sum(v)
    return None


def parse_meminfo(text):
    """/proc/meminfo -> занято памяти (%): всё, кроме MemAvailable."""
    kv = {}
    for line in text.splitlines():
        k, _, v = line.partition(":")
        if v.split():
            kv[k] = int(v.split()[0])
    total, avail = kv.get("MemTotal"), kv.get("MemAvailable", kv.get("MemFree"))
    return round(100.0 * (total - avail) / total, 1) if total and avail is not None else None


LINUX_VIRTUAL = ("lo", "veth", "docker", "br-", "virbr", "tun", "tap", "wg")


def parse_net_dev(text):
    """/proc/net/dev -> {интерфейс: (принято, отправлено)} без петли и виртуальных (контейнеры, мосты, VPN)."""
    out = {}
    for line in text.splitlines()[2:]:
        name, _, rest = line.partition(":")
        name, f = name.strip(), rest.split()
        if len(f) >= 9 and not name.startswith(LINUX_VIRTUAL):
            out[name] = (int(f[0]), int(f[8]))
    return out


class LinuxSensors:
    wrap = None

    @staticmethod
    def _read(path):
        try:
            with open(path) as f:
                return f.read()
        except OSError:
            return None

    def _temp(self):
        """Температура процессора: зона пакета CPU, а если такой нет — первая зона."""
        zones = []
        for z in sorted(pathlib.Path("/sys/class/thermal").glob("thermal_zone*")):
            t, kind = self._read(z / "temp"), (self._read(z / "type") or "").strip().lower()
            if t and t.strip().lstrip("-").isdigit():
                zones.append((not any(k in kind for k in ("x86_pkg", "cpu", "soc", "k10temp")), int(t) / 1000))
        return min(zones)[1] if zones else None

    def read(self):
        s = {"t": time.monotonic()}
        st = self._read("/proc/stat")
        if st and parse_proc_stat(st):
            s["cpu"] = parse_proc_stat(st)
        mem = self._read("/proc/meminfo")
        if mem:
            s["ram"] = parse_meminfo(mem)
        net = self._read("/proc/net/dev")
        if net:
            s["net"] = parse_net_dev(net)
        s["cpuTemp"] = self._temp()
        for p in sorted(pathlib.Path("/sys/class/drm").glob("card*/device/gpu_busy_percent")):  # AMD
            v = (self._read(p) or "").strip()
            if v.isdigit():
                s["gpu"] = int(v)
                break
        return s


def sensors_tick(state):
    src = state.get("src")
    if src is None:
        cls = {"darwin": MacSensors, "win32": WinSensors}.get(sys.platform, LinuxSensors if sys.platform.startswith("linux") else None)
        if cls is None:
            raise Unavailable("сенсоры: эта ОС не поддерживается")
        try:
            src = state["src"] = cls()
        except (OSError, AttributeError) as e:
            raise Unavailable("сенсоры недоступны: " + type(e).__name__)
    cur = src.read()
    prev, state["prev"] = state.get("prev"), cur
    if prev:
        HUB.push_feed("sensors", sensors_reading(prev, cur, src.wrap))
        HUB.set_status("sensors", True)
    return SENSORS_EVERY


def parse_notify(obj, now=None, seq=0):
    """Тело POST /api/notify {title, body?, app?, important?} -> уведомление для шины. Ошибка — ValueError."""
    if not isinstance(obj, dict):
        raise ValueError("нужен объект JSON")
    extra = set(obj) - {"title", "body", "app", "important"}
    if extra:
        raise ValueError("неизвестные поля: " + ", ".join(sorted(extra)))
    for k in ("title", "body", "app"):
        if obj.get(k) is not None and not isinstance(obj[k], str):
            raise ValueError(f"{k}: строка")
    if obj.get("important") is not None and not isinstance(obj["important"], bool):
        raise ValueError("important: true или false")
    title, body = (obj.get("title") or "").strip(), (obj.get("body") or "").strip()
    if not (title or body):
        raise ValueError("нужен title или body")
    t = now or now_ms()
    note = {"id": f"l{t}.{seq}", "appId": LOCAL_APP, "app": (obj.get("app") or "").strip()[:80] or "Скрипт",
            "title": (title or body)[:300], "body": (body if title else "")[:600], "time": t, "local": True}
    if obj.get("important"):
        note["important"] = True
    return note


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
            HUB.set_status(source, False, e.reason, e.hint, e.fix)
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
    # ленты по заказу — на всех ОС; спят, пока их никто не слушает
    ticks = {"sensors": (sensors_tick, False)}
    for feed, (tick, wake) in ticks.items():
        threading.Thread(target=feed_worker, args=(feed, tick, wake), daemon=True, name=f"feed-{feed}").start()
    if sys.platform == "win32":
        loops = {"media": (win_media_loop, True), "notify": (win_notify_loop, True)}
    elif sys.platform == "darwin":
        loops = {"media": (mac_media_loop, False), "notify": (mac_notify_loop, False)}
    else:
        for s in SOURCES:
            HUB.set_status(s, False, "пока только Windows и macOS")
        print(f"[web] события: ленты {', '.join(ticks)} по заказу")
        return
    for source, (loop, pyw) in loops.items():
        threading.Thread(target=collector, args=(source, loop, pyw), daemon=True, name=f"collect-{source}").start()
    print(f"[web] события: коллекторы {', '.join(loops)} запущены, ленты {', '.join(ticks)} — по заказу")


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
        if url.path in ("/api/events", "/api/cover", "/api/icon"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            q = urllib.parse.parse_qs(url.query)
            if url.path == "/api/events":
                return self._events([f for v in q.get("want", []) for f in v.split(",")])
            data = HUB.get_icon((q.get("app") or [""])[0]) if url.path == "/api/icon" else HUB.get_cover((q.get("id") or [""])[0])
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

    def _post_json(self):
        """Тело POST /api/... (объект JSON) или None — тогда ответ с ошибкой уже отправлен.
        Только с этого компьютера (loopback) и с Content-Type: application/json: простую форму или fetch no-cors чужой
        сайт так не пошлёт, а на JSON браузер сначала спросит OPTIONS, которого тут нет. Host и Origin — как у /api/events
        (Origin, если есть, — только страница espdisp; curl и скрипты его не шлют)."""
        if self.client_address[0] not in ("127.0.0.1", "::1", "::ffff:127.0.0.1") or not self._local_only():
            self.send_error(403, "Forbidden", "только с этого компьютера")
            return None
        if self.headers.get("Content-Type", "").split(";")[0].strip().lower() != "application/json":
            self._json(415, {"ok": False, "error": "нужен Content-Type: application/json"})
            return None
        try:
            n = int(self.headers.get("Content-Length") or -1)
        except ValueError:
            n = -1
        if not 0 <= n <= 64 << 10:
            self._json(413 if n > 0 else 411, {"ok": False, "error": "тело JSON до 64 КБ с Content-Length"})
            return None
        try:
            obj = json.loads(self.rfile.read(n).decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            obj = None
        if not isinstance(obj, dict):
            self._json(400, {"ok": False, "error": "нужен объект JSON"})
            return None
        return obj

    def do_POST(self):
        url = urllib.parse.urlsplit(self.path)
        if url.path == "/api/notify":
            obj = self._post_json()
            if obj is None:
                return None
            try:
                note = parse_notify(obj, seq=next(NOTIFY_SEQ))
                HUB.add_note(note)
                return self._json(200, {"ok": True, "id": note["id"]})
            except ValueError as e:
                return self._json(400, {"ok": False, "error": str(e)})
        if url.path != "/api/open-fda-settings":
            return self.send_error(404)
        # открыть окно настроек — тоже только по нажатию на странице espdisp, не с чужого сайта
        if not self._local_only() or not self._origin_ok():
            return self.send_error(403, "Forbidden", "только для страницы espdisp")
        if sys.platform != "darwin":
            return self._json(400, {"ok": False, "error": "только macOS"})
        try:
            subprocess.run(["open", FDA_SETTINGS_URL], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=10, check=True)
        except (OSError, subprocess.SubprocessError):
            return self._json(500, {"ok": False, "error": "не удалось открыть Системные настройки"})
        return self._json(200, {"ok": True})

    def _events(self, wants=()):
        """Server-Sent Events: при подключении — status обоих источников, media, notify-snapshot и по каждой заказанной
        ленте (wants) её status и последнее значение; дальше — что публикуют коллекторы. Раз в 15 с комментарий-пинг:
        так видно оборвавшегося клиента, и прокси не закрывают молчащий поток."""
        q, init = HUB.subscribe(wants)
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
