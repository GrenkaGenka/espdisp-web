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
По заказу страницы (/api/events?want=...) там же ленты сенсоров ПК, погоды (Open-Meteo), календаря (ICS) и состояния
(«В эфире», микрофон, «Не беспокоить», таймер); координаты и календарь страница присылает в POST /api/config.

Скрипты и хуки с этого компьютера: POST /api/notify — своё уведомление («команда завершилась», CI), POST /api/state —
состояние; только loopback и только Content-Type: application/json (примеры — в README.md).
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
        "eNq1PNtyG8eV7/qKFstlz0ijIQBeTAGWWDRJxbQpkUtQUXZVCjUEhuSEIADNAAJpmSldcvGWnGid3dpUpWrj3X3Yl7xwaVKiRImq"
        "cn4A+AV/yZ5L90z3YEDKWSe7FjE9fTl9+tzP6RkeFt1veg+7J73H3ZPuK/jvWMyWF2fE/YLoHnSPe89E93/h/V7vSfdF9xB/ie8f"
        "/pvovoUmfOi+EkG9UmtX/eFm2Gg13A3RPRIbjag17EfNahA1ZXtzR1jd193D7pves97j3lei96h7BA+/xtW7b+D/Ts7b7rlhBKi7"
        "B6Ac9h6LKwJW3et+i3DBf/sIoyiMiu7X4qJoeju1hleFX9NL0yMFYX1eC1YdMT/rIHgn6aGvek8QNDnKLglYck9Efhh4NdrT9MLH"
        "ZZgst53LERz3C0WxPbwz3BneoPf5ccBF96j32BE1v05NsCo3wUwW4OsINvUW1juEheAFLN37qvdl91AUxsZEcxv2d87fbjbClqg0"
        "6lFLfDI7P78Au8w7YnpqsQy/Co64tjR1fRZ+jjhiavoz+DHqiPLy1DK+HoOOCzeuzf0Efo87YnHuBv76EH4t0K+JEmHwP+B0HgGW"
        "EbUvAZd74lZw6VogCLg9ePGUwKdDBxDx4BlnN8sfmxDemrs2t1KeXYa5LzvyCWC5icDkc7LlJ/Q+n1cdpqdu4HNBe15Zmi3fnKdu"
        "IyVziZm5KQQ9P1oSCLsEEWC+dBVp4U9ONpwlIbe4Bwd51PsNEuNbIuI9PNpDQa9e0PngL6CnjK1dW1iS0Ce7W1rmg5DPC4vyDHAb"
        "81Nl2ZseZ68vLv8j9i5lzL1w7Rq8UkiCc7sxO73MJ5Y3G2dntBVvLKxMLfL50/PUzeVPVq5Nzc0zGNQ2M1fWh44550QC7iK1jWeB"
        "hGc3u3IDCAwP8PYQ0OshcSNhjDjmgBC6N+SIIcLnAWD0uPf73m+Rd4FlD79/+D8DXp5ge2pKmApI8IDe86TQDOyIsuRN72n3pZIl"
        "dMJDuBGcYr/3rPsCJ3lLsgl6QwPMQLyNYw+zgSMIHtI2jpBY9mEJE8Q7mXhZuLk0rSMGoew9xtmUeIv8Sui3IneDNqFhKqbIvqln"
        "b0yvLE3dGhsfYzrA508XZ4kAiFGJ1d21mrceOVKSAGvmvn/4r3li0KgokJ67B72HovPXP24QTRPZPwPJdgRoJLqGlmcJ45wgTvdF"
        "4eeRZIFY8LIsgnXgSEC6opDCg3lFiNyzTeAJNuTd+dmV61NlFEQgGkec1IufMfUPX7gguv+Fq0t5vhdDTof2ilUMHCMeOcBx3Psa"
        "QEizsKO0Dr5QcwFKer8D+f1Q4rsOe4WHIx0bzyUBHIlIWBpabVZXCMorwZooqng1v7oShRVxYdjcM78qw5srwqo7AoZfuQrrXb0q"
        "otTZgmheWfiMzxV/z8xOL8zMrswuLS0sMYNT65JixwI3LP0s7jJCJHDLXxVlVkKEikPQt09I+QEXvGIU0B6/cpDGZN/hT5dBaGri"
        "HEZ8DQcKVPGGxoDM42lMqMuzS3NT8ysfT92cIYk9VsjlSuekMppZWinP/ROqngLImZ/OLpXnFm7w8couoGhXlqc+nsc+lkXIeQAM"
        "yy9b0Fj3O+JmUG+NFKbC0NuxCmPjdgl6rDVCYdX8FuASMFaCPx+BThyHHxcv2jSHEPgaEV8v0WM8ZJOHbMKQCfiDA7BbRbwv8mIS"
        "iNKvrk5MjBRy4ufCqsBZXRV5WxSF/MmztW7X79AgbMth2y78BwzdDuuiVTq3a1sAqELWWrteaQWNuqiElZGCtdpec/AnAsLQ8sMv"
        "8U88YQxwwAAHADCMdMFYWG9twDNBTgNjPN62sOHn2O92cMeGLeW219bu0E7k3BOEQAmpvuJuBriN1Wi2XmlUfavqtTxbO51GWz+f"
        "CT4e7CThA8vnutfacCt+UDPah+GgRm14XSBAcIMNJntcZwpnbVy8yE8s2LJRoc0pccHHHqwJWg/2L65ciTGM/wOYb/MidHbwq2Qs"
        "WjIWhSMVfi3yjeHQC8fKBXgADJQ9cG2eAhcGzMPaP2RVIiImJfwvY2RydPDSjdqrHiEesNewBx7hjE9H6NcrZ54g9JFIjU8n4NOh"
        "Q8K2zkZQ84WFZ6D1lljiqeWG4PVtOJk7pXP9yBFffAEzX+Sul4DzrhqzyU3W27VaBvvmmX0Zl8TB2tkMWPUjOhDx/vsiDbk2Ns3J"
        "A5BM2ilxK0ADHoJaBN1Cvg1ox2NWH71nRbFRDQ3nAjjO7VMUN2cWVxYXyFAcy+XAKscGUDtsyIJMFWjLqkl6v6JlvpVqGG1bNvLZ"
        "cphZBA29j3YTKkrSea9RT6Pp84hAOyCjCXwZu59gVttBrbrkdazWTtN34jX7KCVnO0Dca6G35c9VmUS2+c8O/+nwnw3+AwjnH6RG"
        "5c/QW5+rbicP03UkyTww3hXxYFcnVhBo/SDEGibGbyJ8Rol+eXD1vhw7A2z708DvoAR24b81P6RuKC5zdP7bo2MleszLx1F+LOCj"
        "VGHcMoItiCM+mw9mPxAfzHwAGCdbFL3R3jOYunrfjfwWAp0ft0adGGEsmddAEbTCth9DMY6zSrzwOh+qFkAOL5U+/sHe18yi6ZbG"
        "xh/YRodACUdkq70WVm44b6eBnYADVdCZb9BR2xnwCuySzoBXsPuN1Hbz45JjJdJ5s0ghvNX8hOvmL/P20JbhmMG+ASoo1ELOSVGA"
        "uQ52tWQHJzZM6K0xz0CCchLNbciDgQNsW4NAChMYnCk92ELlIypS2MByXddWsQNNWJhManIoCKdmK9J5hqyaRINnM7YcpnFLpl6o"
        "JJyVp74kGQGrFdvUSZlKqOmFkW+FXofBQ5l8Hp5QB8AfNfVHOjpH+3TAIF7GGZiXHZptdaflL6ytAXDJ83yi0ngatBu1pS+J0ZIE"
        "jA8a3+kHXbdtcR70FpDLekwudXnGfaDiPDADypTzV1iqyL2iXJFNo6qpwE3KQIZWDQ/GgkjntCINqPetKx9ZFeMxF2mBkTux3Clq"
        "E7JAovmA1VNvJuI3O6k3eQWEQ8t00q8L8ciN9KtkOWB5hg0kgNQJ8vnDOzFtUktyDAoreBq49i7RmqT1qBWiE7HKHhbQx7K/3WLD"
        "J7Rst8om0KpxqKtuUK/62wtroMzQPgDrf1VRRNF4i/zBC90HksOFmvFCMSE2YzJsGkTYNEkwmzumvWaEkybsi0r1Ps1r951tJ6i2"
        "ELsacnMJ2v1gfaNlvk0OBXxWD5ctiubt0Tt0Ete9aBMfx+Ax3P6YNhFhA5wNLdeuNhe9io9NeDwUV9OjCyPsFR9woK37rbSCXnME"
        "7YCCLQeOGIWuHybxXgwB72lmicCB0PoW3PGnoEhf9x6V4FCov7Sw5DACasvbXlR0UtWYJKFc8M/XwFYtEnXA8cRnjzQ6Mo4yei0I"
        "tzpemNFnZNwRYwVbo7TMc5uqbL7TsWkMmHloEZxKm5BeIG71fTgHekbuZfK9GZk7Vex0GnxlmPd0wuLGNhJ1QEStLxGIC2K0X5Ux"
        "FbabrWDLvw5QtckcpC1G5Y1Gp45N+bhpJmw0m34VGws26dLZMGyENHBE9grq60njqBQuQI3AOtQ0ZjNaPvG9Jj6P43MzSpG5Onxw"
        "M/M5wC5Q7nwjSjHDiC7BdmOdTIFjKzM47KjQV3cf4yiHGP0Hw+oAcwD7yqimeCeH1u2imI2a1ZnAW3dEYVx0v3Ypik721luK8B/S"
        "IhiyZNOcjAAydB7JVAMxwwsYcqRFZgDkC4iXxbBRWfS9zZuRYigw5mjsWwrxfElpCjDxaVsuGh+frSpDCuPYr9GUkpGv3tfw+Eb2"
        "x4BR71ecnAEu/FP3a2FhNsEFhltR6Y5Mq4QIDvf8d6I3JqalbUVvzBUJ1SDB1b3KZtmvtxSt6ZhS5Aa0dk2jJCA2UfPCdT9qfVxr"
        "VDYltUlBuxYgC5HsK6C8JETS09gdk35UbqMofZw2EGMUBdXbIyOk06Ko0wirt8fH0Mi9fBmzThZSyS1cAzxboK1U7st26bR5OkvL"
        "Jwwn0XkZkdyPw9JHFC0fNmPV3KhHshOKEkmIfZ9ELBumHG3Hf4AMn6MbkXnoHYZeimILN5xsFjY6NOSg8w5HjKa9V4t8zQdM7EEZ"
        "XX0gyaPZb4JevgweRZP9NOkiSOpocuCER7KjqSwAtn1DS6O8aJVdDtdnuxghRmWRalZbsJVBd17u4v33hRWtJkZrHi22pOGqGAGt"
        "IVobYaNDYBB9WkOA9dcUiCbcHhVFHhVnIQ6fd/eG4qWa2mzjZCcaTTmEoamBMJG5oJYHEbcWp4piAlaE6ShT+pqyn8eUaHwLDP9I"
        "RvqJmDC2/gpj6whWDHTvK3tIw+OAI4L36pAYX5NGZqzIMZYmOQ/RqiPdCX5uwvPIqM74zcGa7ZZkzXZKvQUImKbIQZxM9MuSSDF1"
        "DngzarRDNm/yaAIBRRSVxELZNAcbZMW14dXrfk1qZY4vgQgJYLXGlm9J6xP+nRSEEHctbGxZAczyi0ZQt4bcIQwkI0eEvhexDTZx"
        "h6VEtpUyOnaaBVL1o0oYrBIqLOlcYYwMeSudn7sNljTu+Y6YnBR34URPZE7kGWe6xHsPZI/du4oOoQGZA+a7eEXc1QTFd3+h3vBy"
        "97tjYb33oC/rhcsRVmk99bBra3MDXuKZ5xZp/aC569APPINdtChBMzkct8DM3zG9lMegw8n4RL6QmyAPycyJJqtxiooXooE8lSSQ"
        "6BRrquLVl/yoXWspmovtO3IWFEFVGm1UQUxP0rthyy6buEZM4kI9E/mVNtql58+zYZ5NI2Ckjly2bU0Ldf8TTIvnHFl4qwoxtCQd"
        "WjQYV6B0Hb5Gq51yZ2wXqCDmm8Q2kQqh97SERvkTop2HIDfYwjiyMbv2Wy5bSNKH+2LVqxqRzhpIVFFuAca3FhGZYcK0YbvSApmF"
        "8r+1EURuZrgvB/Kf31I8MsdS/8Ka71e19EQcMeyfQE2dxDK0JILN8eJVEkSqJ6zIDdjREakJ5BDiuJYXtlQAWYtWfw5tmiPpcEeY"
        "9nNxlbYwoEOStJD+7Ua7vkld46Onjo743FbZBwXD5xik0VMS52l0HO+GGVtBve2XjBWamziWIzVa0oCG2rY+HfS0xU7g16o4qMRJ"
        "EnUwKhnCmQztMAHyWlDxLYkAirMrkv0z0Nw/s6b5rUzBUkEPZe1RV1JhyzBaoZT2vER1GWCwykoWh+tRLnE4k4j3oPfUpSibKisy"
        "aohqAeADS4g+9iJ/Hh6kpQUDZBEAgfGo97QoM6TYSVjkCiQpVhuZ6FbE77gkBusCOFQJvMIylg9mpeOvwpJsOTMvqMX7+KDWWKfY"
        "XT1q1HwXnhQ5ED75LfxbStoqXhOFPgWCuAWlYKoJTTXVkgwN6ms1DBhIfrnuNcFaIh9fxaqxcGafNoUWDAmNtyQj0Og8SmYC0xtX"
        "vH2nJPT/wUwP4BUa2S2sHUAn5QRFUWoikIHUQVuKvZNfy4ICjaa8WnDfVwalthmQNUEILiknUngbWPVEug5ogSoWdHElgxRaTQiK"
        "vdcABmrF51Re9kzIkEZcVQC0+doVK7yarR2N17qeIJ33Dqs95JwLT8WlHkgkz6m4CMGzZm9dn9LmWQF83fKClh9Gpx5L6AOF3Cem"
        "AjsIvM4ODJqqbBJ3wT9xGQVa+iC4abGkkCKeCrZ6DKSMYDuY+39Ej+TPbkXSDeCz+BJ8RdD4cSZBjqR5DTwCoXf/AKh8Af/t0/pf"
        "oT4/6Tt2DZ4iYgDYkGYD7on1GC5NRjIXaajaE4fYDY/whfSt30hf5xFF1OvVa7hBF3HwG0qWPJW1fG+Iwp5QVgFm2gMn6THOhuqS"
        "EnlSAsjCoz29YgQICB2iQ0IU9iCWFgr3lkQq+JmRqZLWgirncowMEFOviuTCUYPDuhWAFLbk6cZ1EclMyKyglpaDLb/RbqnSiT7a"
        "cas+KCHfgoXtUkwseMrwuEsAKsHeNxS13hr6coq4eIlKzfdCtW5Lm1X2gnnlnLtSyCsy/EbW33wL1mM/uXx3XJR0ptcWFdwx8dc/"
        "aiwE/75MsxBTn1aXI/kSbZAsqS+PS/Yio0MVbiQ8PMnlC1vetmUIFodguqB1RZPe6FJKbVoGN3Wn6ggFQWzUAuHL0s2EQfbJTdyj"
        "Ok4JsBftgG+7suHXag2rxUdwPUViQPKoxf0QLJAtr17x3XqjY2EuKR7ApyOz+P09P6I5wJBO5GzaGFlvIP0xxSDRU+waxG1MTB62"
        "SjUEsy0CWQE10RYNS4L7wXS2cQKozHQrQpuuUmsAZ9hK4qdcXvZjuUyVJP6+5HUdpyiwTgivQwmFJvtImPZHZEncETNWrBwU35AG"
        "G8COxjBrEAeeuYTMxu728SVTFMC/FqwvybyAFeJx6DSVedyFXHze2afNdcVO2ga/DdM7mO/H/79jG1PAQoYwNIgh4al/50QDVrDF"
        "Fbrf/YVjVydcCNg9BLfUkCQdMLGBWGJdc9LdN9gKAbhFfSzuqnAgGWUwNwDbZLGcaV1LiaTQqESP6kT+Ave8TUK3dUc01kz7zCaW"
        "wdUuAbFdlVPaZidD4mucZnaKgs+xIEZtVKE7THwCzPA8B0SB+y3tJ3IMSXah6iwJMp9eyjByX/0Ba1IcIaiGHSvZpQ3Qb229xCUM"
        "0WHyXL9220RUhiWd4UJHIXkYiz8SNaRTVGwuEjW1YB5Q2JGVxB09dURoy5b6zFo5jadE/LC4BP/rr4a3tLJzab28oaDbHpdi/o5M"
        "GdNdyS5Lt2mFWERRpOedRBTGmH7hV1o/VFShk9AnR3AiS48tvmHDTNdUejG/FWchjsjI2zMN8Jw7MmkP2QOkngEBhrVOE3uZ4LLY"
        "65wi8zpJ8PB0YUcIP1PYqWsLtiG/pDxLL4uBTyNKng6QmxAlFVinhtrVJBKE//duyrPLTnK7ZdC2SCD/IZVmkD6+8g3eNRFB/joR"
        "vX5rAwUHMok5DfOR5Du0z8m4KAlOj1Bs+wU5knsYWGBipYo36WGQoaUSd2A2/B660XueyNU3Ja8CYPfnGhMneTL0KjS9wmqJePyE"
        "nIyETRKhigCo6zymIoIjmm7VFA7fiRIwokx5Fk6vcCBoUr+AUtQSRmcSyNiPSCAa3Ve8OoguLPCjBTLY7gfKsVoQtVgwv7t4iwCK"
        "ckCxtIHCDc0IVFivVLaGnI74RgsX+KFoO0Y/c6Ac05ZSOuyciolQWM4K+VIBuILJ7R/bpn25zXa0YYXxlLKoyByAt4fswbIxY68s"
        "GWmBqBECcjxHyKwFxdzBtvDoB21Krm0I0dNpAqAaTAsrG169WvM5gKgHtLyotbQ92IiSQUcXK5qoehiN98QM0wNgWi0NDDCpU7OE"
        "NGvZ7rOf1bKy/LtvdTBW0jYgoEAtTgUhGWsntGnaYiCyLRjuyrCASUNpsy6ro4SgdZoRGtsxTFYPhIrHgesKggIGo01ZlAEgeNw1"
        "cYb+IK7NTr7CwsrCZ7YZ99IfmOj02XPuZcNzxgpHNw9NFndJbakTSyYtLDEIXZQGsk+JgRiDRMdKtqNRumFiTrpnUYJm8qTIUYZa"
        "+xKVGYSRtmNg2XiKd1o/uQ6ZAiIWADBlX/pKg+SMVbiixZxaRZf1GqO+ve3qQX5Q60UtdO4YiSUM1WDh67uE7JN4vJ2RXkqC9f52"
        "C6TTKVF2HOYILboetYGBMPhuaxFlmhw2Cn+01s2AAi1D7Wh1SGuuA31hM97e6/ey66ho4jgMh6hjPahJVVzLbTT9OjDqqteuLlGq"
        "WrtrRVUoa35YBj+uKMbHxkbGY44Fn2RmeWl4abmsrrWZkSdsoBgmx0m+5SB4UUxvgOL1tc7qNiBbMw/pBhlOfSXvCJgd/7B5dkI5"
        "j8ccH4eZsU8OeJs6KZjISEtfOONyJ0o4nsDkaB4iVbiovsvBeh3MGXxvuE74uEcWIBYvwFoOaWXS0q9xTfH9b/4gDP9LZWTioqrn"
        "PBq091cxfEeycorI8kBOD0AhzNKdkddM6d6naO6oim0ug+OoMdbKHINjS5YBhsC/MfygQ5GReKdCfPypjAxEPBbcnLgJZXVC6eMk"
        "FIJN3mrNR5l4K9Q1l5EiSdx6ag59rzrfaDRj4YoNyVA99NIXakyRNGp/C2tbY3+0Fe7EckIjaAae/8gBJS3GgKH35K71gZZ8Bmy+"
        "JPv8saxNYkKkWC8F3+W/+3QoWMF2GF/DgWbZcEBG27Ey5KWwq3ityoaw/JRky8gsqUijr4s1+EezfrJL8Q1sMrYGFu7betj4T/ol"
        "Xdi5te2IHdu4tlrkmyaP0JuKmwkzaEnJOzjwWuU96I7s75GDjDDDEZcCEmb2iU4POX+v5UC6R4aHEudVkkxHvJUO3fHw6xXjoo9+"
        "MSjl0lDWmbFCd5i0ueKaWbqIspMx+a6dkcfkzEXfNZs+2yjbmiXj1GAF1GvynqFJ/jHnpJw0Km1gZ0avdjCYk4ca7IxNip2XDJ7U"
        "uYoihaWSrfkSvO4Dcd+rtYGsqo26TzeotJ3xcvTHSrkU2N0Wq/BqM3mhxSPxhBprclsuFVvQQrYynDWjXk2wO5DFYgtchlJVQtu6"
        "SxFDyaFF8d4D393yo8hb93fvxvbJWgAqobbzTgyr7xrcI7ABGmCZ2ykWlrqZswq6T5KVYMZj6MfqJPgeQFQ1TM+qLT/YHTwChe+A"
        "npqwnEyBnR4wLL+0ciRzn5p65zB2n+Ykjta0zVGJeoAa2k9r1SUsqdC0KmtZlKucij/itkTLCytR43b21onGE71uoXC81/aj1nKj"
        "DHxXZEwjS5+Jxf6psDxn2Q+3kD6Qd3Z+8HQqsWT2jq1XijSR/VpuoMBH81TVd/SeGBUehKkDshHwkgQh9qFURRRGP6FqFxVVuqK6"
        "7+F9vUv9lyjgBX5CJy5QOcM8vlltkm2sfeqBbJbnSWkW5bP7LxGqO4N08ZQ/FpOEq95Q/hUrRr8Fu6TP7pZFMGfa3Ajz2TY39gLE"
        "4J8MmxsdowyjO9VbqwQpjGEliPwazEkSrc/MQ9CetXqF+Js7hIIXxCXAE8lCUQDaocIrjeSw6ITNXeI5OGNVokS/Vab6lE+SKNF0"
        "lsPwt8X+22EN5rnbiYrDw+89qDUqlPQjjO8Od6JJ/HEFpC8VQd9cmptubDVBQ9RlTRy+trlaUnPUETTptKp6lZhTLFgxqR/rRO4q"
        "MGm4s0zepRiiWjb2ZoZUJ/omALg/fjUt1mF4o46vtHxo3JMM3Qzb98wgkwpwyfml3sEl/IywHRpvoBB9F4UOOchDQN5BfX0ILT5J"
        "ZXRNdRDLK8FBRhyHjQ/p5oaKhJ9Liqc0xUCFzZ+WF264XKXHENjQXjIYIe585YrGTpPa76K4+96D+HEXC3jlICzQTQtMPaKQ9gjc"
        "1ga4qWmyK2njmEyTlt2U3aLXHaY/RsAbTBksFD0cbHoYR0lSPaGVc8ZmMg0HwcHUuTroYLBzmKo3fb/JBosJynmmPbs/iHw3Lv6T"
        "xVPGx4Vk5BiFOFZSJyeBxdS6LmHljvX5RD2TBrkcYY3hMbtNfJmIKvjVDYNJ+649AC0+wpigZVfP+n6TZF7UV3X4a2FmflfmNhxZ"
        "yvdKXh7ClAoYIl9KQyKJ8XAx2Rh0KGq3+dR34vgrcPT5sUEXrVwNxj9CF6VjtS/7PBdUWvMlfQjuaVGM0H2o5OqgvNdygq7kCQc2"
        "jM+XDZbJlNBNRxHwahbWAj6hy1Z7fCAK+7arW6IxAXFqIqYuKystoNvHae4hBuir2bkkpa+UcV98gW7W1ZR6ioOjZG5Lg0YSH0qO"
        "XS65O+YknbpVdsq3se6qRENsO0loNR4/G97lBN7LqNzSeQUkCtslgaTQlQSndx285pezB2R5cRq88W7EKFI4xtWl6iLzfKecXB9Q"
        "OsxdWJy9EePPlBsZF2/eqEiVrF/WzI6hONis1tSCKCUzJbJ8SkoEueDPZ8Q5VEFdfOeQb3hpNqz+ScFfjhhJTPrIl5Rg+i0BeIMf"
        "GEH2JN8ASURjJLuvZqYTyWvRfnVqC69F8J2mC3BwhdF0ndnA6g+z0KNgJyf9w4MwRBGnfwwhTUQ/VrijQh84iSsL8472kaTUJ0yG"
        "Y1Pc1tJgFcJfYWws68JXbO9T+S6cKn/dg6Jj9LEP9a0JmHnoRwidIBH+NxNB/zdpiIaoerFdba40vQocL6XwVeHmURJgziqULxoV"
        "RhjA+hV9CI4/2/lS3nikWC2WgMrwNQhjJaTxY2UKSsr28/2Wvaw7vEexjxRfwY1vqAMA5GQfyGhbguYnsTt8bMzIY+K7IfWMeyHa"
        "h6wq+F0X7QNWGaExJFQzOpZcA8Ebs4nTZgX0hQ6tzX6HQFr8KZ6iCOIv8RSJWncHFXUiTLrhVce7VWasLFV8VS/9LVGXdzDH9OBJ"
        "NHmWK9/9FzqhtxQt2Vey8xU7dnHVqCwnZsn5zPS1varXbJGzfQ+JKee6oITkDZKqf38eazRwPDp7a82or4L50LhOoX0y0WHzSH6N"
        "8AnHu6l7ImKfiHsygfNIXlGIL131u+VTCCkg6h/agK/WTp873sJrz+CQ3yvLu0OXC/BwPUCSHc3hT29btq62o51PiGzdiTF+nKdv"
        "grnjDuC5tlX2KxF/ZhRwEPdUx7uwihayC0AF63U6RqTLeP2iBIFX54XVmmqxZBm5BDcURS7W/PhNAvAZKNvrV681Ix7rxMdCgjni"
        "Kmmqg9eMAjUm/mycqiyobTG36orkntLjFEOVs1+VDhdB11egQNNYtPjkJMGF1dbyihRhc1LrCmysLssagVN6qRaK8a706D01IyLQ"
        "Vm1K5QSMeZexK1+qL/Glsz/3dBaWd+r8DY7BUAc+PHUfOcbeR3qen/sk+gs3qixTSVF4u1lODNOkO8w3+u7CRS2/mYIhvf6H5vqA"
        "2HwOsDlmhIfv6apY4gVpT768RAuZafqYFtIJcwLbOEwz5n3x4t/78FIfK8wC91zmEaNg/D/2LIyq"
    ),
    "scenes.js": (
        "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"
        "PQWmejanpzAZeSGbajR6DeabNJQsKXqwNq76JEedidrrCbqKOdNVdHK6CiWfyVjRXn0O6fykSe3liNEOpHquDDA6cKsJupHZuNbL"
        "dUI5q4031YGoE7150R+NTe2HNKcNMTtviWr/SP0ISDDSjUyOoZqkJtna2B4doqf4bx5p9JjKEae74C5K5UWzUdQqsPxQ7VgxdyPt"
        "yJPg1Txl5UzRY/TL75Vlier/JG1T0EbkSz02NM2Hivyah6X5o9nN/1qxWGFTg0XEsGBiq4RaNXiSJyIzTNqP3IOH/OrRN/fnfVNV"
        "P0HntfAp2a+qSwDv8guZddNVmKvbQ/OCo3ohVlxovqrI5PL1v8e+pl8/rEd6jb9z3mxl9nDr3BNC4brWA2j6fQWkhebvAXpyKDEG"
        "8BvpVw+t8WT89cNahAOjjgJJUzN1Crit+a28E9+hHm/0oj1tIXM7jvG2Da08buPUt/Jtm6AywZINKhL74zxz817NEc6E+igbE1Kn"
        "X1VFUCthDrOnTzNbySqsM8atKkFlAcaLV7yLqlM7XNN/Tcdw7gJz1shRPa+I2e2vhIKb9QbgOlQPslszSZHQXvLPCb5tacxVeSMX"
        "WztRw1ahvGFlC9mMUyisQnODm1QsIPwYreqkDRmPif7AhL8Ysl6Wa+nNPt0YKzuyLvvC1PqtQ8/q4QBSQCKUrpyMso9EfmoQ79PX"
        "RUrag9cav4menNQnJ+WkVk1CpTBkJ6WBsUedIt8gCMOS+SJ2Yh2j0W/l32u2pVa+15rR9xCuUS044kltxTZFnTvWsZpZjN30IQTV"
        "T1+Kl8oZbE1HcKlS083+eKDaLhQSA7fkPQExdZUWaUUJ5oQ3aeWNUiw00q91yjAQWF4jV163UB7LKn4NYaO0w5rI8dahaB/t3PHl"
        "Gn3eIwo/QQky2Enny3Vy1kG1hh5h29PzL01RoIhrZTq34gFHGVYzLM5CuEFeerzcCi8DxBcM7MBvLk8/ecu5tqdEpCC70DJa1gA3"
        "wNVYGKZhkiqpQzFcLzd9f2fNyseIzCiEKJawW8m3Lfdtt2uhZ/lvPf1LoysFQGev9jiEwJwKBAWkVtSpHxCXoDHFQLZW1YAayw/y"
        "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"
        "zp69sHa8YOtHOjqRpriWuGM5UeEm//8CLDkTOw=="
    ),
    "encoder.js": (
        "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"
        "OI7wW/kuBAjn+UyXJ1y3UvgHi4tBXQ=="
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
# Ленты FEEDS (сенсоры, погода, календарь, состояние) клиент заказывает сам: /api/events?want=sensors,weather. Их потоки
# работают, только пока ленту кто-то слушает; status по ним и сами данные получают только заказавшие.

SOURCES = ("media", "notify")
# лента -> имя события SSE. Лента «status» («В эфире», микрофон, «Не беспокоить», таймер) идёт событием state:
# имя status уже занято доступностью источников
FEEDS = {"sensors": "sensors", "weather": "weather", "calendar": "calendar", "status": "state"}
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
        self.feeds["status"] = {}
        self.state_auto, self.state_manual = {}, {}  # лента status: найденное само и заданное через POST /api/state
        self.config = {"coords": "", "ics": ""}  # от страницы (POST /api/config): координаты погоды, источник календаря
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""
        self.icons = {}  # appId -> PNG значка приложения (b"" — значка нет); Windows кладёт сам коллектор, macOS — по запросу
        # «что-то поменялось» для потоков лент: подключился/ушёл клиент, страница прислала настройки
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

    def set_config(self, **kw):
        with self.lock:
            self.config.update(kw)
        self.changed()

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

    def _push_state(self):  # замок взят
        st = dict(self.state_auto, **self.state_manual)
        if self.feeds["status"] != st:
            self.feeds["status"] = st
            self._put(FEEDS["status"], st, "status")
        return st

    def set_state_auto(self, auto):
        """Найденное само (микрофон, «Не беспокоить»); заданное через POST /api/state важнее."""
        with self.lock:
            self.state_auto = auto
            return self._push_state()

    def merge_state(self, upd, reset=False):
        """POST /api/state: upd — поля ленты status, None — убрать заданное (снова найденное само). reset — убрать всё."""
        with self.lock:
            if reset:
                self.state_manual = {}
            for k, v in upd.items():
                if v is None:
                    self.state_manual.pop(k, None)
                else:
                    self.state_manual[k] = v
            return self._push_state()

    def get_state(self):
        with self.lock:
            return dict(self.feeds["status"])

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


class Retry(Unavailable):
    """Недоступно сейчас, повторить через retry с (сеть, файл календаря)."""

    def __init__(self, reason, hint="", retry=120):
        super().__init__(reason, hint)
        self.retry = retry


def feed_worker(feed, tick, wake=True):
    """Поток ленты feed. tick(state) — один шаг, возвращает паузу до следующего (с). Работает, только пока ленту кто-то
    слушает. wake — будить раньше срока, когда подключился клиент или страница прислала настройки (погода, календарь)."""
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
            delay = getattr(e, "retry", 60)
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


# Погода: Open-Meteo (без ключа). Уходят только широта и долгота (округлённые до 0,01° — ~1 км), раз в 15 минут
# и только пока ленту слушают и координаты заданы.
WEATHER_EVERY = 15 * 60
OPEN_METEO = "https://api.open-meteo.com/v1/forecast"


def wmo_kind(code):
    """Код погоды WMO (Open-Meteo weather_code) -> clear | partly | cloudy | fog | rain | snow | storm."""
    try:
        code = int(code)
    except (TypeError, ValueError):
        return "cloudy"
    if code in (0, 1):
        return "clear"
    if code == 2:
        return "partly"
    if code in (45, 48):
        return "fog"
    if 51 <= code <= 67 or 80 <= code <= 82:  # морось, дождь, ледяной дождь, ливни
        return "rain"
    if 71 <= code <= 77 or code in (85, 86):
        return "snow"
    if code in (95, 96, 99):
        return "storm"
    return "cloudy"


def parse_coords(s):
    """«55.75, 37.62» -> (55.75, 37.62, ""); после чисел можно дописать название места: «55.75, 37.62 Москва».
    Дробь — через точку, как у parseCoords в scenes.js. Неверное — None."""
    m = re.match(r"\s*(-?\d+(?:\.\d+)?)[\s,;]+(-?\d+(?:\.\d+)?)\s*[,;]?\s*(.*)$", str(s or ""), re.S)
    if not m:
        return None
    lat, lon = float(m.group(1)), float(m.group(2))
    if abs(lat) > 90 or abs(lon) > 180:
        return None
    return lat, lon, m.group(3).strip()[:60]


def weather_url(lat, lon):
    q = {"latitude": f"{lat:.2f}", "longitude": f"{lon:.2f}",
         "current": "temperature_2m,apparent_temperature,relative_humidity_2m,weather_code,wind_speed_10m,is_day",
         "hourly": "temperature_2m", "daily": "temperature_2m_max,temperature_2m_min,sunrise,sunset",
         "timezone": "auto", "timeformat": "unixtime", "forecast_days": "2", "wind_speed_unit": "ms"}
    return OPEN_METEO + "?" + urllib.parse.urlencode(q)


def parse_open_meteo(j, place=""):
    """Ответ Open-Meteo (timeformat=unixtime) -> событие weather. Температуры — °C, ветер — м/с, время — мс Unix."""
    cur, hourly, daily = j["current"], j.get("hourly") or {}, j.get("daily") or {}
    r1 = lambda v: None if v is None else round(float(v), 1)
    now = int(cur["time"])
    times, temps = hourly.get("time") or [], hourly.get("temperature_2m") or []
    i = next((k for k, t in enumerate(times) if t + 3600 > now), len(times))  # час, в котором сейчас
    out = {"temp": r1(cur["temperature_2m"]), "feels": r1(cur.get("apparent_temperature")),
           "code": wmo_kind(cur.get("weather_code")), "wind": r1(cur.get("wind_speed_10m")),
           "humidity": None if cur.get("relative_humidity_2m") is None else round(cur["relative_humidity_2m"]),
           "hi": r1((daily.get("temperature_2m_max") or [None])[0]), "lo": r1((daily.get("temperature_2m_min") or [None])[0]),
           "hours": [r1(t) for t in temps[i:i + 12]], "isDay": bool(cur.get("is_day")),
           "sunrise": int((daily.get("sunrise") or [0])[0]) * 1000 or None, "sunset": int((daily.get("sunset") or [0])[0]) * 1000 or None}
    out = {k: v for k, v in out.items() if v is not None}
    if place:
        out["place"] = place
    out["time"] = now * 1000
    return out


def fetch_json(url, timeout=15, limit=1 << 20):
    import urllib.request
    req = urllib.request.Request(url, headers={"User-Agent": "espdisp-web"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read(limit))


def weather_tick(state):
    with HUB.lock:
        co = parse_coords(HUB.config.get("coords"))
    if not co:
        raise Retry("не заданы координаты", "широта и долгота — в настройках сцены «Погода» (например, 55.75, 37.62)", 600)
    key = (round(co[0], 2), round(co[1], 2), co[2])
    age = time.time() - state.get("at", 0)
    if state.get("key") == key and age < WEATHER_EVERY:
        return WEATHER_EVERY - age
    try:
        data = parse_open_meteo(fetch_json(weather_url(co[0], co[1])), co[2])
    except (OSError, ValueError, KeyError, TypeError) as e:
        code = getattr(e, "code", None)
        raise Retry("Open-Meteo не ответил" + (f" (HTTP {code})" if code else ""), "нет интернета? повтор через 2 минуты")
    state["key"], state["at"] = key, time.time()
    HUB.push_feed("weather", data)
    HUB.set_status("weather", True)
    return WEATHER_EVERY


# Календарь: ICS по ссылке (http/https/webcal) или файл .ics. Разбор — минимальный: VEVENT, DTSTART/DTEND (UTC, TZID,
# «плавающее» местное время, весь день), DURATION, повторы RRULE FREQ=DAILY/WEEKLY(+BYDAY)/MONTHLY/YEARLY с INTERVAL,
# COUNT, UNTIL, EXDATE и перенесённые экземпляры (RECURRENCE-ID). Повторы сложнее (BYMONTHDAY, BYSETPOS, «второй
# вторник» и т. п.) пропускаются целиком. TZID — через zoneinfo; если zoneinfo его не знает (Windows без пакета tzdata,
# имена Outlook вроде «Russian Standard Time») — смещение STANDARD из VTIMEZONE файла (без перехода на летнее время),
# а без него — местное время.
CAL_EVERY, CAL_AHEAD_H, CAL_MAX, CAL_LIMIT = 10 * 60, 48, 100, 8 << 20
WEEKDAYS = ("MO", "TU", "WE", "TH", "FR", "SA", "SU")


def ics_lines(text):
    """Строки ICS со склеенными переносами (продолжение начинается с пробела или табуляции)."""
    out = []
    for raw in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
        if raw[:1] in (" ", "\t") and out:
            out[-1] += raw[1:]
        elif raw.strip():
            out.append(raw)
    return out


def ics_prop(line):
    """'DTSTART;TZID="Europe/Moscow":20261127T100000' -> ("DTSTART", {"TZID": "Europe/Moscow"}, "20261127T100000")."""
    quoted, cut = False, -1
    for i, ch in enumerate(line):
        if ch == '"':
            quoted = not quoted
        elif ch == ":" and not quoted:
            cut = i
            break
    if cut < 0:
        return None
    parts = re.findall(r'(?:[^;"]|"[^"]*")+', line[:cut])
    if not parts:
        return None
    params = {}
    for p in parts[1:]:
        k, _, v = p.partition("=")
        params[k.strip().upper()] = v.strip().strip('"')
    return parts[0].strip().upper(), params, line[cut + 1:]


def ics_text(v):
    """Снять экранирование TEXT: \\n -> перенос, \\, \\; \\\\ -> как есть."""
    return re.sub(r"\\([nN,;\\])", lambda m: "\n" if m.group(1) in "nN" else m.group(1), v or "").strip()


def ics_offset(v):
    """«+0300» / «-0530» -> datetime.timezone."""
    import datetime
    m = re.fullmatch(r"([+-])(\d{2})(\d{2})(\d{2})?", (v or "").strip())
    if not m:
        return None
    d = datetime.timedelta(hours=int(m.group(2)), minutes=int(m.group(3)), seconds=int(m.group(4) or 0))
    return datetime.timezone(d if m.group(1) == "+" else -d)


def ics_zone(tzid, fallback):
    """TZID -> tzinfo: zoneinfo, иначе смещение из VTIMEZONE файла (fallback), иначе None — местное время."""
    try:
        import zoneinfo
        return zoneinfo.ZoneInfo(tzid.strip().lstrip("/"))
    except Exception:  # нет zoneinfo (Python 3.8), нет tzdata (Windows), имя не из базы IANA
        return fallback.get(tzid)


def ics_time(value, params, zones):
    """Значение DTSTART/DTEND/RECURRENCE-ID/EXDATE -> (наивное время, tzinfo или None — местное, весь день). None — не разобралось."""
    import datetime
    v = (value or "").strip()
    try:
        if params.get("VALUE") == "DATE" or re.fullmatch(r"\d{8}", v):
            return datetime.datetime.strptime(v[:8], "%Y%m%d"), None, True
        m = re.fullmatch(r"(\d{8}T\d{4})(\d{2})?(Z)?", v)
        if not m:
            return None
        dt = datetime.datetime.strptime(m.group(1) + (m.group(2) or "00"), "%Y%m%dT%H%M%S")
    except ValueError:
        return None
    if m.group(3):
        return dt, datetime.timezone.utc, False
    return dt, ics_zone(params["TZID"], zones) if params.get("TZID") else None, False


def ics_ms(dt, tz):
    """Наивное время в поясе tz (None — местное) -> мс Unix."""
    return int((dt.replace(tzinfo=tz) if tz else dt).timestamp() * 1000)


def ics_duration(v):
    """DURATION «P1DT2H30M», «PT45M», «P1W» -> timedelta или None."""
    import datetime
    m = re.fullmatch(r"([+-])?P(?:(\d+)W)?(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?)?", (v or "").strip())
    if not m:
        return None
    w, d, h, mi, s = (int(x or 0) for x in m.groups()[1:])
    td = datetime.timedelta(weeks=w, days=d, hours=h, minutes=mi, seconds=s)
    return -td if m.group(1) == "-" else td


def rrule_starts(rule, start, tz, until_end, zones):
    """Начала повторов (мс) правила rule от наивного start в поясе tz, пока не дошли до until_end (мс). None — правило
    не поддерживается (серию пропустить). COUNT считает и экземпляры до окна, как требует RFC 5545."""
    import datetime
    r = {}
    for p in rule.upper().split(";"):
        k, _, v = p.partition("=")
        if k:
            r[k.strip()] = v.strip()
    freq = r.get("FREQ")
    days = [d for d in r.get("BYDAY", "").split(",") if d]
    if (set(r) - {"FREQ", "INTERVAL", "COUNT", "UNTIL", "BYDAY", "WKST"} or freq not in ("DAILY", "WEEKLY", "MONTHLY", "YEARLY")
            or (days and freq not in ("DAILY", "WEEKLY")) or any(d not in WEEKDAYS for d in days)):
        return None
    try:
        interval = max(1, int(r.get("INTERVAL") or 1))
        count = int(r["COUNT"]) if "COUNT" in r else None
    except ValueError:
        return None
    until = None
    if "UNTIL" in r:
        u = ics_time(r["UNTIL"], {}, zones)
        if not u:
            return None
        until = ics_ms(u[0] + datetime.timedelta(days=1), tz) - 1 if u[2] else ics_ms(u[0], u[1] if u[1] else tz)
    wd = sorted(WEEKDAYS.index(d) for d in days)

    def candidates():
        k = 0
        while True:
            if freq == "DAILY":
                d = start + datetime.timedelta(days=k * interval)
                if not wd or d.weekday() in wd:
                    yield d
            elif freq == "WEEKLY":
                week = start - datetime.timedelta(days=start.weekday()) + datetime.timedelta(weeks=k * interval)
                for x in wd or [start.weekday()]:
                    d = week + datetime.timedelta(days=x)
                    if d >= start:
                        yield d
            else:
                months = k * interval * (12 if freq == "YEARLY" else 1)
                y, mo = divmod(start.month - 1 + months, 12)
                try:
                    yield start.replace(year=start.year + y, month=mo + 1)
                except ValueError:  # 31-е в коротком месяце, 29 февраля — пропуск, как у календарей
                    pass
            k += 1

    out, n = [], 0
    for i, d in enumerate(candidates()):
        ms = ics_ms(d, tz)
        if i > 50000 or (until is not None and ms > until) or (count is not None and n >= count) or ms >= until_end:
            break
        n += 1
        out.append(ms)
    return out


def parse_ics(text, start_ms, end_ms, limit=CAL_MAX):
    """ICS -> события, пересекающие [start_ms, end_ms): [{start, end, title, where?, allDay?}] по времени начала."""
    import datetime
    comps, stack, zones, tzid = [], [], {}, None
    for line in ics_lines(text):
        p = ics_prop(line)
        if not p:
            continue
        name, params, value = p
        if name == "BEGIN":
            stack.append(value.strip().upper())
            if stack[-1] == "VEVENT":
                comps.append({})
            continue
        if name == "END":
            if stack:
                stack.pop()
            continue
        cur = stack[-1] if stack else ""
        if cur == "VEVENT" and comps:  # свойства VALARM внутри VEVENT сюда не попадают: там cur == "VALARM"
            comps[-1].setdefault(name, []).append((params, value))
        elif cur == "VTIMEZONE" and name == "TZID":
            tzid = value.strip()
        elif cur == "STANDARD" and name == "TZOFFSETTO" and tzid and tzid not in zones:
            off = ics_offset(value)
            if off:
                zones[tzid] = off
    first = lambda ev, k: (ev.get(k) or [({}, "")])[0]
    singles, series, moved = [], [], set()
    for ev in comps:
        if ics_text(first(ev, "STATUS")[1]).upper() == "CANCELLED":
            continue
        st = ics_time(first(ev, "DTSTART")[1], first(ev, "DTSTART")[0], zones)
        if not st:
            continue
        dt0, tz, all_day = st
        s0 = ics_ms(dt0, tz)
        en = ics_time(first(ev, "DTEND")[1], first(ev, "DTEND")[0], zones) if "DTEND" in ev else None
        dur = ics_duration(first(ev, "DURATION")[1]) if "DURATION" in ev else None
        if en:
            length = ics_ms(en[0], en[1]) - s0
        elif dur is not None:
            length = int(dur.total_seconds() * 1000)
        else:
            length = 86400000 if all_day else 0
        item = {"title": ics_text(first(ev, "SUMMARY")[1])[:200] or "(без названия)"}
        where = ics_text(first(ev, "LOCATION")[1])[:200]
        if where:
            item["where"] = where
        if all_day:
            item["allDay"] = True
        uid = first(ev, "UID")[1].strip()
        if "RECURRENCE-ID" in ev:
            rid = ics_time(first(ev, "RECURRENCE-ID")[1], first(ev, "RECURRENCE-ID")[0], zones)
            if rid:
                moved.add((uid, ics_ms(rid[0], rid[1] if rid[1] else tz)))
        if "RRULE" in ev and "RECURRENCE-ID" not in ev:
            starts = rrule_starts(first(ev, "RRULE")[1], dt0, tz, end_ms, zones)
            if starts is None:
                continue  # повтор сложнее поддерживаемого — серию пропускаем
            ex = set()
            for params, value in ev.get("EXDATE", []):
                for v in value.split(","):
                    t = ics_time(v, params, zones)
                    if t:
                        ex.add(ics_ms(t[0], t[1] if t[1] or t[2] else tz))
            series.append((uid, [s for s in starts if s not in ex], length, item))
        else:
            singles.append((s0, length, item))
    out = [dict(item, start=s, end=s + length) for s, length, item in singles]
    for uid, starts, length, item in series:
        out += [dict(item, start=s, end=s + length) for s in starts if (uid, s) not in moved]
    # пересекает окно; событие без длительности — если начало в окне
    out = [e for e in out if (e["end"] > start_ms and e["start"] < end_ms) or (e["start"] == e["end"] and start_ms <= e["start"] < end_ms)]
    out.sort(key=lambda e: (e["start"], e["end"], e["title"]))
    return [{k: e[k] for k in ("start", "end", "title", "where", "allDay") if k in e} for e in out[:limit]]


def load_ics(src):
    """Текст ICS по ссылке (http, https, webcal) или из файла (путь или file://). Ошибки — Retry с понятной причиной."""
    import urllib.error
    import urllib.request
    try:
        if re.match(r"(?i)(https?|webcal)://", src):
            url = re.sub(r"(?i)^webcal://", "https://", src)
            req = urllib.request.Request(url, headers={"User-Agent": "espdisp-web"})
            with urllib.request.urlopen(req, timeout=20) as r:
                data = r.read(CAL_LIMIT + 1)
        else:
            path = pathlib.Path(urllib.request.url2pathname(src[7:]) if src.lower().startswith("file://") else src).expanduser()
            with open(path, "rb") as f:
                data = f.read(CAL_LIMIT + 1)
    except urllib.error.HTTPError as e:
        raise Retry(f"календарь не загрузился: HTTP {e.code}", "проверьте ссылку ICS")
    except FileNotFoundError:
        raise Retry("нет файла календаря", "проверьте путь к файлу .ics")
    except PermissionError:
        raise Retry("нет доступа к файлу календаря", "")
    except (OSError, ValueError):
        raise Retry("календарь не загрузился: нет связи", "повтор через 2 минуты")
    if len(data) > CAL_LIMIT:
        raise Retry("календарь больше 8 МБ", "")
    text = data.decode("utf-8-sig", "replace")
    if "BEGIN:VCALENDAR" not in text.upper():
        raise Retry("это не календарь ICS", "нужна ссылка на файл .ics (iCal), а не на веб-страницу календаря")
    return text


def calendar_tick(state):
    import datetime
    with HUB.lock:
        src = (HUB.config.get("ics") or "").strip()
    if not src:
        state.pop("text", None)
        raise Retry("не задан календарь", "ссылка ICS или путь к файлу .ics — в редакторе сцены, блок «Данные с компьютера»", 600)
    age = time.time() - state.get("at", 0)
    if state.get("src") != src or age >= CAL_EVERY:
        state["text"] = load_ics(src)
        state["src"], state["at"], age = src, time.time(), 0
    day0 = datetime.datetime.now().replace(hour=0, minute=0, second=0, microsecond=0)
    HUB.push_feed("calendar", {"events": parse_ics(state["text"], int(day0.timestamp() * 1000),
                                                   now_ms() + CAL_AHEAD_H * 3600 * 1000)})
    HUB.set_status("calendar", True)
    return min(CAL_EVERY - age, 300)  # окно «сегодня + 48 ч» сдвигается и без перезагрузки


# Состояние (лента status): {onair?, mic?: on|muted|off, dnd?, timer?: {start, dur, label?, kind?}} — start в мс Unix,
# dur в мс. Задаётся через POST /api/state (хук оболочки, Stream Deck); само находится только то, что дёшево и надёжно:
# macOS — микрофон (CoreAudio: устройство ввода по умолчанию кем-то занято) и ручной режим «Не беспокоить»/фокус
# (~/Library/DoNotDisturb/DB/Assertions.json, нужен Full Disk Access; фокус по расписанию не виден);
# Windows — микрофон (кто-то сейчас пишет — по журналу доступа CapabilityAccessManager в реестре).
STATE_EVERY = 2
MIC_STATES = ("on", "muted", "off")


def parse_state(obj, now=None):
    """Тело POST /api/state -> (поля, reset). None у поля — убрать заданное. Ошибка — ValueError с пояснением.
    Таймер: dur в мс или sec/min для удобства; start по умолчанию — сейчас."""
    if not isinstance(obj, dict):
        raise ValueError("нужен объект JSON")
    extra = set(obj) - {"onair", "mic", "dnd", "timer", "reset"}
    if extra:
        raise ValueError("неизвестные поля: " + ", ".join(sorted(extra)))
    out = {}
    for k in ("onair", "dnd"):
        if k in obj:
            if obj[k] is not None and not isinstance(obj[k], bool):
                raise ValueError(f"{k}: true, false или null")
            out[k] = obj[k]
    if "mic" in obj:
        if obj["mic"] is not None and obj["mic"] not in MIC_STATES:
            raise ValueError("mic: on, muted, off или null")
        out["mic"] = obj["mic"]
    if "timer" in obj:
        t = obj["timer"]
        if t is not None:
            if not isinstance(t, dict) or set(t) - {"start", "dur", "sec", "min", "label", "kind"}:
                raise ValueError("timer: {start?, dur | sec | min, label?, kind?} или null")
            num = lambda v: isinstance(v, (int, float)) and not isinstance(v, bool)
            dur = t.get("dur") if num(t.get("dur")) else t["sec"] * 1000 if num(t.get("sec")) else t["min"] * 60000 if num(t.get("min")) else None
            if dur is None or not 0 < dur <= 7 * 86400000:
                raise ValueError("timer: длительность dur (мс), sec или min — больше нуля и не больше недели")
            if "start" in t and not num(t["start"]):
                raise ValueError("timer.start: мс Unix")
            timer = {"start": int(t.get("start") or now or now_ms()), "dur": int(dur)}
            for k, n in (("label", 80), ("kind", 20)):
                if t.get(k) is not None:
                    if not isinstance(t[k], str):
                        raise ValueError(f"timer.{k}: строка")
                    timer[k] = t[k][:n]
            t = timer
        out["timer"] = t
    return out, obj.get("reset") is True


def dnd_from_assertions(obj):
    """Assertions.json macOS -> включён ли фокус/«Не беспокоить» вручную (есть записи storeAssertionRecords)."""
    return any(d.get("storeAssertionRecords") for d in (obj or {}).get("data") or [] if isinstance(d, dict))


def mic_in_use(pairs):
    """[(LastUsedTimeStart, LastUsedTimeStop)] из журнала доступа Windows -> пишет ли кто-то микрофон сейчас."""
    return any(start and not stop for start, stop in pairs)


class MacState:
    def __init__(self):
        import ctypes

        class Addr(ctypes.Structure):
            _fields_ = [("sel", ctypes.c_uint32), ("scope", ctypes.c_uint32), ("elem", ctypes.c_uint32)]
        self.c, self.Addr = ctypes, Addr
        self.ca = ctypes.CDLL("/System/Library/Frameworks/CoreAudio.framework/CoreAudio")

    def _u32(self, obj, sel, scope="glob"):
        c = self.c
        a = self.Addr(*(struct.unpack(">I", x.encode())[0] for x in (sel, scope)), 0)
        if not self.ca.AudioObjectHasProperty(obj, c.byref(a)):
            return None
        v, size = c.c_uint32(), c.c_uint32(4)
        return v.value if self.ca.AudioObjectGetPropertyData(obj, c.byref(a), 0, None, c.byref(size), c.byref(v)) == 0 else None

    def mic(self):
        dev = self._u32(1, "dIn ")  # kAudioObjectSystemObject, kAudioHardwarePropertyDefaultInputDevice
        if not dev:
            return None
        running = self._u32(dev, "gone")  # kAudioDevicePropertyDeviceIsRunningSomewhere
        if running is None:
            return None
        return ("muted" if self._u32(dev, "mute", "inpt") else "on") if running else "off"

    @staticmethod
    def dnd():
        try:
            return dnd_from_assertions(json.loads((pathlib.Path.home() / "Library/DoNotDisturb/DB/Assertions.json").read_bytes()))
        except (OSError, ValueError, AttributeError):
            return None  # нет Full Disk Access или другая версия macOS — не знаем

    def read(self):
        return {"mic": self.mic(), "dnd": self.dnd()}


def win_mic():
    import winreg
    base = r"Software\Microsoft\Windows\CurrentVersion\CapabilityAccessManager\ConsentStore\microphone"
    pairs = []

    def scan(path):
        try:
            key = winreg.OpenKey(winreg.HKEY_CURRENT_USER, path)
        except OSError:
            return
        with key:
            i = 0
            while True:
                try:
                    name = winreg.EnumKey(key, i)
                except OSError:
                    break
                i += 1
                if name == "NonPackaged":
                    scan(path + "\\" + name)
                    continue
                try:
                    with winreg.OpenKey(key, name) as k:
                        pairs.append((winreg.QueryValueEx(k, "LastUsedTimeStart")[0], winreg.QueryValueEx(k, "LastUsedTimeStop")[0]))
                except OSError:
                    pass
    scan(base)
    return "on" if mic_in_use(pairs) else "off"


def state_tick(state):
    HUB.set_status("status", True)  # POST /api/state работает всегда
    if sys.platform == "darwin":
        if "mac" not in state:
            try:
                state["mac"] = MacState()
            except OSError:
                state["mac"] = None
        auto = state["mac"].read() if state["mac"] else {"dnd": MacState.dnd()}
    elif sys.platform == "win32":
        try:
            auto = {"mic": win_mic()}
        except (ImportError, OSError):
            auto = {}
    else:
        return 3600
    HUB.set_state_auto({k: v for k, v in auto.items() if v is not None})
    return STATE_EVERY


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
    ticks = {"sensors": (sensors_tick, False), "weather": (weather_tick, True), "calendar": (calendar_tick, True),
             "status": (state_tick, True)}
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
        if url.path in ("/api/events", "/api/cover", "/api/icon", "/api/state"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            q = urllib.parse.parse_qs(url.query)
            if url.path == "/api/events":
                return self._events([f for v in q.get("want", []) for f in v.split(",")])
            if url.path == "/api/state":
                return self._json(200, HUB.get_state())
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

    def _post_json(self, page_only=False):
        """Тело POST /api/... (объект JSON) или None — тогда ответ с ошибкой уже отправлен.
        Только с этого компьютера (loopback) и с Content-Type: application/json: простую форму или fetch no-cors чужой
        сайт так не пошлёт, а на JSON браузер сначала спросит OPTIONS, которого тут нет. Host и Origin — как у /api/events
        (Origin, если есть, — только страница espdisp; curl и скрипты его не шлют). page_only — Origin обязателен."""
        if (self.client_address[0] not in ("127.0.0.1", "::1", "::ffff:127.0.0.1") or not self._local_only()
                or (page_only and not self._origin_ok())):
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
        if url.path in ("/api/notify", "/api/state", "/api/config"):
            obj = self._post_json(page_only=url.path == "/api/config")
            if obj is None:
                return None
            try:
                if url.path == "/api/notify":
                    note = parse_notify(obj, seq=next(NOTIFY_SEQ))
                    HUB.add_note(note)
                    return self._json(200, {"ok": True, "id": note["id"]})
                if url.path == "/api/state":
                    upd, reset = parse_state(obj)
                    return self._json(200, {"ok": True, "state": HUB.merge_state(upd, reset)})
                cfg = {k: obj[k] for k in ("coords", "ics") if k in obj}
                if any(not isinstance(v, str) or len(v) > 2000 for v in cfg.values()) or set(obj) - {"coords", "ics"}:
                    raise ValueError("ожидается {coords?: строка, ics?: строка}")
                HUB.set_config(**{k: v.strip() for k, v in cfg.items()})
                return self._json(200, {"ok": True})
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
