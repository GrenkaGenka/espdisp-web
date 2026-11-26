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
        "U01E2c+f/38/xeQ3AjNBTqcd72l3F/8XKZup0g=="
    ),
    "scenes.js": (
        "eNrsvWlzG+eZKPp9quY/tDFODloCISzcBEZWeY10xrI8kjOqXIYTYyMBC1sAUCCt8JaWeMm1x46T1ElOJolPMnMyt24+DE2LFiVK"
        "dJXzB8i/4F9yn+1duxsAtSSZe8czEdHd7748+3LqVHD4u6N3D3cPHx59UAqObh7dOrpxuH348HAP3m7DC3h4gD9uwJubR7cPd49u"
        "BYf3D7ePbhzdOtyDgvePbgfpo/fgzc2jD4LDveDwztGNbIi/jt4/3D/6BCs8hCYOvzzch1K3oDxUPYBPH0JDB1Dw8C70sYudHu5A"
        "nT3o5ObRxwGU+Yyq3MSusn/7N6dgtL+kpwPoEIvfh96gAPYBQz2Qbx/Tt90MvruPgwyg9c+hK3sW2eDw9/AaJ/f1jZ9TZ0c/xmoB"
        "zHwHS+CYd6CJ3aN3dEtQbCeDU9mmdXqA5WApPjAFpLkvsbubR+9QF7tBr9wvtwclngN+g5K7h/fiVpxeHMAjzOlHMJsbhw9gybBl"
        "/W338D4M/1/18z2a+A4tpqwzTBrHUetWB6cG1XqnPsi2a7KGv4Yqd2AVYAcCWOLdw7vBSxcvlLxN3sGWduHdLq4x9A9HBEZceGkG"
        "tw2ebuE4sGdcaJrEDs2KFh9HcunbL8zNz/F6wPAP7wS43FD2Ju40Ld8enJ1btN+3YBGx5KheOTWsD4Z62PiQbb81CGX0/4OOyQfY"
        "hRnXbpDGZTq8C7/hdMKIbuMmQokD6GWfR3X0MRzLL2mW79ASfCznxtsG3M73ZOp3g8s4jOxqvV5b4lOC5T6DjbmFPalTenD4BR4A"
        "OvY/ghHC2mKTseOAVcSZQh97PHE8dD+Cknib3oXveNj/9m+q3c5gGFx+/rXLwZngvw02B8N6e2a9mQlSl+tr3XrwnfOpTDBT7vVa"
        "9Rn+mgkG5c5gZlDvN1f/25Jq4cLF1y5iC+vNmXa30x30ytV6JngRvnVb5QE092J5UC3XmuXgAnxO4Yvuer9Z7wev1UfwqCthk7wH"
        "vz/6BKbDBwIPqZw2vIF8Rw63S3zr4QVfpv2jD+AewVXfhmXA7UcgAi924OEOA4i7eDikOC5t+qs/Hn4CywKHBq7v9lf73MkdaAug"
        "w/7RR7Dye3QMcWHvyQGpNdv6CmI1gCi7+pQc/TOVJXBDR44AFt0y2cFMUC33a6aFO9bmpjXkQwCEb1ZbzV4moAuxD0fjg6DT3GjW"
        "w0xQK3fWYAWpGTzqX9C64DG9S1f5PXi6nwkEiuBsYbI/5YI40q/2cTr1jV63Pwx4H9849/KFl/EsXP/bvwmgo7XGsBRcDzrldr0U"
        "pA5/g4M6+hA2rLIGz3+Xo//gcZUeV+k/3M71Yb2Gb8oL5XplEd7AiuFzvl4oFPAZF4BezOdP5+vwolyFOzDkVircKL8q4LvZarVA"
        "LfOcuVixUqxg312sR2d4K4PDLrcrWMQM+z8IkuCqjhm6dGqGvji/Sm9k6IVKvkrPeujlfMEaJ7dSKyyU3aGvrs6XuR176NK3P/Rh"
        "vd+2R/57AhEPGOof7ieNvliDXur26POrp+uz1uhz84X53Ko1+txsfiFXdkZfWVxdrVbd0ReL1Wpk4Wdzs2b0dPV59HCGhv3ywDky"
        "v2I4jocQAdH0Rwef7fUv0n/WDAo5/D9v/aWONYNcTlq2Z5BLWP9eueceHQs26KGvFuqr9Xk99Dz9Zw99vjK/MG8NvXa6NltdsIZe"
        "n63BSXGGXs0VTxcq7tDzq3Or5UVn6LVcrpCPOfVbCm7O6P8E1zKoFIxpvhro/3oB7nu6EwZnngsuD/vNzho8ZHvl2uVhuT9MFwBY"
        "51KhBvUNANxY4VwmaBRmqVYafgRng3NBCV4HJ4N8Pgy+EeQL+NNUxBFjxWom6G1kgmEjA4gYIQy8nMvlYErlNvwcNrJYkhq+HlSz"
        "Uu3NZ69z6a3g2esXylCqXd5Iz2cC+t3vrndq6d5GGG71NqAANLX15lKwpTuvlYf1S+vYfY1armWH3Ve71XKr/hJ8kWmn+uszl74D"
        "i3sdRla/WitvwpK3up012gJ86Ky3AfFVGWMNG+pzsBXS+q+ud6rDZrcT9Ncq6UZ9I8QZUP8d6BoItEH9fGeIX7KDVrNaT+cBjOfn"
        "w6WgXx+u9zvBcid47jl4k4ENwV+LYfDNoDA3l4EG6McKTErNCTop44ygOTg2NK038V362euq/+xb3WYnncqkwq3Ms9fLW+GbMM5T"
        "J04Eh39gJBgQnvoCabWgjJiqEqRxuXOEVsowOvpRCUtM9B0IEbqLiPgWIcaHTJTsEKVK1DFTQAdAKd0gNPRQyGYiXQ4/J4R0Bxsh"
        "uAznE1DWjiLlEF4wxtw++ggH+CUhPmzhgzAbnDhlLXO7uZGGMVbgNIWMsnhlNmAGuARlWN5N+V3BLQrUQr/5d89e34Aj1Eunr2WC"
        "Ji2edZKuwdFNby43V4KZ4FoYnID24cDIMYENi1wPtdKw0LjEW3QbcZ3/b7iDN4RqZ7xMmFyt1TayAntAmRGBz+TubWISHgBvQzf4"
        "R7RGD0p2SSIaENvfQw5IehDqFihXpCofIAEDtDIi/S+xEsIw3PKv9r1VrNZbrXQVz2qrPgxGuPtLcFv7cFVpNauNoLsKs8wXirNz"
        "8wuLp1MhldK3cASQLduulwfr/fob9Y1hutoIs6NmbdgwJ3tkHdxOud/vjggWNGjloYczZ84EqVIq+OEP9VPWeQpSS279K9QA13d6"
        "h2ake9i4fHbWvZq15lpzOLiCnxEUDaGGc3aqODBZErh2+CT9wQs6QmaV8CmyUNziKDipKtIsz2JTJWjdPoUj56j8wdpePPhIRe4Q"
        "gQk36j7dpY+DjZwwd5/Bbt4l4I6ngAhehPF7wSbsRrfV7aeBjMeeiQ94V113dQS3gbv7Kd5ROi7bcOTocNjH6bZ3Tmr98uglWj21"
        "cBkYTkZ3+AjLiBd1g9exmsUWn2811xBWphAJ1vsp+rSczdLHFUAG/ZfL1UYallTdWupT9Wq6iVl07GO12WpdHm626jg6a5WcAnKG"
        "HdyyARBhFJwKCghSVPEN3GRufMsBLxsAN2heZnc/0fu1TawF79fRxxnhF4nCJ7L/Bt/rWLggQgYDGZidR4mEwMpAZC0oM7gdVDe9"
        "TayUB/VXYNqwg9VNZ8cQ+XoXifG+npW1HNVNhJDtbLk6XC+3XsB3ABpf6G48jyz1EKYf8+2lOn0MaRmdxfkVTQwY2vjVeECnDfh4"
        "syYkeaDDGDKYk4O7GwBEukKIBt8iF02M8vv85fUNbz1Wm8PXN8x5xsoZLhhHonCP8LRabg3qsnxIoWALeSxh6vDSmXMpdc/GQ6CS"
        "t/b0lqFYZAtsyqcNWEeGS8+rrS7sLgwFYB+txClTJw9DC+E/tfSGXME9ulSv0jQ26EYDTIeZ6DudrdTXmp3XoaW0zCtrKtnXJHRu"
        "zab7OHIfGyH2oA+CS7xq0U9JSzFY7IJSAYaKwiSTHE4LkojY0MIxFl7dRw7YIX5RwvBzS7QTJ7N5SCzjbaCOkC1/SPdXSGm4wdT0"
        "LiHznURZUElkCEqWtM942hruDvX4gTXWDEoQHhCGvytiGrojvxUZhj0rJVtzmyOSyhSjywA9wx3AUb2jyLPPSKrB0saH1vhIwka3"
        "xaZYkEjTBVgqo7dIbiBf1weEVVC2qMSusi+wT0LAiczBUCCtermTHtDFg5sym8shNaJoYoD+QnnB7TkbAI2V7dd7rTLQz6e+Nzh5"
        "ai2D1AEQaP1mOx2uCGmdo9YMXUb0hyzlb2BOezZogNF3kkBPtQF0+3IumwUW6WQwLDdbcQAn7RBv9ywQHVTDKMx5ES4A3TZqXcEd"
        "avwMzpCvHaLIVhdJDbiNTYTPWDrbqnfWBCyMGk3AZWko9C0oEbrYsN2sIY0EH09ideTGiL0Q7NVcBcLFo9uwebN+zZpZP5m7oqy+"
        "dYbGHPL4oORSUAeQyMPEjmekny0LerW6DtT/vTk/Fj1rjjcRNpGlXjKHGfcNEcFXf/z6xh8UXesfLqBBmr1B8+26C+Ud3IcgnQ8h"
        "wV0aeHR5BpHJy7wGFqinNYTm8NgOVmzY7a1u4ilIwWRsjoIO9ssAL3EP6GPSKsYAPUPPmeX0keKVTPz7V5ud+sAGJGmW2CMTuE/Q"
        "jjUM1hbAUT/8HUMVolNk36xB7QUEDr4gtQbpYIic1XTp4YP4bRz1yz0+pBFczeM8E5w+7WzqKqNq2LYoj+BvpbWB3XVE98srmkht"
        "QfN0Kw29TyxAt19Det86N9lBr9UEugmgkb6KeIyewbIhyceanfX6kn1JsTPq4SzKOPAXSjiwwtabQBXgD+u+4pzSw5CYNR7WcMm0"
        "y5eNS+JnLAbTyfbWBw1+sWTNRpUWGPIMtU0j1YOPO9RYYiVDEg2bskg4zqGilQMzEu8idMxRN4Vpdc84d8Yqp4tZq1vp18tX5YPM"
        "TOaq13BL3WteHG9p8KN1muzJqdcGMmBdhsPBc+azadKBOvgWjwZMQncA8FHNB46Ls1gCL6CWx0HsqxukMS+QAMvX+TqgUI0pT+HH"
        "qM2tlWDmOff+MZgwcGE3GMGt/RRQl9IUibqJC1O9L/ErqSY+4mvrobRWeROGq+9ngwjIQa9eHchZUpASXyGTBcxdWm7mIMuXh6Qx"
        "A5upU5T1IKskhoOsTVzrZq8HCG0ztOGDkgMruHUeD24nLHWrUbLJUGydJAWFkCSGwsxpcUWl1a1ePYeQpNLKBGvlHg2x0gIqpLYO"
        "W5pukAiK2dEGwOhKlsahzscJfIHv00245FAfrnUOhpFjoeGYvc1YtAhvjJGy7QrM3jn6gOB1+Rpg53MlrCG8VECya+QFEaJvK4Cb"
        "YZEaUY/UwpdGHoWkLwFlpPUOtOyNNGgPo/I3uPMv4OIMrE3nccjmy3JpYqbScmHoVVjV/BL8eQ5onOwc/prBX7k5DYIqSBElHy/7"
        "1KTVMehtlKzrW+ADBPtwFTY41EAGrzHvrdlYQAc8ARue2CQMzcChJG0xO6zeh/btEV3jjaN3UL++Q0TwXRbvbC4FGyyvIzkPUdQs"
        "5YEf6TLJQVr11SEcFMPRA0VCchG0fUAqiK/ndqR6n+5IgoiHRxEj3HH3EteEeUFYGdhXJZnBQaU0X2gLbagIrRhcDi2qqXiSGlx2"
        "eLGJshNoecm96hV91SveVXeFN5UswThdWwvhWoiT5QaGrEFQIp2WK9HxWFW+uA0UTtBPOjG5bLEAB4ZHi58Fa7rink37TBRLuQW1"
        "PflSrlDKFeMpmtX28I1mu55WINJBOjmHnz85QFFoLrRlCg1VnIsMYODF+RwClrb/5Rv0BQrM42dksfDdfM6eQ4MJkMZW6dnrrxfS"
        "7VB+bIREh8CntvXGnvBXf3SMbY7ew8ev9jPwYS5g5WUg7PP24R3+UIRikZdwTtkmYpufZ5ElfZh1ygm5SFiJOLc7ZM7zgDvaJ9bg"
        "JnNiUO1OMj1ZXuteWk+3BxEZmLVy9m60ZQtoFeE/Qwq0gffKa14gFbMYKacsbIJWQ+CqRtfozeRtbvMu6gaBgg1QDWcabGy5a2s3"
        "VnMbo8M+6xzlGknb83AYUmY7UnwAaluRDXkzQXpzkywgeCs+V7YQykDCSPHi9JGXX/42UpqpcqVaq6PiNlVBhRs81+pr/KNaW+P3"
        "q/yiWtM/6quqjCpq3mCplSVf3g54sMamSDCkj1F8AUfnc9lDsgBDmwojFUOAzFv8Y9HreLPcRpq8u7rqSd4jtiJH7wTpznqrpayX"
        "dgMflfj4dlBfIwE8AsqaK6kDCqfbyWC3zoFeQw6B4BiiwY0cytuRk8eNh+e8PI+AHJV3m1hm05TZbMtzQ57z+lnXuUq9wE/73HZJ"
        "TbxRhiowyo0K4YDlZX4BDAT8glau4hO0dJXeVPCX+0aXNt9OyjdTH9+sWJ1fq3PnuELYn+6cXlDlDalc1s2pNxXdOZauyLcZ/5u8"
        "KUc6h10aKBOaICiXcCnSsPQngzVcXlr2mWANztGa961tfat53/Lmm+C8Ek4zTRoY3YBUrsi3fMy3ulWvrRqXb1WrnveNsJ6v8VpG"
        "Owmgt4aDFUS7Fytv1avDLJAo/WZ9kMaFCD2ZFPDHsDZwx5drK9lmp9par0FJbMYmy57BYt/8ZvAMnWefb3YIASx5Fs4+gCgorIv4"
        "8uoAB2mIkmWkMnp4sJg2IdK8SlTDG900fxShfPea9So01Ei11R3UnR54YPK4FQsYScLB8uE7bJFEJqRIZT9EMo9ltYS7tlHcAsT4"
        "J8i9vUdWaNtGaGJJgpVlJ0rBWRxMFqW3DvfCWAD70vPfhXVbnJ8lE5xMcOn5lxRaeP083OL8Ys5YezTabbKaIGsPvOb99TqbGhAt"
        "gNYg6Vp2rT48B78G6ZCtQhTxQF8uwN4NYZNDphs05cxcxw22U71DwmhhTs9fvgjjy+VL1jcUubNc33qnAPS2lqizeo0gLzNQn2NR"
        "/ZUF1+/R8hBlfvh5QMD+DmpE4+iE5qB7pV6/inYjFlzFQ9ypjwK0HknjP9nvvPEiT/cVAOnfrZf7uBY8fzQV0U9UQ52jYXZQH0JN"
        "ejnEz+oBZX2zcPOst5vwEkiQhTCqlKvWm610Oo16Nz0YVdEeD+x2PkQSBs8AyYNPQXsOR/Nz5hj1qpSAGCBz5x06r7y2+fi1qpU3"
        "L65SXzVLgG8R2Y+0VPakItXsGeGa5S07AxjO4HwHS+IR3uSLrncNkBKAucLp0HRFtE/hNICC4vw83P7i/Fy45LZGIzR2RLq1sfPB"
        "cSG/b3paslSfJPbEO32HqApgvnPZLGwN2kkTpXE/496R9JiLEJKCjKzbydibLG54Jw3VvI8P9wNS1Sg71dsw4thN7dX7zW5t8FK3"
        "U/cuAawIrYR1/YHUIFbjZOBefXg/r99erkP9GgIE2DeCQ/aBFnQBjQuiQ1usUgDHWw7FJi3oPNqYLeAvKEnnWIqLZVbaOkIobDMF"
        "rY2ECUmtTdg2rGSf4Jha/Mnda4MbLZboNBLhs4r/EX7GPCbcn/X+GJ7EZgv5OrUHmhtBwJvMKfg8Hg6O2TziA0PFg2hOTz27k5qb"
        "yy7MZYLiQna+AKzYDPD0rTJQnq1uZ2uJvDLIev1DZXuu7NuVNTOalADg3xXQy+bKWBbJ4ITTh0ZzL8J84Ly464ISB60XBLiImpJ2"
        "eQjY/dTM2e/VTqbPlr6Xhb/h2VNrhl96poNlO0o2B8yT5p1wEBYZBzODHk52lnMrNEN+yK9EgG+5MkhDYRIenc4h2WJedzv0GlAq"
        "LP31QK1WsAULLf0Z0PtTsnIjHXRGyd7uKHC8x4btCCpukSfCzZC4Fo+gEN2sqWfdcbj1cGJQN6ysy3fNiNLKMI/kwB8sMVezwxia"
        "7PvE9wUAh1iu7x99BKPIwnqcCNBXJOKfsWMmROQMjvV+AKDmtYvPPy98lLEPlHOjPF/kCCIMRPE0w8aYCYog7CHbplMT13vdFl7n"
        "FFzaVABHgyzZgQvsdOGkxh+0wXoHpTEDuFQZvSruRSR1qob4bdEGwGvE4gwAkcvK8f/bshqtLJF72yQQQtIfg40Ls7O5ucWF7BwA"
        "nsLsXH4O4MVJ2huS7MB6vYV8RQc+65dLQYCmDHfYZhLliv+9AOAgmzN9X0AYXZyDdgunEZ7lsqcX5wBoFBZh294ahCwdsgb7Igpl"
        "s6fzs1iARj1odtIX4AEoxZBayBXsT/TgfM7linaBolXA6uhVHNkFqPEiIshFxA/5XCF7urhQiI7qLbyNsADc/lwxdmwz9HH+tD+6"
        "V6Od1+pVtSllakOVV2WdNorZ2eLpBfliN1PtDsgQURedyWUXi0UzIP0B4Um0ZRgGoUFuAFqLKYdvqZzV77B7gZSbb/mmq+m36Cjx"
        "8ZkxhwpbQxqJLwFS8tBC+i1b2Y1T+VYwY2RZ1wP7IknNLbfCc0FcefvCSQ1jCcWLjrPCFnD2yIKc0huuW+s3B8CtykBhMiMZfQZ4"
        "7KH5cBI+uPj38N9YQBUc/gvyUmhS+ZAhigaGAApLYuYs/kQHwniRPVEuO2ccdPaphP6KBJg4rbGrFXmbPSQwt0doj42k71mkWBKw"
        "OxDHngOL3EuwkmnDzF9vlAd1n0Lo4UFgYiABkszlsoV5srs7nZ0rwrfFxbkiGenbC96D3Uc81cOLCAiqx0vqeAjhIF4lHj7NerB0"
        "Xh1y3FANF4CTPBH06GijVCjSxmvA8VuNUNdZgBqAnHtwpgBILZAMMrI1KIvk0rNUQnmWkOUNkNHynfRJRWoiZgexUAoe0DBrh5Sa"
        "XNeiy/9FmHBlrU4KULQH6pcC5Z0I7xg5Hoii58dHn5D9FJLz4rCKO532B8kE0k2lvQGyPUYdcwGWyRjk9TNBzzO0zQ6G/e7VumPP"
        "uiRSDDIv9LTYfRIE5haVBZ8tI4HHcr+a1n0pQpP2sUDfube0Jfjms4B7SLunSSnrvl9VY4g7HdCTWFfyjs7JwCJWuktJRojOmGeM"
        "DKOQCZyHZ/qWSWaWlfN1qWmI62xOVkkTcFeRsHaXg9pzu+JZnEU9JlygEvzF8xdas0knmTkiRXPf8wkG4m+bRcDEcn+QcZwgInaM"
        "vxEjf/R/PNxBIAK0uauFsJpGRaSlVEbH43fIlwMY0M+UawGpI+6TZAmoS3Q8KYl1HKmWbx+9LwddCHgeiHUr6KYIaaapTfbGte7j"
        "597YlEqa5FdsBu14c8ILy231H8//4/mXSFVg3PcsV0F8O1eeK9NP7SHHDnm1OfpZyS9Wddl6frZGP3O5+hy8XTFCsPKgcXHVmBLZ"
        "Fonhim0GIP4MjMyb7fUWvizmkSqq4hWo1V/vNjvD54dp4NiC5557Dg/WgpExXGtea9bsrmiOyzyANNFq9EbYF0uZ8UsRAu7hcuE2"
        "igurdZDIYdbIwdDMA2DcfXzA4nhy3rEKsEv6Ppt+wvn6CUM2JMV3xZpkR3vM0vdPv9oHQKFMUqVxhUWN+E3ZeiXI2zrNYbPc8rk9"
        "tOExVnpAoi/mbHMrNgMY0ZqNjHnoPy3/0/d611/dgn9e21o5eWo9g2xiqAxQXuh2sTmLO6RuZHVD2wLV9BuuAEdIDOfZlOPMQVW1"
        "VVPBGRMZTmHF7LD7nV6v3n8R8XjoWDQZ6uUX4r+rDXD2xENY+XbL7sZ7fpeCcq93vobsuRtGAXmw8+3yWv2F5rCNOv1quXOtPEA7"
        "gV+RQ/8dCXPgBQxInyr3mqeasBEuZcI7g53hL+GNLsCkLTT6E3P+EoykgaERna4X8eA2sDndq4CosecUnyPLszlmZchw5a5ePIYm"
        "MCOquufdkFGjC7A9pc6bdHCfTL4/Z57WCtNAaIgk0E47AtOgrTh7inJtra7MKaob6HFByAToV6igrbRwls5Zb7ZRbYev2fWJ539W"
        "rzTyjulOlnY5NIIEOcJQG4WvOIDnr5WH5X7MCEz32kNLDBuMPazFUyDe7pOJFBIPxHIiGjErjTCiXa5evBxx/RPrepFsslwIURRy"
        "7rzWX4ohr1r6w20hbsrX6hrPN/HYXgaCY9gAsPtyp1xp1WuijliKfP+H9TIABhROphqAmlPSCC4Jnf80rJEjSKuiNm8g7j2um4t5"
        "D5d/oJ0f6oNht19Pe24sPIPpzw3qvXBBPhG5xoOYU5S4iax7cynCaSgnIZuc6fvTdp/7YSxBaGm7jFZEw2+j01O2PcbXJiPHqaiI"
        "0tNzPL0FMmBRv2LIQe05vjTOY8wy+hl6G43aUccHyt3CTxWhBXs3+tMvGh6x7+9shgkURdKQ+wnzmqtKjE9gxdLLMV0DCNOJCRHx"
        "yuyuD5GOf4G33lb1r7qbvmy+rSA1ZD0SBjKzt7eqNfKYA9svRwwGlMBhGj6jNXLKkl8QKtRbIzEbsH6jtUELB0h/wwlEP77n5gy1"
        "Lu5EilJHJ6h8xpGSr4YkEnc393d47RQNIohGyRM5+M0H5GOnPVy08YaLR/eC9KVvv/A8epWXQz/QygPXNRpwXSaJqGa5JtkI7anD"
        "obhDEomLaPVT1O2QPHafRbEsVLil4/w4Q7e9rYW/kDdLDIk/Y5dv5fHJ5lLED/hDB8ovX+BeirmvSLm0A/1haBZhYR05iFX7IIm+"
        "IxL3RXK95OWzEF+lqcmIV1rd8nB+9vl+v7wJY8C93Ej+tJnwSdvwD7vDcosdaTqu6y5+bbLPcxOYUByTcrCBFyfPBLOeBQMqE7EU"
        "eoefYuf8Nf0KJSf6dcV+XdCv2xv21QMQAriogsYXeI/aG0qcgodafRQDg87Jk7bvToOY5vwcEqNQDx8KEWsJnJ80jMREH+iIdHoN"
        "OqmgbAYZlm8EqOuU72v4Ha1c+vwZR45xHfpkBaJezUrjpAltKOUeCqktua0m3YdkyI8OiRsZIxAwJmjFHMeLkFp4CpavrpBv7XAJ"
        "9l0etBihYeSjVGDTLoBCVa8Abz4357gBsDKIP5+Cg+FKMQxdRabLgPGjJ0cbMH8Lxx9cPXkyZLtimcNzPBusvBKqNq565n0MouGg"
        "dAppmAwVxvOuqrF8NLK+4uVChk4qXIaWuRDwbbAKEHd4KUYbD6cRVsgI8GwFI56+qxkyQbhKKna0gt3yQygsr6bn4OSupov0bz5c"
        "kZgKNJ5rjxAzwXcCPSB56nsiU6PgXrfITA4Zk7k//WIh3sTl4hs6ilGuhLEL8vkcOujm8vhvHv/N4++8vIF/qUwK5orlc+hBm8vT"
        "v7mEf7k8dlHwusipf/OmMDwFKlJMEcrTb7eM/I4MCbuYpVFJ4Tw1yN3lpVlTnWYxp7vAprhMzgwsrot5nnhej9aqmI9WCRbsWcTO"
        "1/qXu1iM7oVqMLaL04nlvU5xp7iLVCmFlQKoIv+jD1YomO4Q0A8pT9j1WthzjjCghDkdhMfKOqwDdwmP1HK1gUZrtfrGxVUSOyin"
        "jnyMS8fvLDddcl/35GDAE5BbxuckK+s1hwAiSYNHhE5omZBGHAxiw46ZiGEUsWif9aMkXOQgeIqYoZJAO3yh/XHdEA9dJ8ADEV00"
        "Os2wDn6wXu7Xo8amiBl5Hkg/zhbGEnYJcTNcVNsd4T7ppTfyngwpkvA7ylQsh9iAXhpDP3jKBG/pTYZHK4rENc81gbHCNea6cylj"
        "gWiJtS2nuA2xnk03SStJKja1UptiJUvqOPdbH9dJOskjX98PSjFy+kLBdXPjVQ9titjnYPv9GPbVf0nMfPw70yH58l6PZxw1C9of"
        "xxUqH7yt0ImWAUQ72Z3JaowxlVThLjlU4jbfAF/4jQdWOMoe841XMsE5oLHq7bAE/KjoWbywnYHEE9AxPlH43HOsD6y4m2mL6aNw"
        "ALvk2c6eWg9IPL9LklLx9znQwSfIRB4J/qMP0EgIxgvj0t1giB66z1ZgTyscEwGKOzIWjEDAQbwQA75Loi4MDMg+PmRMI1IV5kRI"
        "o2hJXncjQMQ2z7npRkt9AKAp0p2EPmRrMFT5sLiMLTpE1UWVCe58bCxVfRGkkg877R/ulQi4y4YFvg8HBk0kQyeLnbZUAefINvV6"
        "cLWOUboahVnAHcPNHoZwq3S7rRRadFTqLXiEgnKaMKBbrb5aIhlSsGUA93/g0hzeI1AKbPovYToYf/JLGjGxYF/tl4Jj2uYyoOXR"
        "nn/tlYvfv/wq0yjLyykMToaaB7LggZZSaGCeQrM3emuZwPKXWndTirummvyV/LP484ESXpAloFPq7W6H+9yxYs6Qb/fHRzehCEkW"
        "UoP1DhcyhjyuJRI3hopAKidKUxlmmYdprA5tJTeX6ahhfMnup4cHqRWj1ViW8Jhf0n39MGNEjmJitIIMrtmtq4CblzjglbQm6glj"
        "X2bpGVa7l1vdYRorMQBxjRtRuphlv+HBiLAaFTUoqgwgkveupDUFKYwqQnuYmRhjbmxIuYwVgm7QAA4ag8ytLNld0wGxu/6NdVAy"
        "yjbO2C971fEUuQP3TlOGfH4sg8gtYCfoTZIh5Nabbhd0FN0+4o+k6iqpYUBj7kDID8nrDc+b3dmn8eeO+rI4UNe+NYtGrScQFoVb"
        "3/A6oGNe8n3je8Rda9uMYbbTJTsVNnBQtg7pXsNgVzNGdWFUeaQJohYNaLFoPkfNFtisc1wLtqHEJ3BtXfsHBF2prYyKrChGakq7"
        "3wjNgqC2AbpZcf3seXkIpESW520V+fD/gM+DdC+LxUKg2lwf/rdDa1V+GgeTKDDGz1Om3rC/aUWJeTvL8nAUA53vDFtZvHRoYfdK"
        "t98uD+2LN4S3OJpS8HZ2+HaGQloiapihyEx4E8ls2XmFZV7crLbgbS/L8S4BzxRpIRv5At5OpCuxp1q4oqkfXBsEHdFxpkQ3RUHB"
        "gEBImUrOqiIIjixqtatWVUxje9kq/UA1BZHZSLtqk0Y6k0i+Z8mwEf92O14QhYG9Ab8zHikpa6h4c3Ff7jC1guDfJVGzZP+V3JIU"
        "4FNKxpnaQCfGtpMW1/7KMgCx9LT6tk6OhahO2XiKbj16sxgHgEEW7ctgxWhDAah8feNnQbTQoD40Zd50Tr7tGG6secWK8uLFSy9d"
        "tqgS3iBDmCC/YxEmEinyQCwhyBdAglyh6ewUttWhImhStp12SkgbGdWrF1/8++9f/vvzFPF7Gcev3LIxMm2luSagiGL3Kv2c57aZ"
        "Ept5iTjPzeB/QIZl1G817QEb+5t5D+ot4F3smf/O0HrYeNDtIYbGhpdTlXKf6QOjlxHqgqKo4TdrYEJTmDML1IRaFGxJwvza4xPi"
        "K55atLG5IRUjbVRazc7V5EZ+TWYzwrvfIQ5h18QuO3wwoXWMImIa72MsYLv1/0WmjuxKpZYiE3yDwVgJqGaKA1Li8HTUDwpoot0Q"
        "a276UY+6HxUxVvWBRRt1Oimra3Ery5GMp2iR6V6OlG4T/lYP0pbuZUUdQULeJWNHmJXzFjyDIAaOAlkUZmmHUFCDLERJfCakjXge"
        "MhIDp9HmMMTK622YPafAgnJ3G2YvAIhA69QqQmEzGIZ3fGJ9KcImlcRjSDGUWXQCY5Sfi7o8ypt7KHPQetRGG8bK+lPk4NPU71l4"
        "XIT6GFuY2xDd6jzFJyT/vRM4NjhW6O2Xy+kelKJWhWCYVzpYS5h/odzs6GiGOohhox064xxdJvPqnIseOByM1Q1HWFi0elM1vfZT"
        "uRxJ26RKbnEpfrAW3uVIwDnXkiF9Bc2IaQ4z1FWoYnpiTAlHL+zvU5d9QNRZAvw6zF4OvhEUYMWhfcwJgLSBHZYi8GKm4n5JxFQV"
        "nRUPrRX+9qz0o1sKw7glVK+CsWtpSrnDoJN6OSR/8JOyGtbS8vhoaL0sXzzT1pY9Gj62zniM/QiH3IaeavZIIrYAA32E1XHNLdKB"
        "JTsAu6orSVRDcwokGgTYLXAAMEf+dSVq+sFjWQwTp+7cbUQuMetQGbnHj2e6OItGCI51bjGm71x+DnXYlY2YI1wZqYNbwZN7Dl81"
        "lB7HaWQueQn51C7ZEsXKBrYI/xvhCKdY/bjK1iAqqKPHe3IqmDsdum0qapfd5zI+LTKoW7TIwowbZOHxSBAfQfsECGFJCvEag9a6"
        "ZDGa0NKncZJ5Z+SmgyR03yrbWNPv4TdE0qLR28MJDU2N0N3wFQeHO4+FeB8RyaJN2ft2sPQd7RBLOVyOPiA5LpIJhuArBbNOWHQ0"
        "VCB8J2ZoJE0lzh/FQxwEI0qBobB9fskhPXQsdVU6sEJp7bqYYb1D/hCzjGtJYc72MyT5L8yjFsBeHvikCxXm2KFpnhRIHsqpGRDR"
        "7Mh9nocZCBg5jSAAO0dvY4ow3FDoHoOM6Wec9LBgPRe9flDRhFca/56loPrQZWUto3AQesPkHUNDheYRNBE8ojU4AT2EOgyIaZ+8"
        "hBFERT7bRn4WZMUbgIqOIRC7A+SqUSsCeHMGVmqB3LbxB/R3jg2KIivXwJWLI9SAFm7zJ6TVLMLHhLQgxEzhLFBh1EBzh3Z7RQe1"
        "CB0wT8Gs2G3ceR/REem1x6gpBWcV4qCrS0WYElG1TzSKlXRlenKLDKPP4eP1tPCoPZFGSBqBG2g+bZmfdsybk6g+Y41kDRBUDePe"
        "FKxjiro6qxVufsQaOhXWCCEThnqbgNad3bTHSeFQdNgyi+RpWDfQIXg8PadQX0gIx86N13UGGsxgo3KjBzRXBgH+jHl8qqzZl9y8"
        "RQ8bwtgxXh2HgcudcqtrCwR+wqZriOMSEfCjIF3lMXVTgmrvo9BmAnbrrGOap7FyhT8YgYUjU0DtUAqhIlBdsJinWWyQL4g+BNDA"
        "WEHCbByzyyLDwXghAOnolE30A0lCtjdhouMFFP+utH1PjBjQe8DC8ifE4zsKPYpF/JcgMiygfIVRR5XJZ3bjstEt1yQWfN7DLhQY"
        "ABPP9PtsWFBFCK+tz8ohadOpbcs1Ul6vWNgPDWhfJFSdIgiZchGSZ5qI3t5NNDCLshlNtEBsAjM6R3Aut+RiqGewABoz9LJyTiNm"
        "gtbscHJN46kXkoUebClyyM01slcQ+qakXApnHUbBNRfmOgKxoAquL2bKcqrYpsRcQbNGBe24WJwLYy0lcvmCy6l4RgsSwgmweXlI"
        "24Z2x2G4ZAI+mU9h1NUxBkkI8NFCpliWXJZpgU/inMuRRzgxXpPJPKw+GR02PexQfInCEhqHeiSIO1biU2fJqKWDVoSxR0AdArIi"
        "R3NyWJZ0xz0M82pqC4U4woHYa51ILBJy0xKybDrkwNa0IgZvfQvx66vlEDKUYdaOKTRuJyQD29JjyBMIIPRFlhfrceAjZXE07NQE"
        "tLTqHTLiFzwvmQFyrrXSlLb5o+kvh4Jjr5/nPuNvCQwu6Z7oXzgXDEmVPUe2vZQ/IHtBDFJPiM0rOdDOh2ov5ywb/ll9uxfmQk3x"
        "hF772KTHXrG0YT5HHJXXVTGn+1rMONKXvpKWxHTlEYbUM/aS2LTddh5npeDUIjXPB0wfYEtC47MBZlaqVoyMcayRVswcZ+cmuvMk"
        "04RodGQowlfo6RiimCehbSl3mu1xEhidCYXVaUG6aNlShZPopHK/No3Kws7SuusQStTC09OvRGgjAglEBo2lgtgmzieFrpXJEnY5"
        "nlcWNnnFo39YunBFTlOGc30ZwknAXiZQIotFxBp5vlzViEwjrZUfKN3AW4uIhVo9wbWWYmT6JHVAfqg6YoYstMKXkrChysIGjKHn"
        "qVfipS0vfecSVDXOCyzhKK+xvsO8hWXM4h5jMhqdJwL/w7UcZ1tqB/RK61bQjQQbuh5AjW4LdhT+DnMYm2Qr9Oi4dvYakRzXkHls"
        "Z6E0Wphkry3hP2hUij+GObJc6nRHSzYfbVwDAJTADdIkFvtOsY0A5e0aUpBjWA6ktvLeEK5ysGO1LPmChCD6P+1LprOxe1expDKH"
        "7yhdvm/T6KRx5/D2ZGWnQksdmKj3h/fQTuDolkUYADR6EdaUHOZQtYFUbLqKAgA8IBx8tTpiy25YsQyvYQY9HPCa2EIBH/o/HUXH"
        "FHqOY5CGx1FvUFhY8uXhseTzcWSJ2DbQbk9ADJSV2mCG1/jxqUvpk4Tow3J1jEb+p5wRXETGUYm9ZerwpETsO+TGIm7qfznel4Io"
        "xEF7OAkC7n2CSgRWaIyT8oEmqYJVwARoq9zsc4wyAsa17tAgiuKcV3fooA0l1Kagp9zODBuKQyshuWexojujleR4cyjA9ci6ToWo"
        "zHwBWQQsU8jm/Qkox0BsfUiiQtQMU/+U93WNVsMbTrwMnJoaK/+G0QmaWmuVBwPKlBUnbCdMWa+t1RNL2M4BYoa4QcCioLUEyHOo"
        "UN7y2uwAirZrA8sVohaDrmLSAg5HtMYZteazyYCLphihK+OYFpypz7PkMRtIDIMRrZ2whIthpEmJXHBTBG/bM4R+Dg7vxHDXa0pw"
        "D8NYQ99KCpuOCLJIL06ewQik1xP5KQvUrm1wVLy5jLMZ+YLNW00uv7joslw2cvdtIYpo6oHJwcNjqcdZmOTpm2XilrbZ4mbxp0+l"
        "AOxA6OvrQ6batnwxZtvsZixxejealpgyMxGJhOm2pEdCiF1UpOP4w3g1A/f537tE1fjSuGlHHx28zX6JgUXejqZFY6vFjW26HueT"
        "eyzoHnPzU/ZoX1/sT3eE8ZHwvxTNck6zi8mN0Q0ZjpZ8VRnay7Aq5pvfJKlmh+Hq9eNpw6xjsLpJujq2fUHQtxImeS6RIq47NBEJ"
        "+G6t2nyyoC3aqflwGg8nW0fUte1RttiNipdiLUpbJpFSo26/VbPULr9my1CliNb5vY9FXqHZ9Rjr05+JwTUHav0lNn/m8BcUY3p7"
        "Kfj6xh+Mdenhv9BrVM4/PPPyer/bq596FWiFbmcpOPzN0YdHH80c/k9q7v6Z58m5oXzqtfro+9/t9q8uYb5Cyo10eHDm+UGzfOqN"
        "7tXN7uPwyzojlooophaIia0nzEZHCKoWenhMaRkYMbTTzAG1ohiEeUXiFGd9y70Y6y7Xtksa8u2FPHM6KhVqEyIDz7nfAhooKQsw"
        "TxhmkZFxjE9kZrUYvmc+zsDrEdkeGxBNadQ1Oxf686HbEeepMAhNSK+iZzJP371gYVGrwSuibLJLZ9idRTIrDN/WseRjPRfqnZkX"
        "n/c8F9BvgWOWx3gQGbcFdiBSz46TQoQQ5nDuNDDc00wAK1ZfBdRileVJaKrxugQhGr4NFytJ3kHqNlqIExhRg3+6BhBIceHyp2Zm"
        "SjMzPG6TctNy94hqKmDHhipoyNR+H0/e6+ON7us4EF8KwFm9ADbQMOGo4oXkaA0bWYRsrJbBflJh9lq5tV6PxElAEDK+Oo9cNWDB"
        "GcvGB4Bg391eOHZOQV5zLvicnAeY78m845DB379lvn/9/k/dEs6ubWkHGNlS3+3FFVLF2Sf6nyOWKd7RkiCnMRd/ruj5R6viZJFZ"
        "GCu+0dG2pIYG0rmFpybFcZKIRgYQRiNbRWY8XwwnCaVMi2pG+fkp0I6PeAbRgGoe0hmEiVa2BY1v0C1vzecoKAXDdZf+44koI9c5"
        "f/kT9XpT7ICLVMqbU6zz6WKCLnMSrQego9/csIi9348NefLndL3pd0fkXmPnm7c0Ho/mhYONPiUvnOMb5uqQGZOkiRR6IbnxX5ET"
        "JYm+TZa7SONJBsVTCxHjtE2++PDpuN+MpZyTXW8e3RRYJRq/wdZIpAuQKAMcyx0d0XV+CB0iYS8mcECoskHp8ChO3MlHMhwFYJbs"
        "4OOJTH05ndAr5wDHXuG0w1BhuYEqiXYGE9imByh1XR4MVqD+8kpIf8h7ESmBdnvr2etU4s0S/qDsnKmU8Uy0SE8noyi0zFQERmiS"
        "IDgU3bo7GrwGBdGelgtIbhS2UU4775BX9/qB+tGlYNixHjGo8tkIuPbnbP8nC7CuM2g/jauYo2G+bk9n1kmQqoXHZF/AszrHEWLQ"
        "YAnrnqBAZjl/O8iz3xWbRDKAaq0mdYALq5Wbp8k1HWeBWzmP8VagZ8R0tK5h6PpFbXq+HOe4AmyABERJbM6iToQYVET4QFHedvSe"
        "QQwPyHueHujoK8b5iXVlp02QGvVHSYBgfyXqD9mJW9Oi1LjOHKZTndWOoTtzmEhaH0ORxNImyd4q01NfCeykbcBE6aF4t1xfIVkW"
        "q7q1qwlmZbCGKLlSMmrPFcFBwxR/Zj5noYRSNCfurgXpECVlAomDs80Jw7QZKtnb7hlQONZ5Dno9QRfKO5RT+GdNa9SYlJsg58Va"
        "wlHwJvCvJprCoWGOvvEoFPRNBtUXihw5yQwmzjAt0WGJgqUoOs5xfB9DtImjeNSgmGOqJFAcfn6TJ6SnnEp09mjWv2o1to9BvBSm"
        "GfLnJGrcE4byluS8M+vidlZ4CiLAKJqzcnA7yIwsYCzrYwSBFG+AGHImNTCxfWzl+YjIpmc7Aw8i4sPCrA6lLHxcREw37HnRlicx"
        "dnHSxEG8JHEmwJSzMEhWFE6QKMK9/K47ba+F05jNZmBa2/SgEzUgJfLZMUZ1yr7T/U5ShTbbiCjbojYJBZgg9Y7ZMeJxrHeOHZED"
        "gWSLBGBslZ4i8VSN5Cf/SnY2X1DQqd2YmBx06FG06HhrkfPweuesitDBrcGb2Igcn46NyPFpUkQON3ycdOmAdpKUf/3uJ9E4GzAS"
        "NxzHm0s0dSj9s9jSblwOT2LA1kzfCnSzMuE3nVBWVhiNZ69z8kVVAc8dRfJxmtbz4vafC9RAdOzVzgYvq7XNGDzy+e9GN1sllNvg"
        "Ds9OHpwqasZG+6GX3xalSQQ/kjEr2y6zGqcCtYb26yW9Siq0mL0sXmHcoKjNtgIsg15cCIGxej2PNqPgUY6isZXBG4n3PEyqRJl4"
        "3Fp9vs/RmmzA1azVbfK/mm3Xy4P1PutJW2F2hFAuE7jv+/I+ClAFQJ2OMUpPoD2nhE9RgSDsla23tOGW/KXJAcs2H8bICt3VoCyC"
        "nH6BgmsdfawoSrazs7P9BJSQhwKwIWzYczJYc7hzm87U1dwAqN4+9D3mbt0yVu5v2BafbWXXiWesv+nEsbfDFwOCYAQy4GQD6Eiy"
        "EdH89NiZRzvyzGBvJ2y3HUI1M9jTCdvJZ2UCghnny4N2plG6FwHLKklPEHSzghyz4mH51TEeO9pZozdMG2qW6451jDHZs1xzdVn7"
        "3PxUFLLDxJjxh+P8FGyOLMl6Yd0494z1lYpP95648rOLauXHLt+qLOEsmt042eEpPK+dG17i9W5Fp5sOp9ys1Sn3adA/9o70sshK"
        "xDDgCYHr2v0E0tUT/av0dFfklrX7SPWe5L8oMWgYX4dY1YqAysUp/KN6iU45AvBjGfg3J8ezM8MnyIKeYfMOGcszCqeOWoFhJS0u"
        "MBI8FND0Xy50xSA/Thdg4p5uB3lbF2DilSopPonr4zooTNtBYXwHFNsyroPitB0Ux3eAzHpc+7PTtj87vn1i32M6kLirCVY4cYEP"
        "I+Y401ji2F0nCBgeTSYg4V/tKKz3nmAkMCveqyYuOALywVi1x1O2mj4eh78W+6UYIT1bXdIELMMg8yRhpVgGgyL9OyupFK7SREy0"
        "WglVG5/Dzjbn6KH8m/pQwvuzMaYwIUUaE/DnD3A6s6Znr9ur/Kb6cjnUqolk66CBw2zToC2csOApoJ+8lALBO/XKXxIkFBwg01rK"
        "ZGufgb/obOz4wx8GmFv5nOQKKGRUbHumM+vNVtqpxVqGSAyykUMHo+MTebhgt6iZCbV2gnQa6XNWSZqlVKC+VQV80P3wILRqYZlu"
        "aAZdm1YS7XuQOG+zaPYbPGzjdiOR1fQyn7SVK001TSrfkPK9cs29P/risetOqK1okyzVMcI8y4XzGfYPK9CK0N/obZyeOi0sjaPs"
        "Wj0bSih4kAkkH0Ihlghq9R5Hf8E88mTbEdlGXgvS89U8z2wMAOe/3OSXmLmrF6PhEA/CnsOAFSwGTN/ya2Wvc70os3baN16yfKzF"
        "yrU4QeVkS+GkBYmMaMrloFOEX8LpzXmVL5LWDHC0/cPPKPPAAcb//DN70D5ZqnJq+wWdxeEJEgzaBuBJqxVIBhKY4PuOOmSyLuFJ"
        "hkWbZPeAYkP2lPzIDpR2eylQGQV80w6tU4RDeIAvgciMsbiQMkjk3T26HT4qTYRihBaHNrgSPHcGfZFF7CZ6fwrRKgsVb0BL1VGA"
        "jvXOiqJjbg6W0yIfEFSf8/Fe+hmvruhGChIfwDZEjZAnKUoqjWNQrYsgCXdq0aNOFqPRUjksW0wo0wxhTW9kbaWqtImYkadnjYTy"
        "jDFV2YjQODz4sUROTIzQC2PaYiVLcqBQpplgYgm0ErZC1O9KrLkAfc721geN9DKG7hifSsHkSqDkCQCTLdkDmqNNbmJsNgZpkFZs"
        "JTEwhD1mhww2g1nxT0hFn4OzHCcOySY8CO0MRw+Vb0pMAeWtM+83NjQVqA1rtwrUrkTZoOCjUtBclpJW2lWGmXhyZpErnwrSPFkh"
        "V/EwzNqmLk3HTHyZzUzjSEifDuJAbTkY1wJBy7FiIWjTJ4lkUkwZIfsxvYHtAFfcRfnSmix6xHoV1hvIXgq86i1HqydrQqLqk/oZ"
        "KV22YFiYC8cTESYNyld/HOtyE+dQ89U+pv9evq7M87dW4rNxWv4OKuSd+HyrBPeU6Tylcq2fWl76XmfllOQ215bo/WY7HWVJ7UJO"
        "Xq9lNSyUg25km51qa70GQ0idSYV4D1SirzMqsfsmtbGpOkKDOF3oFBTqdXvp0KR9//6pNYCzlCZsQ4EXmZbtscDJp7wUzlZcDxTz"
        "YEyBUnCVUeGPlNVFJLIBvMRsv5hMUbIuHRBtdw8TNP2cEpBIlTuS04pEgioHKxEdN47eQZoDqQ6Jdg+v93Q2IcpLdcBZacXSNiP5"
        "Yb+kwPj7SjtzwPlvSNFiJSXaO/wiqX1S0qB72T0vS44TUsHKQVxd71O0Cit2gp08h9WIHu3ckAvka3pGjnmDAggSWtKPZy2Ajn2b"
        "PVOshsGUKp5Sa1Xl+SPpAlxyZEfzzpF0g5DG6RKgJikA+iYN8YgV8jNKFaA+kVJupMYzg8+m5SqsptURhTdtoT47l+GCOBhEUWio"
        "NNikZ6fQjNVcjHc2703f9OAxR7CREW1BPAc13lAumbihJH5LhrY1BAXvgcdjpUcWicOERgJ94ket5MuLG5yms2jMW+gdhSmBPcMQ"
        "KSU+rcS+cBEVyITsyKg8HWVsw84iTdx7XtDjVYHW2gRAIqGYIVAHkfpUl4UtMfkQyaPXT3TtRUzjc+am6NZ4yjZZtbN3o9rMSm3u"
        "ZNajFND7knl8uyTwAyl+zAC9FxCMuss54wAyfO4n3Tv8N+Ii7nPiNsWWnG+X15C2Ks+IFBd7oaT2wXXMggzHk1XpjTrqbLY4hzam"
        "lJaUcUcfASTEkoFOhcejCoTHgTHtkI39jyn3kZPJkiZ19H9xKmsrM9wLz3/35UuYHG4Zrg8AE1grVBKjnAJAT36WIoAW4Vee4gqf"
        "hn9h0zDIMLycMziYEnXLGtHqSMSaUtCqX4MzEWB6eAKiD1lwTVMw2b7TswSb52etFPJhAk7uDuCuIVHSbK9lVPsmEbXJTwbfs7y0"
        "GNdHCs6Ix3xsdutIamtd6i0u9RaUKsIfVJDWKHH1Wysx4jixaVUF8IhTdmsUzmFa4VNwX+xkwTBSB83+q/CaH+M5EU2CNjVyD1/a"
        "S/p7+Aks6D3OlR7M/ukXMAlKdedtAByuufm5YPlSJvh2JnhhpeSpLTDe7C2Kpb6HprGUhP3AhB5CL2jE659J2iwn4Zag3QcUy0gb"
        "236GJllHH4SCXmE876kU62pgBxy56DPJDChZ5tXAyeQG7sO2FSaJjXRVEkeyDELiYUffjoPA5MZhfv8jcYoWs17sAK3Wjm7EH7da"
        "Ez36vLO2XIQLMg+3o0ju9ObYXacbWgpqcp1LhHToRpcA4W3xqXQP4CYfrU04WnDyNvFo6W8b/A0jbIzgj2URIXoMxN98iZeBivgm"
        "xq08Ecwi7tigpxVlD3wqQL81POxptNRAPmqDygoGGXfSr0ej2vBSLMPhnrFCUIy5EsgldRznAet6dPh6oBg8NHdEa20i2aT8+/Jb"
        "G2LjNu8jGcdwnFNv7gWjP/2igXkpRX22LZQjQ0YyJGOSlMPkk63OQ0pxepsA7IEcy8+YnmXHf64HB2j/6EMiQTH03dE/c6R+eK3J"
        "yx1KbZqmph38gnfrBiU13Tt8wF1RN5Ky6Og2Jhal6/RTF8LTzblOx3KwgeQQ/G+EgbC31PyRwCCsk0WggIZyF1dXB9V+vd55sdy5"
        "Vh4EaQLYN/laEm28p+zrOPGrzkbqzh7ujUcIV7vX6v3L3fU+8BcwUxjHEGUEtTpTXc4dqbSRdR4Ms1Qpg7JH1qSpV+drWz989jrW"
        "xr+jrY1nrzdES0Zh3jA23LWzWaoH3DD81SnV+Ft20K9adO5Vm6LGUC0wAmW41pBHvqNoj4pkGxa6muGg5Q35TUZWuibaTY0kWhER"
        "zWnTCkUnN6Iz8t7uVynXGexXCfvzN00INrKd3OzVu6uRvSKvMe1ynvLgQLcqPt5etTStPovTulWM8PoiMBDI26cKNZYNEVlVrr3S"
        "r/9gHcjY1qaSi+vExNkmnqLL7W532ACm9x/Wy8BZkrdyA6ab0sX0gUvHzJAMc3JyHKQK7SZsM08OaqcisIY4pQ0cuCag0tGGAmmH"
        "zHSZQEBLXU0qAJHLcDxMNy1Xmo1sb91qF3mTnJUuQWxZnL3roiRkg1yuBpv8Z0RAftAgAL+kQRUfRZXhLkPNbNlInw9pIhDbIQND"
        "IAEewJ27TblA2V4Q76Vhs2AN7FuqW9jjC32XUqgjtn2fPVRvsj3yLQJ16RhYt0PB3/bIpuCeyV28Z8nO6cu15gAotH651lwfBM8F"
        "KjexONVgn58YV1J+8UFMPvUX8caT7FSBDbyWDDocto07OoNLDl3jxZTDsmyKIeKxH0k8YjCRYjEsjpY8i6hptHhLZhq5yJLhUnmT"
        "yYhbwJafnZ0kcOPBoubezNXpZwmm97N4feDfTfp3RP827EEJoyeWzHHcKqrOkae1v11yeHQ9AiVW0Kh6RKsc2gnSZo2sMRoLSfrK"
        "aFf+DJEdhpkfwy4bgWPq6//5/6RYRW1zc/GuZXgK8ENo7pzLBsfwdl/9kZR39/hYo6PY54TXAJmiTNBi5AxfA3doT+JvSvB/vEjp"
        "o5uh5sQOVHqgoNMFcGA3y9fwDrFH7zEJrHLKMmlwwOEeOKU6Eu3pdraMmIhDed5hO2F0XCPEzo4NynSYr2Y85dqu15rl17sDdNvo"
        "kPOcOrHPtDXCzGkUhUg5fbKdBaDZpPo//CEG1D6J4+m1ypsA+QGkptlUHguWh5R5F1oOOVFezsSN5XCstfV+mZp6DltyBOY9jC6q"
        "vju8kBEQSMjRLcOuVlvd6lWMJIJjpTmhoMpi+bQLBH5csqSa6E4CZ/IcIAJEJufgTg7SKCWQFxc48D++uiyvLrPiIh0C2LYSoDOB"
        "D8RKebg+gB/la+Vmq1xpwZ3u18uDLhC5gCWHWxneACiRzWZJsfsZwM9bxAzRl60Mw4cSywZeaA4BWv0QbYPlA9BBQvwhyAAsU24O"
        "1XES/ghzP+0e/fjok4BDCVDKE0PKsaBWSDnW1R5w5mPkmQ4fAkNQgytM5ZHpe49SXakostYphq2AIyBm6nwH0J/cOubwsI9I4ku4"
        "WMhQKfbdPY6Xh7I55KdadulCllrqPU6LwS37wZbPZqkFhKG48votPy4ZaIyPZ7N6W4goYOU8HNd27JfQnBTYLJaz8ZpL2ATe2RIM"
        "rl7u6D7UfucLudCi4KzrFW0PNzElhYWHaw5ZXUNtt7P0nAkKOesuPUMvxzSL+5hy6YtoIdxDVNNzB7DEzcGwpPvlZ+4YvrYq623r"
        "Iz7qb72e9aXXQ9ygVPYCKkrBM89ouJFBSqwUAUhwBjDGkAsnAMactN4QiSXXBPebUW1w9mzgXBT74/ma+kzrYQisX3i0kCMmIIUA"
        "iftLimpSSoADvD172uKULhK5dyzxYeX7c99NByxWCSyviLaHyCfS3uEDMfEMJO7znmL+fk4cHWCvhzomhQIAX+1n5IN/u+ULaTtw"
        "jl/tAyf4ByVeC8hFjeQ74suyp1aHKTcOp4fSJsJBbCOBri02+oJ5kAU3ln7g3XhSNzW6rRoTeIq243DrcggH6xVx4OMEKGc4xE1G"
        "VlbfTwtOxFlWVDf8TJJMMkDzL0q7QqUIcSK9aBplDIWCyHHIeXCUTVZPX0wapkf5GcNQIA3PKWPQgRPkLjn+9aK2wpudaOb5hFxR"
        "XQ9UJ8aQNfEFJSpyHWtlI6/o3A7rdppSSzclpOpUtVHe7FT2PXKNxstXeYuBm0VVSh9V11ZjqDKNsCNmxdtEChisrBQXvV1TgWTn"
        "kkhide7k46hf7tFQqnQk9Xzn1Tlnu9diaIwCWsoawPXwi0wCZWbiVKey1Kb5d5N06kVUpGsSmYChi5LPA+bwr6dFK8KxNaw1IsNw"
        "/L1OHf5yCsIDk90PNf7U0ac8HZLTNyHOiZ1/SsKr+wDHPtIW+Ltf3/gDRltKZeyzTb1MaO0342gi06TKWKK0bAblWNnHUS4tUd2U"
        "6+DnJLW+idLIgATgZEjGXLlK587aHRXTVMR0D2Edv+CW7pLim91ntKAeSU3iLAjYC/uuMcsukosa8/lAu99dAyZq8EJ3Iz1guzvr"
        "RCRD4Ap6SQe9rKpPhltDROSI1fHibsR7BCxGsv3OZ2LKFRSjJ7pr5AB6WYxZOHAt94d0B/LZAqXDYg4GB3cWezlpV5rl75pp0XQT"
        "FKcB48AyItXZclhCvTkxG2nvF4pxSNhMPGKgtngporBz7ByYYECdH4ta1LnJYudCXhtDCj2Whxybn/E7+Z6LtiQGt8PHGGHM67J5"
        "6i64CVJcah13O+GsaLSpki+3NaCV1dfAVkHUSnY4Eah6qdEcrmHTze5MzXl25WOMwy0Yu9oeonM6wh4gWkPyqbbDeAtcknPNsZQn"
        "+VhbbUK9UHtcc7tKzghTOBM3Bz7KeIqzfI5nzZHVQij6pleVmoJXjaR1NIEjvfAOjsMJtpCA34aWTMBKvuRvkd+4T5+Iw/IJJ9kK"
        "Lz0QKrJeoT0SWw206UoHLrz80vnnv//Kq89/+zLKAcnQXFk2I/uSbND9E5KnfMbW5hHbcNWIOu7jw+glg4YxTdOlGJOQw8S09ppA"
        "FTzP/sWL//jype+/funii0rmzEOujnPZ+62n19n2hMhse++EPSxT2EPS3d8PRH30IQc1FMk7frZsJlQoRJS/0zdPhW2HPyyPmIkV"
        "OyliGMlmnMA9Hg02HB8Mz1qkAfG1gnDMsXQMypf8Y3L578+/Zo6J5Y9APKTlj+CJ5fcCkr/dx9lFPBOA4bYOYcbak0f3L3xIJMQO"
        "5wJycqM8rnMAqkEZgTzUUsWPFafL5zgmRBD06ZvzW/vkGe4PxmfZsom8Z/ROWtq8JPp06XEcED1je/Q5RWnSZPzn2xN3h8MudkMt"
        "fEvMg8/y44yxGEZRS72MpvdSYybqS9irV8mw4DpZgpXwJAvb0tsoaZYK+KORGBMQV0h7WzJh6IB6KgFMNYcCj4VuUAl4rBYx1Lhq"
        "cc5pUdG0Y5rssVQIZoyN088SkcRWB3MJHRhOnDrIw6GKTaMWQwjOuRbmuJsx7vuX7SNB6++Fq5MkOaIcRVvwy2gD7rnxx6uniMyt"
        "Em1Arn28vzPBZdEIX6b/j/Wl45PTYh74BWT+2P6vYXztN+TAZPhYZNyE3Dwut2alRZohZywVLHEujZ+wvsqs4+T2dpRHCWtn0QPW"
        "+nEvpB2aD8NjLRq1qFaqPXmxNu3tyYxZO0W1qEu2ebwFZAolLvl5kutapWmn//6VJQC8dwws8V+YwfXp+ssghb8IFsgkQrlZN9oZ"
        "nk/DQJvcXQUlSsrPh25EnaVgCWsAH1BQYTOdyL73yC7vHhph7hJv+GHkQGWEdaQoajr0woNAhAofWmecDwbKFH5shMPmwtGdhV3s"
        "rg+VGMy7tLGIbxpsV3RQUyK+My64czrxzxzu+7Gx35T4z3Q4qzucDadGhn6Mdw+aY6QePk7oHLiBj6iDqsCrq9E4N/HwToIstpWy"
        "XXSuYxFISL8zWkA+MR/uequVTEs/ZLmXHKZ/xvOJZ++/yOr/lGT1iGhqfaOTIFueoG1jjPgo2/BBbCzKHynVBUa+fLuRmUQ8F544"
        "8VyYCnzkH514nhpceHSLDnISHzL0bTRfTL/thTxh98cFkZpG7j/Wdd1hx5N5bKV3hRyLVJTQ6a3NSp5LWEQyIeLO22KuuqfD4ygj"
        "9ffRcTsxe1JlTQ9JCpNxHD1ilGiSkJYcDBcZw66Mgcx6yEyHDHo+U1pfFgDdJRHve8paB/HsjjK/J4P0TyhML5n63TUW7RpSxMRh"
        "zYm31hWOI0sLPGW0vfhWEnxlVKC7RdsXM5F4xuN2Um6+W3w6gioJh1xrdjZtJPKpMepGN5uYrB9/BnyhHIHYj/BpY48MW5DdoIO3"
        "y+YIpBt4SNqfB/Fho58YPjH3xFp1bXWqdBjiN1LyHKhIUfHVH+F088v7aIhAehENCNCSgjUU5BXEUXsfHr0LAMKyuKP6e+zNdN8B"
        "IxmdGJuVI7vO4mhF2OEdVH78l+zJa+qSO1hx6nZlJ0wqXlEaFR00njMT24FHs0XVJcWXjwQUrW7YTvgnoXfxHYdWLjErA4hu0y2k"
        "xyBe+5cseObHJtIemm5oIlMhJnokatWrwPxfYk/CmBCSkbBG0wZFyrtsmfJI4Jyci5STc2GBMnPOJ2fmNOM7gb4I48ZnqH7u6lV3"
        "d3mJZ+ePg8kp7OurtCv0Fzfb/Hl1TI7Cytp0627jn0uKAZ4mlKfkOGWNlOjk7MMbo01C8iZbFHa6ukFHEJVs6PPYw3NH07yk02n3"
        "Ua99ic0qFjH9NtwANySpeO3XYTJ1il3qqCGWqY9+346aC4d8Tj2/fj6kpbXLYAhdrwyluUGWuLeph1xYOfZxtDPuXtIit7EBZJNy"
        "OPNg7CzNvAJJ92UCXRJzPLiHTNygp4u9OymidkyfPIfYI1mcO8aZHCO+zkwr7p/7C4r7n4iUP8oJrUwju1cCeQ9uFUQRPlYI/Fch"
        "QFciawQUl56y2PqKydfsiHFMe8eU5UwUew/Lvbot9ya6kNPGbz81Yfd9on85cgcb2Tw9Cc6+kJaU8y2eIn9awm8S09oLWvImylwn"
        "C8/Qzk0i7mL6Ihm2HYGFfcM/8E12qegO2xbdpyJsE72nCGkSxO3A24+EaWfXapse//+huN5vapTg52zdakUKY14rx9DNqyLwqoK+"
        "TlQ2LhCWbz1TMaFBvMxpLiDTmcxao7hcbhFmX/ft+MNxFnscI9vFVUYRVcWU1HhrFE8iSAZALzhOZWTFycNlqEj8SXjEaVc29SPG"
        "wqs4gTRb57zGGkrxmwmaHoZunTPJcb0gxc2esDOPTnDlafndDIHSBq1wawPng5PAUYdTiUBb6qQ1ezRV85BAWcgUi1PJQvPTUBYt"
        "k0xpSlnodJSFtJs/PTVlAZs2SUrVwpNDa0U5/Xo+zrSW0EOaBmX6OzOiTEvUYOuchIQVr8nRZl6dz4pERhXeNo21TmIBN8SiuI5e"
        "KDu6vjQ2NIM9CREiVyJ/GuNF4SmjGpzQLfMI7NCcHsDyMt0u6aCwyBF+VtGEy/6wAINYXVmxYtjB6b26EomAPCnnXVIuB2QK+2Su"
        "SzObgYcwkfeNpKQbx4dO6nPaHqYCdDao7TPkyc+GjzeWmADLcbFsijqNh2RMxLAX73JktQOJzIZi6T2J3CK0AcWeEKtlEw/1djRj"
        "eln4XDhL5GYgDgfWaDHBytLYtIUqQYi6hpxQBlMX8loV54QztvLK2F9t3jOukYTaScsYTUt9LIwm63yfQ80Yc36XdI1nPs1bWRPn"
        "FmYUDLEn7JSYy7hgRuJRJxRfOF7xRat/f13Sk6T35N9icQv/rqL17mlaMsIzxAV2fgrGt48Xpfkp8yCSdTrzBPXJxzOghSfLm2N8"
        "fOYJ/EySZ6Tr68jexRJoyvKzWZrgm6yTZ5ER933kVt4zh0zFeH4cZoN8nwnceUsm7lvnxEcuTQXPkoCV8Op8JCmllzRiEJM1QhwF"
        "4bxOTHQ5IWGEDO7PnjJC+h0bTzma5XjgpDlOSHKs51brGW+R2Gxyj5TheHJ+Y4/JkqmexM0iqi/0YjzjkYgRcbUHa/6JQuc6Si85"
        "lQNdUAqi7nE6O2WsCxxlQxzv0haTWsBe6CeQWgAmbu1jGLvG51xbg8APke2pOFoxzK+7L/ls4VE05G3myNx8px5fNsHtbRrPtjmS"
        "DHSHylkKjTMsjzW2yyCAEmbEqIPYjbbKZzvG1GYqNtKVQrJFwSRzmoUnLpyeWzwOq+fbGCQKRtkswReN8iSPLRklUzx0tOquD5FS"
        "eqHMQM8k9K1469mIsFyZRO8pD0gmyl+bREIoikqTDDGeO/9Jjegy5FjEAUVcYwKxCtp+whLYOIuHbQrhymF9JLbV9uEDjsKp4vXc"
        "UtbeKpbCPe2B6dsrpclOiILtYQuYguIWQeeDw/vhkxamwsKq8FPkh66iT4WcTEJdqMeyXajwox2rOh64eWMbI7qlkCWwLTy+Ek1j"
        "yxXnZo4hwZ3GhSTZ/yYGRC0YCLVoQSj4E6c5ewylXvGJO9yYMbq+NpGMAcf1rbGt2WMdbB7Jo8a06rnVjE934H/zA0ZrPxJGncq9"
        "t1Oz9G/tqAvKRpTAUK0AaYGsMS7UFGpJe7EeRTfpLMvT9fCx+gqVufzjO/o8wva1M8HYHbSxbblTi3cgerzd+7N7FmFyCUfFSswt"
        "oJaDxGxYT8TV2W7okX2SVV7Nv2Yj/ft6Rbf/TEreOBJDx8pEgsYndVDEZIa5GyPTGpeD/I7EDL1n8o2TjOT+mFzjfxUmka6Oclqi"
        "YoIRo8l5FTqmjLPjTBmVf0FhYXorRtd20bFZzBioy4PEntJoctgasXVLeGyrvMu6T/2b3Skvu2mxRK/EpmzUIZU9tqboMZK6B/O5"
        "+JzumOdyPgcFxiVxR3XDjFIucNIgW91wKijmJqlVYuzwyvGmd2U7fQTrbcXw9RESvnOUkGTV0QRmMF53Pn26d8/Ssg8Upr2OGX9V"
        "V10lTryuZOsYtm6IRvxj9uaz1704K1vQvfMSTxxlyPUKPprj/NRE91+rv/x4PbqKaERrPbbN+XHa/mMZ501l2yZk7zlDQx2T6k3/"
        "BSzxlCjnCRni6eYe3w7PSrjyH5MFDtea15q1F1mihMq2TwDXi3+RkT6waOImeXXsIbVw9CNMloYWYkQvYEKOe6EK/s2xpdjQ7IOA"
        "qnEkYj/4mOU45fpHqYiWv8I0CSoxQkxeBJ20wHf7kjizn8VmNEDaBiN/xqUn8AQhJhqyCuCNspGE6Ptn/Oj7QhJhX05igmvVs1mM"
        "WX/GZDg4X3PSE1yrWrLyCdH70aqmMPtY8fvtsPwm5wI750nz1khUEE5zdNKxwfelJqXXMeG+uusow3bWhAWaOkbzMvS9BtcFreT7"
        "axX5vCQ1MUSngKTU363Sfyl0jchTEpMikktojZIGVJwvzKMun3MF5ufw5q7RQ26hgA+VUDLuKI8IXnoO5F8rWZujwSGOwQmgCy8S"
        "o4j/KzsUkdP7vnJ9ig8h/ivWxKg4bPvixCVuZDt8lPfJs17MNNCIYJfCiN8Rk849upX3mYY/usH+hVpEarQ5Kt44JhP52AkLLqlb"
        "usP631O+jXSH9HIdjN97vkaRvPEn5TM8mzJw5pfEgHGsQOWcGJ0HDhbj1j2gl5jJhy1JiFd5n8Kef6gjVd/hrDwox0Ub1M8pO1Hc"
        "egIM+B0Zq3AyQFFl6ch3NE1+q8FC4pId3S4x5Dm6HbxRb9XXgH0OXqoPrqIaAJ3FYFfV+6z6Id8xkC47q2J4vpuc1msPwM+FZrXf"
        "HXRXh8FljDqvOK8biveK2YHXLr5x/pXvAl/88uWX37jMlIuycKgP6sPSUPo27P8b5k0fnk+pEqeajLKd9rmVi6tmi90egVpF4U5P"
        "tLL9enZYHwzTQJGZ/U9tBfLIJwNevBmGS14gZSc8svgCYnj69wkdwPdSdKE5/cQum8mIvp6V/2TNfJ8c+B6a1M14IOhGGBtm2Kev"
        "3/2pVx5uXhpu5U84tmFABf6XydYDn9kLUZX4aj8hu9iwWdt8A+lHXDwr3CGCJ8n52WECE4NMp1JO5Ei19lDXpKeJ7CvSaSYZ5/cG"
        "J5dhuF//9tcr+POf5PeJZ0+tY3xR5LqGXm6wmJvi2j9QTgH7AqpUHHhFI7cX84CUW63uSOJYi+J4TwML+OmeIUw5oqNKIwWiwJYS"
        "L9gGG/HrTB3Wa691Meh+i8hseuUselnQ4uX6kEforDbWUjlV5aiXsw3AmjJueEfqDn7p703oBmr9OZEZmFOMYVUcQELYJzIZPMPv"
        "2uCaEkKIfmhXJyTVxFYkURqZ21FyP1Qz3eTsT4ABgGgkYs1k7gNqgk32JAILAldZ491A8gjiuPcxXOjRh0m5IPprdVxsWesOEf2w"
        "vHM5N68tLeqgC/yWTl8r5EwHfmD6WSwRsD5R2lrJDlpNOMszNHhrVb/6I8zyhlgyHGQQcOxIrPD7koI3ZZeg6IB3TZnUSgwAhb0b"
        "dftkOIJJeWGISbl4M3YyXs4VMZIcuZTtegQ0YXlQj0nNuzTuttExgCX/gsVtJZWqx7tVexk/7vt9trbYd2II4rtdFRiAE28dMHIh"
        "7I6GZmmBrpgyD6MFoBr0Bl0u1ifeSMyV2Bycb+ObcmeIyddo3SJgLQ70M4SzXlS6tU2FCtzFs68kdSDHhxd8aNIXj9wr5+TRyATN"
        "YZ3E2fGUgIA0fa0QkN2XvLyYQxPxs+S5hAX5EbMltDQHIj42gRUsggsdWvQdPrq9klFwqRQ4KOogHmw6NA6pclXCjn69eg1JhoTZ"
        "CKBF2ucOR5V4qPuApvaZmuPExhLdeY/c4dOcZglZLC7lutHHg617PuUVsQ9CAo5yCMhyooP+Q4ZjinkT7yE/qwfA2ubq5iOk9Xjk"
        "LB6PlKsjMVUH906H71hJO6iGjJ6rKyAIEBV6A9YCLwfDnk40x7eb9MOmOlSSDbpxqgBfQCcHkx6slY1D32Mh3jBOfihB9kuBvtTc"
        "Fv6rXp7l7lh0hFKkUnCyQ2IlLA8/6UBzup8Mne6S/TZnZwvXtn1kNOlk5AHIgb8FYIfjs5V00WyYlta6lrTe8oQUGAUxgZ5KXNKj"
        "B0znNBe/fzpUUDlUmel1oG/vfMcpPThnM0pgD3+jtFV0fQA2xV/D1Piw+oqIfMrR9ZMC60/X/fTx9ZVoRTZr6g7imGQidazUsGTv"
        "nDr8LawEWeFQ9s1d4UGjgJO8I3cCHYBkl/KAMeBEXiAVWaTxqUsoV/eblEnsc8bZCEApgSUdRjTeTUoLwHfj3MVXX7LCNGNPRmvZ"
        "L3fW6rbW8ufEK39BFuEfygR1tDQSvN1MYSJsAHpzSpaNcl5SyxZzVkTly+cuXvn+Cxdf+q7VOd788Vb19wnNMel6y4n75+p+rSDL"
        "wjAkR1ku92ueD/ENo5SMegTAemXM6COKX9SHDMYFuv6dEAP3bdILnQKs2NZ5OFN5ilZdgF8F+lWEX0UTobr4GK4DEWrwSYYNipHJ"
        "TOUSQGASTfuntug3OYDhuBPQPZtdzrmqA0eJDHAcccQzHf5XIw0oxMnk5NVzqEfEm4B2GehkoIWsiTD48RTPEU9T65vScpDLnh3Z"
        "Li1vw2TzsmKCA22b/t9TNMjP9Rhf2uRcjkFS1IlGLznJRsPzPW6wZfRs1ObehJ+L2tUzY77WhbbgXzbbV9tIODaD79ERt5ptAwZa"
        "79fJCBxehpw615pDXOKExPnbiQUc+3JomnNGjjJqz9zgEQ1JkGObDai5NnoxnhBjUkVMaT8eNXw3PFY8U5mydM6zmN8WlpRWcoZV"
        "RdoIbKrp2REATaUG2pOTsqlRHrzABGaPebtvfjNgInP62Ius1sKWfYvxTlQHm59GA6tGdZasJmZjtaimjHClEX3n/OxUcRN7pEUf"
        "TGtOviHh8qyiiVFP63Ubuf2LissQQWvJCK3fHY3FZyiCZb51FwhLB40JyoLtgHVIzRrkNfskkRf8+zTRF03qaaCvRPSksJnwAlNg"
        "n4wm/ZPo/ScZTxVOBPqZuZZMvSweFN2NngPzophBlQpYecU6Kq9Yoqoc7WqwMy8CcZOjk8Ukkkk21twMCVTk7bBkGof0rARrGU4L"
        "Z8ysK/bXOc0NJwKraK53NmJK07LNBIu4Wul0ucf50siUloAIdISONaFKtBM1H21xrikWh1Ik56tS2CqqkwRuktM6d5puNdIYOfUk"
        "tJEe9kKrW3hR6XGo1dANATANjo1x0yr32D/eSY7ntTcVVg7GJzRKRMhRlNxmlGzn5trktcBFYXMjHrYEpXAXPw4HTxNR4Imj33wu"
        "ZEPxR5wJlj0jhWN2bjhm5x7RyU7j31HiwId64MPJAx/2IvHI4Rg7xkFWKi9rPp7TYDD5EI2bFMutkudU0XOqJM4p6uSf6LkObQ8H"
        "Fh7/HYvfKWhCnIeVRnu93ljc/WkssrMwuGE/BYPDr3n4NT8el5PsIZmT/70tzr4rvlRGgPGkHOQxU/qPjm78pyQOYgWXDHx92aHE"
        "XMJSF8q9dBgX5rODYT4VTkZp5fJKxPq1xyIjQmkTpJXPiLQyzkq2spkd1IcsAEYPx0202uHHUGdyzycYqcbSQ9gi3Lyp6CA1CXQ/"
        "dqRiiQoJslVRHsnHIKGYo0HlY2VzJTvo9oeA1DNo7gN7XVnOryDYhj+hTQLhhXw8WmzNdyFRzidwageMiKAPSsOAO3kueA5IN07q"
        "WiDSbaAaqNabrbQUP0XVI7blSPgZU3Tk/1DuQD1h+KhQ6kHnDYcgVCWpO1XSoQ9h9ayQPXRUCMqtJBKFSg6Sbgbf4NHSWEbIR4YZ"
        "TTPS1FZb3W6fzLlNwYYUHJCHD3QFK3P69Gk8KfDnJJ4AOd/01XH6tmUnG+RCUx3hpOOkJZPkJUFsFB++pU5CYlxWHfak2lChnNzg"
        "CTFYvBMnRxgfUwFFFriU0wVWQBxXtaKXJcRVcMhrfcAtSlrasBPG2FTkVHRIDNU1NqxCMlKfSJRVVTi3tTCyeNXR2GVatKNPT0b3"
        "jfLQi1Nza6Kz1SQ2Hc3X0CD2x/GIfgqJcyEGdeJSJuP5X3C2dhYxk6EOCu/JYuCeQvKkSU3C8mOcvjifMaYy0HlmWa++zcoB1s4/"
        "KVLCldQ/sQj7ltGgM/D4KPrS0xOgLiS2JyrtdlQC5ps0lDtI2eAOlZwBkbncnuiw9mhbyS4uY+0qqmNumkntYrx7x77kAK0jWDdp"
        "vMN0dKosWng+UCYJdyOGffEGDNaM0mgYGTcXtFw5+meO5oMWUBJTVHvXfRi6Vqz2bju2rFHyb/fpCnNuRi7toxMPs1HiQWsJkjUQ"
        "Rb9DMro6M0a+oy0OfJcvX2qkiAQy9BK1t6IVrHdAtCREKqUWT3AMdR0LxAK0bJZ3PHETN8qUwqjRJdvVbEVJedlEoRQYajYZXYhO"
        "3hgsSfUIfuQICYI+0XeGTN4vrqah/zCwHW4qtscLWpyvZTj0q3JwqWx4CP/5a+UhBwbBhcSqfUZMIheCpz5NlOjHRJqnwkQPxlvF"
        "iiZH4pzPjfcIu8YK6IgKMsSPI4fzPNHQAzuSNyE+VJ5FOUVoDBFVkscc7GfHc7/e1NqITk/FnUsmp+YSRFnj1E+jJyjmGitzISmX"
        "ipQn4T07m8egDqeRccX5xUfpKDpMJtxkLsNDKnIcXGSKRhRlSIfOdcdpM1feBuV1sgR/pxfsnUZA1/I0jCp9eUIC1GhCQDd2r6iT"
        "3EyAc4nKI9tj0+JH0tbF07oqgnYNAHpupr14zY9ZNFIA5Y5BVPbq3V7LDpb+E5dO+ovog+AXXNLU3HhpUmVzXH/WPMii0O0SRWCc"
        "BjxilvARpwMnoCz2vo5i6ei2lQ8cm/lPpbTyaK+nTFD+59BljSeBxqi1pqFBZjVWtOOWP5YerOorwhT8IPdOIU962Yq4d/BJTiBU"
        "PJ+qiUQCuWgLNLcJkviQNB5RYtMkG6JR82H2vI2ei5SKZBIOn9VR5yjMQJrUZ4MeB4WZj0F2g78a3D1OO0TI+0okbhGHixv2wnhV"
        "zSOj8WMrb9zjM1lpVVBKK/xnTexFpp3YYLogj9H1ZCf89UqMbhauhBgkn9U+Blsl7U1Azv38M1R3ZorVwb7ID4EVQfFz1JF9Br3j"
        "iIAq5dqajax/QSnk3iNXlEmSoEGv3BlvgCiW9GhB6WFLpbhJxallCF1isFhTgMLb8ocySYJShztYy8Kc3GQMemuVB8Ox1p7Eju+S"
        "I8pukkfB7l+3hOeu7JtrYllDs9r+nw0B+3bP01sxTqV/miAgcO3ge1k8noyv8MTgGNP2SzpfHJjChsgYR54CPmPk52mN6R+dUpgf"
        "Y1RJrCRBGTzB4oe2nMO0aOhwDivaRIP24JlnOgiCOJrQki16u2tucyCHfIejP9nBCm5qQdX2Ent2kfcwudeIkbn2dv3Suy3JnsxK"
        "vOaMgN2J38H8lX4mdRUVe2yQI5rxWTuOG0epUXGLiotOdKMrSmpDoao7FKe6wNnwwvgAR9JBXIAj+eQEOEJ1BjVLERi17gxVP7a0"
        "KUkBZJUJx+dos9aguuGqBapocnQpGqbHCWxidRQRmdihorXMRIKLHD/pS8FKWJeQpjEuhjen95ulmSCUWPTCdi9OG7abgkRFtEtR"
        "rQktGwNARzIIu/R3dP9zKUsmFjkto0Z5SMthIIogIGggQQXsoTlqPgqQkmrbiBC1yEnFdlQ3KV+RbB1wyQJ5kmKHYibjkfmmCGoo"
        "X7LN8Yab9gUpcRipS3ZUZvJdO2cFdR5uTgpehOvomrImRe7xww259vcA9antbG990Egbq1zS+D5KZCATbKjzyLGgi05ejTHGxcOR"
        "Wrz4ADzxUhrZC9knglTqVSQkj2xNQjwedLnflKA80gTT9HjQvCA9SaTken+t7kRp/il7DKO2LN67xSd3yJfWUDu4+q5mkYUa2xRY"
        "mLO93WWJx5fkCX776KNQkWkpzw9buy9LEgblc80+y9r/GnhrnkaceAjg3dVkQvLXlM9Z3IVukNoKxS+JCshkyddflpbUY997upQk"
        "5o5xUljEkxGom9KO4SpIhjiL61AEJU7qZ/lTkZ8wN69jNqiJYe5toWcekgMdp+Gw0rTctO3e9OFhJ+wow/J0aWPl+q+iAAAVy17t"
        "maDRjaWA2W7X9oTfUJ7wQlJCRduB6VhGYGz3RG14PeqqG1P5nrpZI47vK3Xdz5Yw3oeRPfUNljfwiV0otXWWgTPshXmXQvEoH8w3"
        "nXruQUBWX7tD9iLekLGRBON4hdYoyhCg/A0BkKRbuBx8A5DgWcp5wCQtKsmSLboAH8To0uSEuWb34zyqpnAAmyZOpoTGYm1fH7V9"
        "jRVKEL7MwbYwIeAIuf0ce920Ru67XIZencPHK/Jdv1sJbfN8u484Xyh2JHpUv6/Ro3t9TUzVHCu3Q7aj0Ut26lqc6NT1qN5cePB/"
        "cvg/Dn9z+Nvgq7uBHUIjQWKCtyBBWMfuXTHz8b24xGVvfrI/xJTOW5Pdtqby26pMctqqTPDYmptGwVec1lWrPb2rVq/pqOd+R9jx"
        "y1gf5L+893HhiXofj9FVPQVvZOqNaQ4Spz5tQ6svp5RkGhbxjmRVdnzrl5jEYWmMidvykAjsG0ggcWiV/Nc3flZw6a5dJKCtIH0q"
        "yM9nHF3TCxP116DTs526gSLCSBz9uk1TGXuh4+YO6U5p51TerPcHdssFHoVyyTYmx1L0RND1XOUQA1rfGsKBx33rGyez2WNn9i3E"
        "R7vm9jHkNRBpefg7M4NSJteaWbSL3QxFhZWfAJfR7ipJUBRjD61rJDpNV9ZsQdb0SZetrWviwmsTiCautWOm8SgUkp2BxaM+Fuf+"
        "+smPJm3gKGPZyowjQxaeGhlyXAVhUxMd7NTW3EiaA6/4apeYKoIDZ2OCB8yRC2MmYjkknxcej1BRK9zQpjs0ninIltzpuT8L3VKY"
        "hm45pqN5M8bTXAIMIyC0Ob2EqzOd9f6E+AvOoXtT0Nyz1+kooAifJfgkwMd3SN4610I2beqUJ5Wmk/FE5QyNyXgyKRjMX2tAlmmM"
        "g54Q9RM15FaW5yZCr8nLSsSIiH2caG+BLVq8T6DlIQn1bv9/LxrMdHz/OBVlcS4ZBcw/2eSkLi9qc58JeGCLudR43Il3dxSfinN6"
        "jrTcr5cdbQeCsEnQH4mmSitKSLn2pue0YpN1mPkFoGWWsNDMGZTXWxAxwbB0FI8u4tO5jUvFNhk1GDPU2QyHC8CssFNldSh65qjk"
        "aO1qKNDFkFcaE/lt4GN+MQwq8OpqVKh23MSY3PLx0hREshP4odJ/Ti4sJKsmcHKTYj7vJoi4vRjqCMx+Q6wSs44S/e5j5USi8i9q"
        "lo2cSrBMRoE81rQTGE5mAh8qpxM37CexhvcxxjSq5JGn/JhD7WoIybF5WZNvYn9TILo9N1QflivRjOA9xZ7TSdBRnHqTIvi+S8HF"
        "LQ50Oxsc/gtFCqVg5syCHmi4fAc4yte7vfXeQGKbajcbdhYKXr/4+nde//6l77z68mVS/OzBRCSbJW4DpnHgIhSqDTr73zpuHk2Q"
        "t2AnqA96tewA9r6exbj5mOg6fT2bzbodIkDexFiTqnmN4mjDHpDUgfjhVEpx07RHt/WiYGbwyloJ81BgVHZqfxeY9A+PPtoKA0xW"
        "BQOyRtPD2We/pTp8LkhjuHgRNeAu3eBMFff5GIalQDv37Lr9yin4ktJx3aK4epM2R6QauyQSvy8RmrezeA+coMW8xOcx5l+KBmxF"
        "2P/UXkA+TxRwT282jXaPoz1T6neSWLC8nWcFJ2sJJ/KOrDH7UH1hcnJQ+HpvWdhDSy9MSQ4QUgP3/ACKOqLiAZ4L2ht4eID+Y5EA"
        "zdaJ05H/hHzqdo4XaNC9XHuwJgcSAtKOcudbommTPDwfg/E9qsbVKRjX3BCgY3vK5iYdnHH91KuDMcEgdd4956jYMSCLgk7mVQjI"
        "Ra+Hbr9W70+MUCGBiJUUDRXKfGs860UJZc/2/mZErPq9KTGSb7O54g/W6+tccseDYpbtomrQG/UaUCa98cuP4PdjhNQHnA6Homlz"
        "cow4elyu1x2R7qX/9IvXwjEb02z3xi2ao+F3VgiGSkaXMGvojN0wCQVhkOr36ZYqd1rMAgI404ov/tU+Lx2sSbNDjQglT4l2ELlQ"
        "j1Sm22ltuvvgRu20AoAAhrKWnEfozXeCBYI1X4VRIrrpP59tghr0D9ab9WHyoH+PE2fyQ1TcJW9hdqxppQvFUi43k1uEf82A/S57"
        "/ea1cnWsu8y/sx8soV+JdO+4y4gVbwzbZrOMnuuMO+5IXTEQZk8ct2yMS63tdYMWou4Uy51me1wq0A9whzFCLTG/6SLj9TsUmn7M"
        "jepJ/ufxt3qfRPmksZBMloAB32dVM9NgOwwTeS6R/pAuJUz7bxGKggwjfPyNXtg2JYC4kyMQU34Tov0S8d4L3yast8zYh5b+poo0"
        "7BMYvEOc8YlK3pCUJe+JhRzvGmyNmoGcI+LcKccNYckdb0570tEDyeqFc/iIElC4NEPJV5Mkk+XHSyei4I+OyKyduRX+vnv07tEH"
        "oU7b47xOXNuXXr5wUVYXUHFLQbqpJiBrXW73xO/M6ZKXWGWtsG69pKngpaQ1511E6MEEr/uJlUNAMK24sE/lloW9hR2T/B2qlQNR"
        "CjE2sBpxEq2YxcKMSlBDsQMm4Zmf/6FX7g/q/4AQMe3mfUAxyKl/+t7gRPp7tev5TGErTJ8tLZeyK/gMT+FZ+LY88/WNn0EHKxPK"
        "PXsqW9+oV9M6DwdnxrHCgLejCdPE6KGRB2IF/tdAPU8B04Itt5fzqHpahicMXIQ/i/Rill+sUFD919bblXrf9NHIB88FhVks0Sjo"
        "n218O3eafhboZ9JIMNcMNnICc5GehIph8I0gP4uh4Cr0qaA/FdQnO359mQx6KigRgIYxQQqGJVpxksz8mo4kBQPFQPpwTx4c3cyo"
        "8Am3JH2vgmZHH4cSrCGgq/4OXSZGW3SVfxCkzQYnZQDp8PZT3P4f2FnvfqBXgmzx7MD9fth+FpvVMKTUue56f5AO1VrQuwvNzjqm"
        "8XHi+f8AbfO/BX/yK2Qh+9wZfvXNb8KDvC9Z73GH5P2kdEeGE/K5F5Jf/thKhczo0+LnSTCgeKJI+g4kvXxU/dV+lpMknCJBT0Kc"
        "DJWjJUbNDjUk85hG5KHndeDY/C+h+98pCmSgMp0x2yd0n1YkqzVQxgUk8TiQdGcf6JD5sCQ3BDFLWx8SI8UOvCRFCdIAYL//yvmX"
        "X33pMjHIKkX25xrsSNpGzjeN4wY0H10Hb2IGfOF4LG147DoztqBULDdMvq9swHnIOLcar4Tl4BNL2XtJSoRAw+RPnF0ig9fPTTXV"
        "61nJNmKyaEwIO/Ho6Tx0hlwr4QaMbskZ2/manX/MSsxmAKBJ6IAkX+jkB8E5kO23ZAJBuwAVDybRwYvzg5CjXaMrmUFI8qlyhFh5"
        "VEznTJ2O795kF3qEcYjwNnYoU3WqUxlN33lMkpToWHhL9WisbA94uS6/8fLrRLvksrNzGQ4vhnhOffv+Bfyaz+eWWIOzIzQ1S+ts"
        "grqkeMeP+Xbd0vSeKrJrd/wP33n5Oy9D07Pc1yvPX34Dnoq5HPYU+Q+7dqWLKs/YPgFa0hUtBYbAI6J5hu/yF1DhEx22R7GgDJWY"
        "xQOWittjNMj0ThHufKgB/m/d3nfIsnlfJ077MQOJWIOWbGBJR2QQjsiLMW7InCUHJ6IkUAQ9lIRVYByLcixBryThQvbjHjVIpSTh"
        "0wymqpwsZvb4ct14P4tSH0fcvORkGaP0csoSty82zwL74LnZplzgwsZLiKc4UYMebj9L8pRSjHxHkm3dUvD/i4SknxnrGJh0nrtR"
        "IypNubpCH2LpH3IFdRGpPWb+twFL/OkXrxFeMKm+7tnohScTWCSTKz8VNMH6B72Rd2lU1KO1HCQUIz24iJ9K9riMIItTId8iVPaQ"
        "z4ca0m1ZvzTrV7WARq3KblxdZ5dp59Q1Yg43zKpZivRMCWqdlZxwJTP+EDFNKuWU2VOrYp0X+3Im3Ve8a54AiBK14qX5hERwRjx1"
        "9I61znJUSVTFcqMk8csSlCZxjirmi244qw97LSS2Il1jllM7nhhdYAqdRueNbD73SvqWeynkMslXV+4gZkSiGb+DxM3PcH2DODEc"
        "kpM2e9sqDwZKg2Pokf56ddjtp9FwbNhoDrLV9b7KrMwv6CggOlkhCzGqCKTFMato/QNysB+LxHYyGOsE6esRDJuxECAqamK1UX0t"
        "mXA4oSwLayS13W06nLecq4x7xAsXBOTU1qFAGchFnSFGBTXa5JBRJ0doSRXn5Fzjk+flRNSOJAqoKr0mMUnUGrAs6bQc3DP66MLb"
        "Z+AVEYZp/IVvHHbL4r7lIIf4X5TtCniDhs3qVeK3luxRs1uLtM+jIEMKJQ+mPLM8bWC7v7eOzpr4hIY5JhNqJqjReRBEwzYV6EiB"
        "zbMFVN7td1AmqlTwBE1XOllW5yuDOdvM2VqR3MKSONSkwMV0q+KnbS0udmDp7i9W3qpXh1m4Ds21Dn1Ep8OORKgt0XiyHEL2JNqf"
        "wsDlJU4B2f7ukGZpqeDpcw0HCv+Etv+hGgCN7/9t7lt4JKmuNP9KUONZZdDRST4q65FF02qgDZ7BBjXMtKxSbZNVld2VdHVlKTO7"
        "HttbKwNmsNcWLLMjYVnrYWyvxitZK5WbbijoBxL+A/AX5pfs+b5z7o17IyLrAXhnRh66Mh437uPcc849j++48aTannxigDACENe5"
        "xLWR1/TR5QPFOhd4RGWT/i1W11Liyny/lDb9eGQI443h7hbj5/jJrq+j56jP7WOQmJdQFwIZRdq08fvHMSGgM2ME1/CZGrqlx56l"
        "aASu8/hg5SfSmHvkPwr5Tnv8rGmvn8CgasZJL94+tsq1BVt0IVCb+lgoOh+6aCObX822Ql5n2JWt9R9srff3XG+e0O4I1Z1vBlM6"
        "SJ4GFHbwJpkJJke6zizv4B4Kya71awOm0+gzeVPBcz6x3evbecX7N4pzVt3RpYrvhqEZb6RRGY0iDRo/16Xec8dbWROSmNLykvyM"
        "SXuPdB2Kiz37wrU+IHYZt2xfKo02AB6wdjP/vSCsxJ05Mv0aI0mwLPZOLIr+yfTuN/VQUziIsHppIDlEkMg41FwBTca8AhBboijA"
        "r3dEzadCwa3SC1UXMMurs6jfE8l9z7QmFrP+6nexHqWabW6CFV7u2LjjbbsbAzk91vw0IwxK5v8ZIwzOtWdBJTR6uZtUPimrrGCX"
        "IeVsDK5PgujuoiYQJYnL22nIIrYItiffSGO+FpLAmjHCcNX+4KxpWgL8blinsCjpu8kdx9ItvaBGHfVtasIFpTY15ql886Y86g++"
        "/ngs32jU603kCfavT/JH2HVYrE7jMgIUq7miuHcOqtZ1Z9DfVcE+KigWe24RihKcXHyvbHKetrYAs5jY9jzvdhNiavrbFMVww7mN"
        "p+iGE9lQgQkBO8tbG+LMUm8bEYmTG8T26lCk6nZBGYcXUXv1YKG6ZR5gQpgcTFcJP7hajtBuBv1ZDhmaZx4YXFbqtGLSruiqdqOS"
        "PlHEGmbwvLK7pyIESL1hUyjS0PfILXSXww4W3dWwDSnbO3CK5aAfKrfQbB/wEfV2CUUaSRlTqTmjTESywpR+BtOp8wupf/MoC4vL"
        "h9qvMH56FcxvxDg6PZs/io4ZsZ6M/fwdE2yJOO0uYjZZDzmkZV2YpVC/IAEL/5uIHA4tX0+qBbpMAdqqX37UAg7fAxxd8tfRDkij"
        "D7oVrmqIKrC1wBDjQmnlEqAoazfcckeEkFB+ndfydovxSX5CvCv/fODdDt6Ar2CdepgNM8UiX2DFavO8xmO9W+nB+mb/0iQSOpbX"
        "I2OOFWs4dvS4idOSaCm3R90kFE13vFKPCwdZwh0f7X4WtVb1pcbH90S1DtRrFsMypSMSgdtKcKKdJooXQ0rZpjiL537ipvggjyk1"
        "Z0E3jF08k30wcSGlLoh+J46h7yY73GI6P3UwfCAaudLysYPpsUyfyjy574+rPgDM3nlEA6QXjOaY+qzIO47qeXQCXUExgLtFjTJy"
        "AN5fttF17py3zWL5KV387/Kb77swg58pZ6IsVl/Lfa0bf+WFZztzHdjW/uaVyy/kof8PaFv5JWvMJ/bFd8BU1hD3GcWOqikt8tYk"
        "pr/9MjAAsve1eMQaj5g7vaLEBJaeL6gTgcFJ7aE7quCzP2H0lIJzWLzp17+o52b47eH2JYZbw5/rll6pmI3xSFG39wO0I189ebyp"
        "GGN4eZ0vBhHztabwkp36TfhG1+0cJAO4x1n/2JuJcilwv8tqdU0fDZA7gu+7SIQ/f9hG4L5l37RoCzUHWuzXJGtxtqXc8TXc/mF/"
        "0qvtRL6usRqBnO9mp+4KszTlAKwHotf//OH37tiNg9fT4FnNQXKP+bQgveEetU0cAEyM628Mhe3OYDQz0FI0E2HHEhHkX1/Z7sAc"
        "Ab8mt/zyj/Qw3qULQSj0ywfd5LiSAxW+WQuZrihBsBRY9fPiA9OqDujkOsSr4cvXiVOvBHQsXH0BBTb0zrzCgBYfDzU8No2cVsVS"
        "bOFkMrylcUauqIPFiQ237bIHmosi/vgelZ6nULHn1nYvMJDe50Y7UsQPPS2Z1b9QogJs4qsHMJg+4O783EIYp5SuEAqu2StFSDyz"
        "UasJ+ZeJ54bgpQ9J6+9aPPJ7SyYK2ZBZFZwDPirokYZzfenvL7126Uow3T1C8J4S5row74O14ZbF7OWgfpVluLkYg63BZNDbHPOV"
        "aF4QfIQntoYaLmbgKyuaCaaLZR/TRerCsDOCSHbXaUmUn2wiOdA1DcLFlLVqbQuXPqFxY3nwwPTIr5qdivmoPGNhcsG7U0IG4miB"
        "MxUYObasiIUiVO7oDMzhuc3e7fW+56sMGz100WHv6oKmIehidsx+L8ahWZiEhqEJG9BgsnD0T0UDt82ocagzIdTkMXFqU/HTXdBg"
        "QC1ePwyD2Jbdpqdh//1Mxewn+mslXHcDkLKTCGL/N0Xf3WxFMSHTlmlLdDp3loSE/sgFqwVOP6pFRjOqPfhvH1pgjBeToV/FatRk"
        "EVSmc0veq4z8gM9IlQZSzcMweq42JeaEynkedSKtpVMlQKKhKyfFDRR8PKE4fgmZwPA76CRHcnmnB9Nc7aZKlJt5MAfFCkQINQZc"
        "Bd3xKuDIL16slD8zlLP2AulPb8NodDFKXNPgFk00hO6uoWtWZw8Hhlf7k9qydK+2CUML/2ilK84A/OxwiKgWOa7nEX+rsB0icK63"
        "xNA6aV0Yk4YXcO4PIzpwwaGmppocC1tbZVWXvJYLr/fSvK+rHKgDnF42sEN7BbFm7tLqSqijhGF6+R5/7uWXXg4lxXcBQrcUyaLn"
        "nrv8o9dCWfQdgavESHU+r3hpSkoSs758mk6Qjj2ejAbbQUJ2HohdRsYxRSbLU1gG/6V/bArLL7BLMUmZnL0LeTHMYQFYAZNYECxD"
        "IdhuKQylkGQuzJ02Y5LPG3n8GmbBbK8UUqh3jsugvktGISv5Hmw1R+YjfZu6J3v79ftLlh5NpdGyHyyE/LEeTguHvIjKP9FAi9A4"
        "eT8yTeZQetPTmTeqCiT09mrtOa2LsM0aniKRmg3iPWji7nZdFE0H08pFlos7sARiq/pjUn5GKoFNb/ULKLchNITPhi7nW+cllsNq"
        "RlZIEp1z6MHnkwiyQ0hovIlwVMOauJic52EMXdwAmwt+HY+GEt8jnEqDWCpX8e6UV3tTXtOuOLQDTksXbe14u1OMmoH05Z06TJro"
        "MzDc5JU0yoYmyk1kp5dzKPVUdfuS0tNy1YpCqQxdhNZ8qboNIO4rKlPV8slnn3DJjSnVfGG42zM9+NCh3COqH7sWfqVYmOLWNKy/"
        "SaFehUVIuthIJtlbrcp5q2aBn66Cuoyuo+jVxDIOnl6M08t9VfbyEA2rl9W7S6n7ve2pQDS35FCtO8WO1xkvleur42oZgaYKauYE"
        "NI4g9x9tVlWuWA2h14uDmJ+OP9BbqsakORX2TAFfZoLDvE6F/FsuQhH1cZXlxXuKXdLusHJDaQCTkwdwDFpPdVX0ye7xHasscK69"
        "nVhvWWO8opDG6nGFNMpdspCZE/pzAnLKZKg1HZyo/p2Klan1ydeGo63j8z9/r4e0YpmKkT+THFosXn7KIKAYjyarFY/Z4SN/aKLZ"
        "OwThn95S6aGonbzYxagKq4W77hgt5P84qT5dC+k4LaTZcLm081UgfN8JAGADYy2bozgVZwQHDBWkb68KVYEJA+TgASoXeIOmS/4T"
        "RQgOjM+/fntJwx1N0/NRwcHoijgyp0dsaXeOK5/ZOQalpdlJz6zw7Eb9ykFiCqJ9Wzl9rm6NFN6lKL5jpcBjYBJLqwqmXjG1aiMG"
        "aqlUxSV5OjWw+l1FqD9/PCIbFMZ+cc4MwWW2BIS72htxloqqDPXLrGpmNbKjcWqQ9xCWr+UrFbKL54UD9zBg/PccF1OHu1wG6aqE"
        "pG+dBv+rVQn65fC6puN+dRbOWpDQ2kzLIGAW5TdFT3bTck6n5VwRmgV0UT1R+ZukmVLNBioYJj0hD5CQpYFfM4q1qA/kFRB2tTjC"
        "fvhOw96hbeGWae63pmrvrkmvrSMK6RajtAqXojKLU5EPT8JbLgIgToN47J2u7ildymlZj97zuHejEE5vdEqduYgV9R9T4cQgfZXT"
        "b4R7+P9F6TQwZfR2MhXcsBoXqeKdPgZbwuGTrVYuHNNbioC2HV5miF94Ltzi2KmsNnEeWzfip7UAXzPNj4yo2DLKYwCPgTTeDJH0"
        "iLoAJ/WDCtONt6fQfuNqh7Hq5ndozWm2HMOdtY805/GFQE8pqVTN47E2AuN2bEmsMQLnAazxMa5GGqpbuW3bjZom1QrVrnVcP36T"
        "G9WLvcjR9R6f8GW1zZY/DZI+DnTBp7wcJX/+8EcMn8uV6ADEh96daYU3vgv1EMbvLwxAwYIPPg+pztQ+hVmiEyk0ozGf7a7BIRec"
        "EkxgNWpygAPeT1Fz9nTZE7mN7i+iaW6Ub0WmtTNrlKfSDNWe0Z4zkNXAIoJ9NMl/tltZlYhY3hgIwQxX9LJ3PYguohpJq9QrTZ7Y"
        "rrOxi8nrihqIXyzXODNzyvO56q5l8bRZwuM9hbUFvSo3hasnNVbRqQqZuTGwdiCz8a2iuVN1ZihZG6x3do4quFmbFmRe9E+Yqic9"
        "xle7C2c5R0CcFQ4UaCLGZdzs53IEL0yEdntXoQbiy+U6bnsx4fKjuw7Pb4o1OLfFRhpdcNTYVBUdnzy1ldZpeoUrp9DyOOn/AVS8"
        "DbWD7ud/nkq9M7rbj1di31PQbCs9CwHbCS7SirDPyyoRaTm1Q18F2cvVE9CxK8Gpe1VKmmpKwfgwYSATzMp+esrtfqxZj0tj+Vg6"
        "ItuuAMGc7KZhd0aMGK/ojil1V61bKsE8uA/sGIV4kjAHNYoZP4OhsqzGbg7N6lc9Y5V0slCwUO4Ewa0ld8DqxokOmk46HSS6V7rD"
        "jVno7YbxEafjtqDLWnmAojq7ESuyG6e2bq5t9ELj5m9F/Dv8RkvSP8kb+e9ZnuNbhRgdEzNUHf7igo1OH5vkbaj+Y9NqjBwD0vUv"
        "jLEBuJFTtzUpOIzFYrmoEJcr1Dxzry7Vzyqv95HbdwVfdw6ZfVpbJmuYVQcX3S8Gt1VOcqKhTW8jrZehahrrpv1j1MlRKX73W+ie"
        "N6ZVUDjGAJorpKVKnSihkEusiaYQmaGLsYpmTJNFZwtVgbFKEHI5rFEfhMxWKLvlTs6DD1SUsV8N/YKrSGY7izlzy8yZf1FrZhlg"
        "ejUqiWFY03GtgLmz1Qo4i4VwFJr7yobCRtlMSCNhWo3rfVqF8LtT/aZ5pnP/OujOiZnQrsZprNK6Im1yVdXJ1dhq2Pm2OqV8+nRa"
        "pdMRtv5iFr5vV9RELXyrkOmrFTa+re3pQzlzbRNM2knqERc2UmjZrbb3EXBq0tT6fEx3qy19VW+pBts4haXPlt1rRaunMPZNNfWt"
        "fitb33XRecL6Zf9icvFwqvN3sjFYu3mMNe93jLT+uVlSckELXubMebMla14jis2i9hUD82p10q9/OVMwMpbKyooYmq5o/O6k4NmC"
        "kSvvkikaFdF0ee+iyLnVQv2PkxSUb6WSlPJimM9xFJTcjJJsurldU81t/uNmajPT2nslrPIoKQhqyxfh4hgeqvl2T1Zappi6AmNY"
        "XruzfAzZrpMWSfM305NDr8q1MsHO/7KVMnfjoDAVxNMrg6xO11SmqWrU4yrlblHxqC6lkX1zzYa7+GpQ9mRzt9rW4AqMHLhSl1QR"
        "UTWkJLXO6tQ6nXw71rGEIK+tfn/9OAMH9A1+7ZwTIlXBPtVRPK5xP6n4nRW+xRb8txw/XyrGvK3uVmlxyEeVlcj4JUq1grIXFdVq"
        "dajNaRTcql5rU58zWeZi2lbLViio25u7oUa3uWsq3eYuT+9niYDMtarVjdNacY6ni7O7JFe/nU/yG7ggA1PXSdpJlZqxnZ6B9I6P"
        "G4t0h+BrBfNRmXpWt9OQNr2mM82BueqUGiWt83aKaJ5FlTlBkbkdOS1/o3kAxUxS5kDt9EdqRJim4mwOhzePdx4efXWvYGtZ643W"
        "Hbh+GOxkgWisTTYT+vQMlH+w6TC+88KxuVGFrZ5Zy/moGrzfgcAXzCgnqzjlMmfe9/ptg8Eea1Be5WJFqcLMCixVxAHEXxWmKssA"
        "abuuiMPD6lybo7PHejeqq4WNbw7ABH708ms/+P6PrRqO4llpQs7N+mCdwlmO6EJg6Wk9fYosGyTZwq+GhFkTqVGmrfBiu6FKFBdX"
        "3Yq4hMpofMKjVeTfYaF3eeXSaNTbr18fDW/V7iSafxvgZywuIjpdk3iFCGouiV+ad2iqihAbAa8iNde+6zrRQMp/eDLu7YQnXsxm"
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


# ---------- события: коллекторы данных ПК и шина для SSE ----------
# Страница открывает /api/events (Server-Sent Events). События: status (доступность источника), media («Сейчас играет»),
# notify (одно уведомление), notify-snapshot (последние при подключении, все с initial: true — старые, не новые).
# Коллекторы — потоки-демоны, стартуют при первом запросе и работают дальше. Текст уведомлений и треков в консоль не пишем.

SOURCES = ("media", "notify")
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
        self.clients = set()
        # starting: коллектор ещё не ответил — страница ждёт, а не пугает «недоступно»
        self.status = {s: {"source": s, "available": False, "reason": "запуск…", "hint": "", "starting": True} for s in SOURCES}
        self.media = blank_media(False)
        self.notes = collections.deque(maxlen=NOTES_KEEP)
        self.cover_id, self.cover = None, b""
        self.icons = {}  # appId -> PNG значка приложения (b"" — значка нет); Windows кладёт сам коллектор, macOS — по запросу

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

    def set_status(self, source, available, reason="", hint="", fix=""):
        st = {"source": source, "available": available, "reason": reason, "hint": hint}
        if fix:
            st["fix"] = fix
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
        if url.path in ("/api/events", "/api/cover", "/api/icon"):
            if not self._local_only():
                return self.send_error(403, "Forbidden", "только для страницы espdisp")
            if url.path == "/api/events":
                return self._events()
            q = urllib.parse.parse_qs(url.query)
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

    def do_POST(self):
        url = urllib.parse.urlsplit(self.path)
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
