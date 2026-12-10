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
        "eNq8vWl3G+eZIPpdv6IMOzkFGywCJEXboJaRZdmSN6lFp9V91RqrCBQJmCAKqgJFMgz6SFZ7ydjXGmf6jvvkdtpJem7mQ06fQ8ui"
        "RYsSfY78B8i/4F9yn+3dagGpOD3ptggU3nrX53325cQz7bg13BhEXme40jt17AT+8Xphf+lkJVmt4IMobMOflWgYeq1OmKTR8GRl"
        "dbg48VJFPe6HK9HJys1utDaIk2HFa8X9YdSHZmvd9rBzsh3d7LaiCfpS87r97rAb9ibSVtiLTjawk2F32ItORemg3U0H3o+3/tk7"
        "+ODg1v7W/uOD2/u7B3cPPtrfObjr7T/e3/L278Pn2/vf7+/ub+9/d2KS3z12Ih1u4F/PayZxPPQ24ZPnTUwsLDW9ZxdnF19cfHkO"
        "vg7CftTDJ/Q/fDKM1ofwoNFqLE7N4IOV1WHUhiezM7MLLx7HJ71uP4IH7Zfb7Wh6TjoOWy1YIr4JvUcL2C5exq/hi4vTL+LXtTDp"
        "w4OF6eMv1+v4IEoS+N5anJqairCbEfz3X1aidjf0/EESLUZJOtGKe3ECe9OJVmDMdpgsV2Utsi61pkajMd140V5TI2y0p6atNUWz"
        "0Us8M7Wml8OwES5Ya5pqTTemQ16T+p+1tpnWS23eJlrb9OLCy8fr1tqi6XB6pmHWtvjS8cYMbPRIVvc8zHchXp9Iu7/s9mHWC3HS"
        "jpIJeMRtFuL2BjRZCZOlLvQHXS+EreWlJF7tw3RvhomPq63OebQt6gkur2rNeTHGyTZmBuuTjWDmuJdupMNoZWK1W/Mq89FSHHm/"
        "uFCpeWnYTyfSKOku8uBXO1040P41mADCXS/caHr9uB95z3RXEI7D/lBmuTocxn1oxgN1+x3oBH4bhO02LevFwToNP6cWmITt7mra"
        "9GbNM5ggtErjXrcty8AjqDpbn188nW3x+r3WapLiw0HcheuW2HMNBkkXNhX3Nt8nn25VT9bpW/8oT5+la2J6bsJWhQu9qA1dx4Ow"
        "1R3CrgXHzWza0WK42nN2LoCVLhMk8EZkjhn33NrMema1eka47Il21IqTcNiFmXjwdpTgLs7RySCURdbx4ASai3FrNZ242U27MGmc"
        "8+qQQX8qcxp6GGkxES8uAqqjhtxXABNeQyjoRetwmvKQn2kAwh/n6N+JtSQcND38d85bwo8vYU9hr7vUn+gCgAJ84JB4cuoCALzg"
        "+kfHoOfJ572DTwAHfr//cH+r6RE+fADYbxsw4qfe/g7gyP29mnfwMf4F3HhwZ/9bwJDw8R7gx+39b6DtVo2x6e39vYPb2O7gLjTZ"
        "2d/G95/8ef8P8Gzr4NbBB092vecncTnDeADLGcRpl/c4HXZbyxuw+fGAjuaXE13YdVj/8dK7qi85nP1KGdjz5uFoQbdPKGCdCQS8"
        "MDVTx53SWMELV4exBSEv4XWjq3XYthdutjoL6YMmspCE/bbccIGjxov4Kz1Yi7pLHQCFF+t1NfFwIc0fO/VM8KLnOn04BsgiDQKT"
        "UlRg4Yv4ZpQs9uK1CTgO3iJ7F+v1n9mTvZrEQG7h47Uj38TZsWjN2ZnZevbaEslx0Zv5X2bfyo+JzmCtAz9NpIBtIpwjH23Ryq6G"
        "STcEFN+LWjD4yWGyGl0bjwJzWC5oE5GVTaSj6MgaXyrYieO4yfn+5WD1Mrt9QikLvbi1PCcIhDdbjRnEy4UzjZfxrnATJLqFjfAH"
        "0wxIcWEreF519q1ot2T9RLQ7YTtew/uH/9cIjgM4WBtFdzdZ7eevQflxNqyLPdGLFocKcKnHdBgOV1N1Cx3Qsn7nnXJgTW2SNJB9"
        "cpqYLZJGvEtOG7VBgnxvE4t5D3hOwqEW/q3hj9/TE/Xz/qP9PUSthGRvNTVavnfw6f7XzMvi1x2Dr5GXRS52C75vez5i+f2H3qUk"
        "Qj568lISLyXhCnQA/w8YG8fdg0F29h8CVdjGHg8+rDLSXgmfGoU2pgT/eVMzGgnCEQLxs89zKem25+hfYDpW4BncQ9iy1ZU+nOxK"
        "tw9D+vWa11hMqurrdB1GrnkzOIGqOvapHOWDU0iG5lxbyyVEtN1NADyJFPHATpcwplqyApKVGOSLOCknYrN6wYr3tjbuZZw9cNzW"
        "ZpSsHtZM4FQ8HnAoLWAlGMtONKhlnrRyq9Ehk0HK5FsrPT7LcyTUao3/U05NvjqbO3IHCIgAeS+oD4ptn1CsAa9D/1rOzP4F5NAB"
        "3MJz52E7UxkiTvSXOMchkPh0MU6AJVkdDKKkFaaAf3vRENATERfqP6jPRCtHImXmbtV5jiVYS08sYHjKTobpQHYe9Ux/MzkCK1KA"
        "PcZ0ZvFTf73F6+UiQwArnjl8xdPNxW6SDidanW6vXQAu2BSGSv+qoDvjoLSCS9Vo6Csug4+/4DRN3DkXw84wgqVfOyB/ZWmJ2rbc"
        "cdi7oPnPXrhAdyaDAd9fBcy1uDEh+hRAGcgDTSxEw7Uo6h/C3hZIFZ7H1B6VMIPV4VXU+5zsr64sRMk15xnCjPtkEKbpGlxM9bTZ"
        "j4c+/XRNoaIy6RiPZLaIdzoKa3xkdcAhyzM83dS0kEZ9lrP1m2v8vvUeXJilyHqtMa0P3GpFE7FazczYHOPUrIO76iwbPB36O14s"
        "DdA2KFbFZT5EkkuTlkNukgjgu3szcnt7to7XNjPmjMKxaiENJDkWAjwKw5cDXvXDSM3uZrcdxRnGhaQWfKCGnpm62bE4aWGh3T4C"
        "kNWdtQJ7C9d4CGtVh+4cC37RygtYvmhQJqKbMMVUs+a8tw+Q00I+7+ADDxmxgy8OPqh5zM4hDwgs4sFnB5978MstkMG/gaPYto7g"
        "2ZRudtHclMqklcQpMNtde2+CATCCR9sb9Y1ZvNKdCn4ZxyslMzHYKBFkjp+1rD9lATEyjobcCWaj5iTiaIgJpuyxAbsONwyOfPal"
        "hZenXm7ZcjIxpIZgEUgVwIz0pFVyNjpt6Bv6LJPa7kq4FE0kEeqJaJRBdx1vQdTWgDE9lcUGvM25O2KAv+iyZHc9y3g7rOl4Tsow"
        "XySqpFrviD9MNoJZb7U7AV3FRAxq3tm4D8cYpjVPP8yIzABKEyw02+PQIWoVAmtNwv7GGqDvyEItO6I4+pgURw/3d0C2+b9BCCGR"
        "hgSa2wcfwSV4fPApC0J7qKGHn0hJj6r6PRBr9H04OrVPokEUDn3cv4nFbq9XUwS/MUMSBhL9ap7cGb2TIdA0rgYZG75QBs1qlupl"
        "mqUyWWSqAPqnS7kjazIsgbc6UWvZVleMU8sWCOYw50wjM066EvZ6R+ZN8hxnpqcg7hfK3gVLdV4bhKtpVCaSEwsVhW2z9ENUh3Jc"
        "mZMuPf5nYSLzcJOiAA7QxkLONMpOa7nbt2DH1o0dGUjK2bSZLCK17r41MG/7XwsuqONW2L8ZpjZ7M1XAok0X4bY8+8D9wiBRjom0"
        "+K7ZYkxrvRzQ2kr0qrOl2vN8D/nzKiRbstuk+wDOyLZE4QbWC+71caUrwfZjVFH8+3hNFLcZo4hS47TidmTviqtOLGAReBHCeONi"
        "MgS8iB2fcTi8MoOUpeEvvZ8OuTp+BHKVHRaQRSKKSaBJvd5YOqU26enOHNACvnVmMHirmw6F0dLH/HLdJo5GSSk08Xsicg/3dw8+"
        "B7q4LSYVpnHt6Gb6VAYhdVovGSmNOxlDsPLExrw2FuXTwvvR8HycDnMikaP4f0nvEzDw/Qv9xdhbAHivec+udRe7jE/LwD/zFkK8"
        "8964a5F5F66C8+rY22LalSuRsUmBqJt7bgm8/BvDo4UxNTvuIjjBJ/ESoORy1m6IhubMr7aphZ8U3C/YjXa7bVHBDOvLPaerK2L/"
        "zVmJ8/vyn6QvK5jOs/jtnXAl+ml6sJKO51dXflq/jmGCLkApw4LjXY0H6D5QMAfHn8CeLyt6FsYgc6PZnA5oa0cWOI051kM5vOli"
        "jV2Rca3QaGewIftNCJiYx1Gv1x2k3bR4yjBCP3srSzbdej2zxdJJwfY+C+2zktJRSI+D96emivC+2Y3CPR4ragla10b9YNAFXt+1"
        "FiyCUApiEHBl6G5g29gb9SJu64hcJ6tiF8Lkp7snuPLRVFYj9WzjeOOlRttYU5XjkZnCgjr6myjywN/+6grI5K2mNwwXVnthgg9S"
        "5w1F/ZyRpqanXpyK8iO5vPGz0+FMfSbMd/ef4Rfz7KB10/YKsfVm9TmXWhRofIbxaqsD3fPhMUBrJxULfQxcLbN25crxNq75fkpL"
        "tIUnNjp2YlI8505MiqcfOmWJ3x9AagsuTHqyAlSmgt51J9rdm+pZt0+P4CHdS3lKrhQV5c0H3cNv0qwf6nfRAl3xyHKPn3vAhFU8"
        "EocJRZ6s7P/e9neRgaAPgQv9ZsXrtukD3O5+xWuHw3ACvp2stOg7S9iwR/ACDDugVqf2vyrk4E501fTa8ZA7xl5ehS+nTkx24T8e"
        "/fDJzCctey4pfs1OBduc2v8XV7/yFENEQ2eIaFgwBDw8tf+7/S0c5OAWLPo7VOG4g5yYhHORj9bpJqt9s+t0wDgwW88rqpF8PQWT"
        "3y7ii/fs8zerwZ4Whv3Lq3hi4lB2yngjZecHsyLY4w8MqFFy6tixE2j6hifWtNlum4NVsjFXrFXqDSUdHO8qQ4cFhjCthQ0Lugo6"
        "w81h1Kt+5Q5PabJxojOFAMeW/i2Y/ZT1mz1zkEcM0CH/C1C3ULq10NPCKVa5kZMBOQXskDMBtsZ99H4x/wrqrHf3d7SvwcEd9ClA"
        "DzFouqP3Nj8dtI5Zq+AfTzmswYnONF0lHAfWNZ351T3sS+waLHvEeBgA5zfKQQKm9pkz8x9v/Sl7G/KzRKxYOXW2k8TAVMpSz7WX"
        "Is+/Ei1480Bjwl418PZ/C9jka8Iln/F+ob8c7csOOczh0ZCjBT5jnznlgwyb+hE7a2yTut89CthxaHoXd3Rr/9H+VpBhns5efHtC"
        "r0ofwqdkV6ArD+/gWbDilL1C6KZ+Q6M/wt9R5YoTLJgUT7gD4twEvYff9/a/1ShN0HCQOWjrVh3heK90J17rFhwwngOeLgiUBK7O"
        "oXhEV05WLBGnLpgXtcIP9WbY8Ehnnp+IdeAo41bUqCi7I2oe+0YSr1VOZU7lBEl6qhuUhisecEitqBP3ALWcrKh9A6487Kltbrw8"
        "FTRmXwoawUszsL4BIAhS3p6sLIa9FC4v8outeGUA0gasPF5czNC0/45GIljpbQsS8nOz7g1M7vW44NZ8lYPBz4rvSq6717pInZHs"
        "oMcRXTr4CJgaTVwl9238/vIVNBgOXfT34Mu3DM1fH3zKV/seeazuf+cheOoTNx6scBEfko/T92hPQ0R2cGtO2jFqcO7OffjyhVw+"
        "vGCE7ODmlixfI9n+spDNpXgYM90sIJHejx/9huHeGlhvDyCUr9Bdi6b2KZsF7wAkI2omHPHAo3uIPl2AcdA4AuumpdyCfYZ/M7Mk"
        "d6j31qKFYABcOnnv7nnUwWN2FtvmRT8ENPIpntT+d7hBh17r7Fe80V8SWoE5eDS/xzhHokvTxYQge3+yeD2JFyJDxj0KyABYhw2C"
        "7XiIIIDD3Ke9veddPnPl+OxxPO03Lp17HbfuAe0IYmCEQly4+No9Yj83Pl1cLiz/zsGvMe4D9/LewV1otNNE5P7FJN+pPe/M2Tdr"
        "HrGNCEz3s452Ne/ShXder+ET2IWDuxnQqpRvT/5mGK5ogHtwcXU4DgMi9iPYMCCxrabuzFj2RXaKJ+wxBS+aMlGrfzwOOzJnaNR9"
        "2vwtXj0RD/JFxJ8e4X0RiocXyOXQMiADPzJz47Bih3BR85rbzTBR9ANrD56KecrwyAw0e+JXKbTu4G45Z4WWKJ4bfCKaIRNH3XeM"
        "QtEgg6iPNmKO9GSujYeMaqUYZJRR6jCQyR5PRtpaottZ0Mi6pDDU2bDfwvNRl/M3BCePEWkhMD3Oor8a4WL2JyFApZCC7xCm8KK5"
        "dwouzb/B30eyLSW0KDOjM4NBb6OIshETM7YvGwodPqQVDl6J13NMq43IirkScyzQhXDeuS3NYT4CZ72jLh8rziCwwZ+jA+9D3Cuk"
        "2Ad3ahZeZ7bC2NNh/X+w126zwHlUj8j834Cr3ZXT+yzLouWwuFlnEi3BreOlCv79TCPqwrUfBepyW3QmicLSPdqz5y5ApaZi+xjk"
        "uALlkq1u6DbidRKLHpHDtOWWk5cw3FF//F9/LGF63IW8ttqzrs8fTXQiHNQtZp64e9lCj5widsllAmaP08ht8tiD/a30A0CzyxyO"
        "ZkLKDxk13hl+8gSrnA1Vxrnu4ZyRX9G7bF3og0/neGs/0JyaceRgeRNjh4pZpv1/tsMzhWw5NOnJLuELvOXoNYJUiMI7s3yb2FsI"
        "WOPh2XCQY5ShUTwg4nEz7K3C6hrQ8y6t5j6GTh38E1I3bnLou9P5d73GS/UnW0fuAaUbEfSIyT/62FPZN8ePjEQZ9wYghw636MBP"
        "7f8etvdbRKVjNnYlbkeHb+tiF1hk+EcOX6BByQ6smwAYxeiEIy8ZPXqw016Pe31AkW4oNgjqIzT5NTPTPNaR+06HSTRsdSqn5IOO"
        "3yB4vavI3k/b3t8anhZ5T0ugXBwAs0E2xAo7n1ZQJ4zQicaGk5XZekUDHRH43CiFsnlG3Po3F3k+Iqn/sQo5uc/IR1hFACw8nb0s"
        "csRrnOF0nuw2Pd4kpUt6BPLbJ9TaCoNRDDKjVbzIFi5BFZPGJc7m+T982eDz/p4iWW5rjUzmSc374cspaPmnas2b73QXhyqO8R7h"
        "b1GVoNqFlSSAU+cQNPlobyFRVT/sqAEZCz0SWUMB2QNkkNltc5db7vD6FCA6S645yyHcvosdwt5KFBCeyCekTfqauPp7hB4fk+BL"
        "sssubLXBpBmiEGQQaE1GJ7TwidbqaIlqS8TmLZI8cV0wHksQ3P+xv5YsfDhiN9JxsRCa59fIZwc5Ns2o44OsiKBJ4h9wMvuPD+Fy"
        "PHJwqpgB5un7qbGXKqfsLNKHyTR+g+J+Xht2KCW2sccfCRK3HGRMk30XA/+JtRqDgyy6bl5MLiN7q+g8oAeAth08KWEgKCr44EPt"
        "r9lESGcl4zZ5ND8k6fu+khqt4DS+DoAUtpW+JeMVSgFxdDiap/2AV0iKIQKTgw9ZHn9oe0p/p6ezv11gdc5vT3KkvXEA7FKYhCtp"
        "oZqwULd1uPYwI8zgIJcjMsAcVb4SmZy1HbJ1WtNxh7A54glW9H5OYsHXxLPdHq/sK5jZuXVOyqGm9gfo5UOtRKbplZ5mTc4RMfpO"
        "0TJQqfdPqI3aR67uPwiBCyfzFFO8sOJOEVUw3xCMPFBTLNhB43eMKFvPg2DuX1BgOHQehmbTNF7r9iJFuRfpM1p9B8OTleD9NO7X"
        "QhBZuy1KPjCJD4oQVZm+tFiFWgh4pEOJB5dXe1FaNoQWEvSVZTLAanVWPD5gTWGRYFiCr5yhXyMM9pSXRu/lW2TMGjv5fyYQfCzq"
        "hUIx7/B5G6MZfpoXc2ThBAvYKP3iOzHGqpynZzJp4vAeMrnNWVZE55zdZyGL8pw/kroX8G6xCqlAY/2TKfW/45ikhH9E1Fq0YyXU"
        "+Yh40OwXna+7Vb/DTUJ1EZvrtcJbs4RAXrYkkJn3SIKncVOJ/8rNGHmfjA6KUeRj4reI84KBHjICJdUwym65vSQ0cBf6xzxCn1v2"
        "An0wChHXSmKzVQ4NG90wicvmKHJ0OftbaCWQdRKuvE8qNGLSUC+E8vdtYe/uzLmMuR1fXrgkG/LYfLiDMIb0g4wEpHtqsgz1KSF2"
        "DEsq3GhYIPXyrTRSSxNQvk/Sw32PFQLMee+JfQKWok+SKAVshKxa9tfC36zAfsySSSHcgzjylVqaNggrfSDKG+7BPNkVw+7T3tKi"
        "sf/P37jxl2ueWOFTakNyPJnmm7Zq5joRXbzDnBYaCty3gIobgIOt+39Yf5Vn9+yQN0dFxJKUGSwPmpyrgG7JEWTNWm6COEIRGGRP"
        "3vPdwDzLoGGADRkIulr3XHaMzGvNHN9TBI//oVYPQ+JRH2VuVTIPuoYY3822UxVoNUKU44sEZ/ehWP1oC7XVTxhwGOB3zr7lpu5A"
        "AWE4hS1t+Ra27RO8O4wULc0omdUe0VXly0Un/zVbNr+ni4+T+szz2UpVrSm0871QdHwB5dDgSOzQoRJjNAy7vdR4o/WF6uOnnM5f"
        "3EVP7f+JTv4DlS0JxBOjAVeuyFqP7f40v7pifplUPR47jHvCV187VAuLKmnHeK9IDN8srXm4zTD6IaNdeIkVyY6Hlc3G4ugX+4qH"
        "Jd+EBdycp9UxWcaC8dYpkCZQwYFYJ6NMpkd0T74lxJiRdAw5rRnl3yP+UZFpgPJ/ZcFTPXG1L3mMKLgNutwW3MZyFpFaJaC6r8Eg"
        "/5sRATOiHzHI4JU19l9AZ3VF9qeOH68qyvjfDr5Ak8MOa8J2CBndlYv7yEw9+CsZVPB4zzh2CBzoW2GNsoSJPcNuk1XE7Dx+MbJn"
        "Lrxziwwm+ZcON5Lg5MZLwYijv9BiyraoLn2FVhRv/DWhFxi5OkbuzSMMxhA/zXAdDUsM19Ew4/z3l5ixj6BBK7Ng59RJGYSCguBj"
        "Of5dUkne8pQSNKc8tDJoOpYluAr/nr2ymcaWFrZYH+CqIolt2UEIJZK4xzmVCgOoyIUu491GI20T/7nNRP5Tgo5biBkdJ5E9AmuD"
        "fzKyA/mL7BGE/VpkDo0BEOKdkzlWpoFCh7Dx6iel3jvMvJUxbuVdwP5iu9ZPtWr9pTatn2LROnxHLTgX62qh7HWbDV6GTxJk/9X+"
        "b3PXTbuOMZ7+DC+IA0JzFojY1qNvGM8zRIqjVpnpWmwCZgAAX3Ld8pQ8SC4/BK/30M4CTRYHqUovoTkqtHA7FpL9ncop9pAvtQwc"
        "K1ekhr2ocoSDf0QOZ7dlS0msRwHxKUDvHkbMqpu65WzFEXtpUC9TP6mPKepj5mn6OMol/22R1eUEM4yGJbuhuDFKKCOmwJm62AJf"
        "Pq5tgbOw5UBQ+aWblVOzdXTw1hzoYTfjjwUJk21wbrKbJyJj46lgz7+mZWXL8Y15GSDgiB23Ndz7Ir0QdKIzwTaJe5bXneWsmbVO"
        "cZdMNb6x7ipdFu3szgZN+A1FC1Q0w/cH5MK2BTh8S6x3ls1C8RPCTcJ1hWP/7/gbTPYDurSi38hM6FiJTjhsh4Nhjpf2JF3DEY7k"
        "D7bGSBxEP2AnlW9ZtEPGCDhIrXkqTHudOUVbliOQ81FMuE9iHSlcoN03RBDNIeAeMpdl3C+RxMMWfMoiHhked5kIKyFE61AyRB3Z"
        "MrM0Yed0kkKYT3aK1WPj1O5vDKKlp9jmMS53Ro2CpJpUlKcOa15IrAssXqXCBlwGK/duYWg4KgQKkHWtxHKLh7OVB9xjjuE5c6dK"
        "RCht/RvL1bmq2/09VquVmJS5w0OVn0oqUioBVGjYCoZty/Znx0ywA2BZ/6yfZQXEHrtYNzXNyzF9jE3uEVv3QJHse+iSfufgn5hH"
        "NnjKp8/4uiiv2eH4NmEg1LEofyhLZUO5bmiN2zkBFW+loTM7eB8zp4YXXzTaKujje0K1Dx1Nz1cknrEVDpgDj6mx8jhgQfS2HDAH"
        "ksCrH7Mm7HvBxpYezn/yZ4W2cTN+vPUnUkfZujxRcuUD5EjZWewg/WQ3KPMcHisjcVwCmV9cPQ6JTCWK1TIx6SgxS4cZ6bNInGbw"
        "LXFgxepzpRlnF1jZLa0jL1RKM27dkkCJbxTiyOj0i0wVh986Vnto9UqB8dpoMG3L1RFsVRbmjm8eUc90tPAR6ROVbiUeuuM7MWZA"
        "AKVxZsAC/P97rXNQlhSlnD10u4U1sZTxsHk+/Y4gsl2gX8HLVQjVT3ZV/qzHYyw8HGZWzUaZsVMK4TBCi9isxl6ct8W5A6nJbQp6"
        "26rZ4rAmRsaVqlYq0VRrThjB90YVjv56OvzlPjFnYlRCvRrNBeZP94W9yDly4WmjdXRcLXwiW/XqIB9Eqx2WWHcFA38sRsOdklts"
        "W2uyW/s7ou7o4mZH6YjnowQBEb91aeNKt3/5Xc+HP+14La2WJt8XWe8nROXlscqY+Dwr081RL0UWRSh+wjUlZHAeW2mLMJ4iVQXO"
        "LUL/3K5IStjR5kaggn+wnJDpKMmhPossAW9lj4+mQ0wXqkDoDhWam2GMPyqKX9LEcxxn8ttxz4rRUaGlwDMATb8l4pSr4kL2WQQe"
        "mqGQ/BMLSRZpvwvSKOUDfzVKlzGRdOlmFmEOo7HjyAPGWwKlYjkWVmmHOJoPmjhzPSgHMChrBbuE7wgX94iP/VjW/FR0xwA/PY0B"
        "lTYQZb47pA0OPGMMVREUZoqoqtDMco3RaMkpsgD6CazoC9LNP0UI3RG5Gg8zBmV4mXwwYRkXUx6nUhhJpJMesc7NjQtl6NKR39+r"
        "YO2fHFSEo16OFpMo7dgx/OiWzMGkRwoEwl4uxWvoI10QQMgxnbYaToKsWRWslslAzvtrSOgjErWEdCqJ4SEZvn9TYHwTiqdpmzFF"
        "wC21AnYRbh0jHHeBCymNVPorsKp8Ipmdm2+FTgKF30lc6I4V318SFGzpA7EnDopjm4YbCUd9knBofLW4b5iPq2ernCrMRqAjeOFX"
        "rW2zFGz5dYuC7V/4IGQ4m/ukxafdtuJAMRMRadR6UX9p2DlZmZ4qDMbOh2yPd/LHGNZbjOGzw1+CY1HDq1xhzhRmZ7JT6EdrE7rp"
        "YQNn3WDKZzLfIcffI7Hih0JUeDPKBeXZKToKnEe9gowIR4pGxwFfi5MlSmSih0DxUsWMK9AZEyt1hFCJLM0x0WOGdAtiJEZjW42t"
        "12orgrJE3tIgvPO389Wa0Q98a1sK1MMHlm/rQ/KrPZbx7ZIsE2T2/IS6eCj+t8pLC2XRbr/VW21HSI+SaJgGnTkXSCysqSQ5jrC2"
        "+C2xg5DH1h3mUZE82t0wPkV7LOpUSEN2Vx+LyyoXIuxbJOXu6GFZ7cQb/4D1Jk3LFyavdCCmRce1OCifzsMnue2hheI9yebxNXKh"
        "pNDaJhUcCF5FWJvlLnclpE2TLdmxfIaeikrMqRIy98nb79fKiFOkWNEJDJxV7hgTk8nR4G46LKrowihh0nF8Yvh9mAcd4MuUvwTT"
        "zq9RLayl4NtsdEVJp5o/8kNsuoWFHL9XSUWa3glMbnpqsDHsAFaYWFEJS7yJCUxq4jl5OE5MUuPgiBxaUfIg/BQC5YgUjpCk3Jn4"
        "76/sCNJjh1v4C8PUHZ4KkxJJroDoput3ZDGCmah1HbSeUY1ZrSgfum53jr4Je8IRxyyal0Uco93k1+iV8VjkUlWtCBhUVwzJxG9f"
        "6qIXxGHpfI4c+VyS7KdYUQTU3lbuZ8GB6wpgQ/qkZ0ksAKXtw1wvGylnXoTXqZnVgSRHppWiilJ8PQD86Ifilu0kXBxi+SZrV/BL"
        "+ctuhPH/Fccr+tVf0hfFCbN0tEt6DEJHTSf22Tq3pwms1lMriIF2r1Sxp2rSyllYspfv8DvzO9esUnxl4EP5jbGOgF7gmrPAAdYr"
        "UhrhZGVqhlSI7gmUKCFXh5iW7FTpDlBS/opOhpYS11u2BycmCdlg0jJGP1lPRhYXOdmlhCPES+q2G0fG/2l0CEbwg5ZvhazSybsp"
        "ngDoU62wBXylWSg3qROTnDvNSZ7G2SkFT8ln4+jktFwIEzv7XyYgtaks2YNuWYqBBUfAPET+tO/KgGLxxwTU59+Q9Bd2noqtMc0v"
        "FmG2/yH8xT1MamdeNQTGAsRB66YLb87WCVv6RyvKViTQPfEgdFSx24Cenzrs9ilDbfGfabQFNVmppN0jFH+Sdf3lSnZfkKMeqzd3"
        "hDeAc3nKKFzvyYOnjcOlV+zoWyEoL0z++Mlv+HXHeWaSnZlhTcCa4MsiEIiDs1LU3icN2DeMMhveYN3zTfQxP6xX4XVaKP+ieFcT"
        "da341kMjlnEe5zDDKnf/jQEw+iVtGe5bw6xkQBRkkraS7mAost9K3F4lxx4uX+w97wE0Iv/kLSbxilcJJvFL8H5amXOakBE+1Y34"
        "Kzc71or7wIQ95530/G676p085bXj1upK1B8GILad60X48ZWNC238eU6aM/096T3nCwEGoQir4NATJKjwHQu00HfE2fpN+HJ2uA4/"
        "wAcc4CzWDlof+pWpNjY6BnK0RxM/6fVXsSQIVRZWXzDcP1zRX5PVfr/bX4LvJOrP0dvDEOVNaTPneZOT3uZyF3OiVlbThcpIa6o5"
        "X989Gm5OtyG9Xo3y7XFTO+PXI74JjpmABm2Fg1QNSQ84+4qZhfofzma9tlFbq3Vqy6PcXaWoAONooePxGZrE2GslyiJlp2DHORqr"
        "OOrcmtOVsD905wVzctCRXdGSIdoIdCoRityDR2SQygvDsBxGMXdyqb60+1qtwHZWU1ZKyV9StSY+/0uYdqXibmYGbeqg+craD192"
        "KjVtH8+4DXzPB0lCMN07GYOG60drryWYwvykhxVb5qzhlK3h4AuUniS0Zo92zByEfYIkMYqgv8vCtx1ThRE2OCQWxkmHheDCc2Ux"
        "U9Tbf4t3jqdIgbFvYw28ebob7yZha/lSEreiNI0TOB3GmgYySG9HTu3MRZ/iLV7E3i5zQmAXjoHjiC725+PVpBXpm0YTc8Jz9kSE"
        "vEeOhKxHyaQkc32hd0ys0Z7OJ6hE8YMvXNevnWy2Lq2CZKcrLTvTpIFxfRcZa4KXGn49tz40c6fJ70iaNEuM2mE7v3iCfkJ5f7Rd"
        "A2mvaAisdcPchrjjAbsU0JRuI/CDtH5bKAU5m1TnMkFXBqvkx9vfpmXceDtETDlbr3k3VsNed7hB33gBN/joHQ9twApsIDa+M+j3"
        "4d2oqfBbfQceocufgHEewAwkO2tlVDfs5eGUQZWozxl0quvejP5Gpizk88mfj+Sqh9lJ3BXgSr9XDlBar6YcYcU3RWXRUJlGVbDo"
        "wR2aM+kbTvL8Xr0wf+mtM38/f7V+TUDhvuu1bzsM5fzf8RyNougw33jJpZQOY2DVBRXRJDhja7d9Knj+GE7BjfXSVei0ebRpOSB4"
        "PhHwqs77WxrM5zO9RLval/ZdVVoflZchHx9YkI5S1HHk0CSaxB0JxTvGaIqi8RSrWxSQ5ySxMfwmXGYCS+NSo8MAjCVwizzsCHmQ"
        "HZBjBIyTohWlqi6XWKnwUpDoXm1aDrDlwZbHFJ5/ynhLdvUqG8A5JWZfyRvsrnHj2ztS7GHAKI6KIeXvIcxd2DsKL82+bvMI4yao"
        "6AZhv4/59KoKt84Tp1cB1jSK+hXDROSzTLisBBNJpgoW2t0uSVKkBnADQTXYd9tFvjcGJMw2vQlyrsL+NX50JVzGUCZN6iaff14c"
        "ONF1kC3ksPmc6CDG+iuKo+HRmbkqSKro8CMZRyIdHTpJH+H0Aab/RBPflWzRDGIuh4BMgy1aEQdymzXrtpeqweMBVipaXO2zakYv"
        "2MeauPaOMHdjb8jpwOeqo/rtXrzkr6RLXAKWeXjF6KPeoUocOkLi9ec2gXHyXgVOxq8Gw/gt1OdG73ZXIuBMgEv3qyPPe24T+hpd"
        "x4obUS9Azv8sFw/1XqAesK/RP/RVA4CAuNd7Nybkrb6eJ5UPtuA5kIak6nR2kiYl6N31zgCQ/EIhJiMKaPIHB3BX+drKKUvAM6nY"
        "hAoJbcLT2T42srY6GrJnmo+zqXmtXko8iL17qUhJ7MEGu51mpo7f8CkpE95hPvQ6N4f9gy55/6APVbqg6rZtx0PTEM4SNmFC/88p"
        "c3/wabPUFRRjt4sjuotSAz7ZtcYgDPqvTsVaO90BhUrn+vWYSfhdNtTacNOPVbQjMYVzOebNisfM2P52SdWPmTrFM41MWyKSYqEK"
        "2LarQRBo0ffGapRszJP9Ok7O9Hp+5SrFE0Lba5XqNSVpLrwTr2kcYqCgE6+9Gy74fTiPmrcIfaYK/TAgmBehBZ7lIrLqMhsvXqQp"
        "qaLLIjejLDkM0DEOgCyABt7Jk6YD6DOA52eGcNUWVuEGVsjYwRb4qA1MsFzCuF+tqhegkwtYhgal8b532qt7VMmefn3OJ/E826Gq"
        "PFGpVgPxJTjpPRP3+aXuogcDeD//OS+6CmPQB5+GHOFNKV3oMIj7rR7jJZ/0EGobnVVTT9h2Odpox2s4vB9R802WBx2tT807H69E"
        "k+f6bUVy0ZBIBRI06OyJadG7cubCxJnLF85Yu97FTYcpBlSu5+KiPwR811cP2Q9gzmr/Pvy06Z1JknjtMteH6XoveI0aP3qLCiB1"
        "vQmvAU/7PLmmB+z9OVQ99OmH0dUogLVdMzv6Pp30KsxgEZBauwoy2XA1kS2PqIwwgOyr0WK42hv6crp682CiV9/3fub1r9nbWCPc"
        "z8eCOIJ3TseK8F36FvlnB1+wr2WzPDlo1gWKrzUZoL8P5rRfpx0MT6QrY97Ipm3Q9zJst8/hatGbBahWAjgQYQbgW0GBxrMh0oyA"
        "tUGAH+MUBGy4xtrV9FqFlo87/Exobyo+CfVmwWyrUhmOZeDMb/iG2mzzCw4AP41QpUUjoFoMK1VUvG4fbu3N7lIImKXKsG/IRoUs"
        "xI/ZpY329w6FZT22q13knRu4OsYklsWozlnGVxWeKEw3bFMFS5zxyoGAqKId1UD7ZglXgHRD6BUJLyflfhUJi1sFNQ94jnfofn1t"
        "BaAJ1/9YCQQcMW5FhZOgAbNbwlJZ/rJc7SFVdOIz8shSPA/TCpciRFIXhtEKtvzVr0g9NPJaIeYE1e354ajGO4291rybTsdOj6nq"
        "EVtZ3VEXcFsy9NTyhbAooGweai/fItWAwmo+PjodoLaR7jUrHAH7XucTIx5oOUDEProOCBkhgjSjuPm/L2EucxufTQfinT1zab6p"
        "TPjsZ7uT0bWRFP0hvXhbSYk6pKTRBCzm5AuxzBI86A9fTlUNEcRUahtnw0Hqt4T7YRVpC0FvBXf0VS5Z5ssd6v4S8+v7rYDMe8A7"
        "BWzbq2YIZBIT5YA/QJ81lYSvATmp4RABfKMkbowLrZdjeTVgJzX9ukIaqPx6Ieaeat7VtZrXuYZHl3g/9xpVOjDfdM8PT3tXc5O+"
        "Bid3VX3Bx/T7NVVpLs6wfMD5rnmnTnod6KySDeeuIBS4sdaV0XObCb4whS9w5DU1q4wAgNZGP3z53GaH2USPiovhfxQVfJHXjVy+"
        "us4WQABeHx9yrLxORBFdJuzMATBgXDC11Y4nlr+SLn/x9cF/o9xdFLIPk0yAyA0vky5Wz/Ghdm3KWFesqVz54cvzKu2Fo8MpAHPP"
        "FxnxA4oz13mwq7Uia47FOLDXDM0zqyNGGMXvKEeREEUbLoIVS1XCnigtTpE4Z+KB7tuK5dJ9zmkftDIn55j0iOIzRGBheff/03e9"
        "gO+mdaMS3Y1K33aSvpFYOxYpZCLcfUz6KwGGjdk6QMnUS9WMuCqIAO8eX080FdH9gc1eo9p5crHgO7Ff+IS8qXUzulDPe2+Hw05A"
        "FeVr/HmxF8eJPz1V9ybNjzRStToarBfJS+XqwSMmyMjIRZQ67eCf2HUtG6fpOyrKapO1REfM+4F+z6Q421E5X5U/YwG/tnXw4ZPd"
        "OYuel+fssFN0UAgkAfL49ByG6qhbqu/+A5LFraiF7xxvpV0A2Y9xUTVlOdF7lc2kZdbIbuOcNOuw8/BvkIrvkLTLtcII3Zy+uuom"
        "TMlnRHIPuCnsVEYJfAPAMSD8jB8oLF2Lp9jqzQhV/8INXTcvP7dJf7rtEXxcRoSvtN1XgM0jbq6CRl667tn6FQ5Yd0EAsUKMc76/"
        "pn5a1lnykO3OXO5oqMg+Wpvxdtu6ealiaszNHu8X8mR+xW4CrKwsXfGylLulqpkA+XVOywM3kPt4gbsDptGXffUrNyosEkszaAVN"
        "gbbO1FGShc8nTnovHwdCCx+b3O8NGfOGNeCNOXpyM6eKosZiyzF2nBtmyLQF3wsmxmk8qmqB8lUPCK89gwxkBaeJ2gurjbA314IU"
        "5ALfjwlwYvXqSXwZGRfooqk0A7Qwet/ajbBdPDXOnKCnJl8DCemHd0LhbpGzpZ6pCYymfmhU5ojcw8meHfYUwXQ4FAEO9EHzjayG"
        "fCQpMoVOUO9rAg6d6pyt70TuXUw8e2NyEmmSvONyvWK+cRDdtpNcy7ncR2ILFPH9yg55cRMXlZN7HxEqUgU7v3aWQFGqZFXRw2KT"
        "XNy5Y/yFVdJV7G+OPzk1u4gHETRnmSbcm51h6S1BvJ253a/FyTycXQmnj2fcRohuw+0lAFf3XFh1VEhfH0OUUfjVdOe5TXtkVJD6"
        "7epojjS5j/MUUflFF70Gn6uj4r2keMbrSvNiUFxboaeRB6JKxPDLizMoGpcI7IrsBrHuakNG19WiHZRe2nrObJBNUc3mlLyoZMYt"
        "Mbnn00c8VpkVLMDanju6DVQr3kp39rroCN07b1sizPMMcOEPNUAlIUrZJGbCDhdCHPymgQ4/C9wxmFl0hNxeq3khrQiYmrCmdrAQ"
        "h0l7NOcWZmUIhB/DVcZ69P78ucsXzrz13itnfvEqiXuPCQ8Qi4E3TXKzs7Si/Xu3TWwISXrXdb+TXiOaHaG+/WuWG5i7/sWZy+9O"
        "KIclFfBtsTKYa0Ipm6y+r4+C694LBEc+7ehp77rnGggOvrD9ggqwmDB3BgIB1PTOM+SZzR+Z7B5KZLiX94gE5paUIRULg/5eJ+z6"
        "trBshhWo4fmvXT7z9jlg/8OltJrTgxQxs6YnW5hF/s5GPUApah7ZI7Y9N6DHSLnibsklGHYc3cwxkFEcAfnQbc6KzJoTu0dIL7DY"
        "PMlRsZ3XJz4W1zIQC0oygGHiZdeGaFNm6/6tyZU7LaLXaSH3KFPpn0RaU791bNYH+0WdP9F1VOE9M/lfVYRI/R+Cq/WJmWv/sDAZ"
        "oH8UX+DFbrKyFiaREqlvFcABU6vskex49eC4GXt6SvGJNA34CnjDNxN5hseL+q23w3TZE5yC2/ze/Nkzb517b/q9KZt1RJ0dWZIq"
        "ZduKCtjyZGfy68zYX0vTrVWuZRRlpOvK84SuXSm1FF5MPuIStEfdtOeTFsrLaZXuceaHDv0gaI9242p6TZGl2BiMUoMM6V6a7cQT"
        "eMY+EjnjO978uy+++NLLlFIL9vIhX4bHoizG3i0Ntg/8u0fc+zMCYKQc9g8ZFwBCEyEk1dbeKUOaXIGr9WunzYDQ9SFNeeXVIi6+"
        "Uq8opcP+Hzh1WxaTZZBXnaG7kMCTmrahPHC4NhEI0lMqV+zHFGnLvjl7NW9aIVwHqvwjpEV0Ag6rx6zbzE7TSt3t2r1fyG0A7F2d"
        "BQFS1Y85IZBWgAKw0qbb93Nt3j7zdwh+c6yiRwJxFH+zZkbPto1Z9ckRl+3WpBws97UTL5l72WzPGZ2WEXN4Q4biQZGVm06jAFHo"
        "Rufj1mHdsapSTqNEWQMhlT9VYW/YDO3ZQib8oqHLkTiML8tWRj8Kq9oTGBFvp7MX33ntwuvK7wbxXy2XdEOcagF+KIHWHnkD35co"
        "4ruWXSDuX0btedRWQoJtKJjLOCMbJanrrEu8KifZQ4YxCdfmo56REdmXtyqiwp4btgKMU4Re9QuRaie8J7d29wKZZKXtJ06vhE2n"
        "TUbdy2q68Apxe8Yzi7RlWY5O2ESTiUc7ZzoKbKL46jTkuEi48Y0flx3e54q4W8ZV6aESWx8pTyE0JtwR/+p4eLYTp1Hf8Zp3t6LY"
        "mavcLzwnK5gJ72WVSaJddx3SjmlzD9p5kKzCDcBUutWax5+wYmRVOXHuFeT4Ky9lSdpPlcK8MIOTVRagZq+EomV3YJgPqTPaiWPH"
        "wnSj3/I0kKNjDhCBt7r9ZbnyCJZii86Y/rRcy4EOw3BAr2lEcCWl7/IyxiXUEFSVG4eY1cK1sMvmxkAG923Jk4dgGlMGiZrBvZfh"
        "IAsEQt8RL+Cls5emGvUpTydK3PIateNaKKnOWTHpNixbLuDod0eAo3QbRAWzyoymXkhGbGJhRvWvUoYwTMFtoHl8p1w0jfOmjulg"
        "pv8RLXe3JOWBDgUy6pdH+e16lBER1IxNpERxhHjGJwKFkg9k0k+HIaoWf4ciovJuQpCaj4b+VYWkFEOOjWr2R2jsGCKClXDg+xIe"
        "RG2q16rXLOsqYhF0lqnPeXNe94UXjF21DKzZlYGeYQAOwXSNp3u1e01BtycG+nFQbuFc9fqctwDC6/IcsXJ8S9CEjz4im3QVyS0H"
        "lbz0hnjyVL1hB8sLRnNMCxCinttUfY48hmWkAlEAvG0aLkWjDAQffG7ewCGuIW2QWSg7LNNim8qUpXrSJZA/MPlj7zhVfMmUcg+Y"
        "M50Mig19dsqqAhdcCpv4mJwgP1c0U9MAVIYQsgaemAQgbe7GX3S7avGhLHaXLkt70yedpkXoUYXrktz7mZIXPvtBkO+EXx1Vm0qJ"
        "oKS/UU09GSQx1nIzD4r1DOQ4II80Sa95StvheddN1lA8Hd12/ZXVxcUoSUd8Ts9tsli4Eq5fCjd6cUgqmPrUDDq9vtZdB86mDkLQ"
        "/m/3v2C+YnXQBn7nFYon1YZ3yepQlGXTgNSOJ0FVXEaRD5rSiRiPoesGETQP2YAnDzx3V6+DSBkvV7QPEwh9fR+fwLYUnMqWck4p"
        "cF6xfI5824Wlel15LyCCrsCQdnqJ69lD5Tk6x2o9Kl4X73KOCczMFGP/FFbCWZ/ro/Dmazc4fir5rnxgyRFj+OJVhptzBX72Oe5Q"
        "X/9qnsZafbPHp/HHs3qo5LXPOd+5ohw2Y7OoqE2uKhdOK3GY6yLMXmDKKTPLvaym0bvEbfhD8U8bxgPeWHPXT7NPHT+2gjTJP1OF"
        "YJKXtuXdVkz5frz1J9czzcAiPat5Y15kh1AiEjw5h/di3Gtjf9N3lCQVPolC2/dWxT7oOUMbRgV3WnN47NiLAIfzAIhTvoGU7EN7"
        "gTjOGZR3EBOZfSNh0RnvR6Xw/IOAy0NRt9o5J028XTayosS5O6PfU7vS6qU1rxOFwASssN+f672+gCoz5Y3ZAiI7jCRG2K8s8GEs"
        "OKAGHQI1zuqUfvzyLlxqHMdxZr+AqQSqQRINemErOtvp9tpJ1PcXZDKoi2blEn4d2Rphx5nReBIzZBtVBAEK3Y6coEZmQtuspjT5"
        "2vLlsM0UrsFUnKPrDueaFSN4Lh0AkkkBYFQFH0u4Ncwsc0iTb7x75nXPPzs9eXa25v3thVe96fr0GWSoFfP9KbaeQIYcuYNz85em"
        "pyauXL548e0mc+XrNe/s+emZusUV3uzmmEKX31vshcO3bZ4PtquqOD7uY6BJv3ZnDdjHFc7vxmqUDvE0/E0PsPgQyGeTRmVOEnr7"
        "26jfjpML3D+0sh55o2rVGwkWk2DwAX/jAQ2C2vSs0G55Z2Tfd8tkKOfp8m+W1U4jqRKEQO6ziDSUN/s4V1A7ARL1RfKLHfbppJot"
        "w+rbjk8pAHk/Gp6PKd5FuwFo63xFpVLqUIs5af8a7JBzKfg6LMLjV9BqRfiLm74eFzQUhErUKz+DYJh0V/yq7kJ+yztqi8O+5apN"
        "KJO83RljUqaECmlJ1VxoJoTG0QU2Q6fsFVgoCvORsHoNemGMgkFK6VA/pFyIjLTh5wxuorSUclzqQFVYKUpYSHSY5qXDHKYy1OiY"
        "61TKgLsYIVNRmQwH3Uk4qVZ8M0IahPJNqxMBGPfjCTrPioZ/shknQbyspBO8sOeSJE786zSlW6zOzUiBAORwHQmiNYzzbDa9dnSz"
        "24rSGrs9w31R00uoCrIKISjYG3lT5CXh5JD7s3NI7ultY2Wb/cqIaq5lqgBjM5pK8H7cBcIM14yduU9XgH+UUZowylfqNJSbozXm"
        "0/Qr5myd5nLEmWf13b3nKT/Sb61smKc5pknCV+9p/4gdxwPeka2sZKWktjS+HNt2Va7rOT/lNtpuZOuyPspjSTBxJBUtPS8EXbi8"
        "yfl3334Lye4JTMkD/y0kp06kK2Gvhyl46O9184YT+0RUPQsFxNrjuaMRmth8ZtLbQXdAVBk/lHZIAxZZ19uucNe2+P12xscBu83i"
        "qU2vED/SXBwkhk8QpcxpFQXcZJBOgfz4C1XLaTpHSAquxHUbXRQEbrjkJlBcnCmB5uZeLKMQp6+Xcev2yhDxG33jM/LV3RcVkaUi"
        "XmipBmWVUlgrMYpGThnnPE17uNk4aiyk8a9FitnC8VuKIlFZkICRekzZ8HcmVfFYsZpnUhVlleaYrsI4lUJrv9hXVPTVzCVyCnmV"
        "JWiLzWJZzuh0AV0kOkBH6EYxMXFUohTQR+KEfv5zLxtAYku2uLeVrGrQlWrQQ86RyMrb8jZRGJgloLG0h6ZyErFDzD2v4xuNtJsT"
        "4MbMiUzb6ogAgX+gDKDqNEU3mrk5xQe44/gE04pLJPO8VH7IzjGwwd+jHKw5VZFCshFqeKBpORcN544ctCVePkMgABSMoUKA4BkF"
        "BOS0QJ0GkgA01RBUtSPchKdWvylNXMV155GMKsWysaUNSCLL4lDEp1kNaPVZjXHXO+E16o7e2BboXW1DsZQv5mMOaB8dy6p8LdOe"
        "susWOoPmEJKMlvaiaOA36vW6aBRGxmQtqafycQMPCvV72XAAzGkhHiJcXOG3+19Msu5fJXnadrR/nk+WDsZjhEYxI7EpzKYKTKk6"
        "YNlS95cuvPO6yBuS49jKJaxcsPaYy6K6AQ/EVHebkxNQCPYxNrmx4+xDzlwsKY/kkoqHhkkzgmbZNAqTVmcyiQA0u0v9iSk0X7OO"
        "gmvQc3ZfHQ1ItjfWjNSZR0PjPeo/yPLvuX6qqgZxJuGUzqVyj2dN6US2vTNn36xp06PxQHMz3szZCYzMznwvfHdRPifjbGzFSbKT"
        "FgxZUDg8m3HYAA4/12XPayYzziOKYCh0AYH2XBfAqZGZd+l91MxkcNoZF51EQfXKoe0jzlXKHHdAgH/pIkPVqxfOvO69EqYR3kyp"
        "w8DnYYWlNE33enSKMEZbdcB92LhICjkUJ/QuT/0TSDa5/tIVvMS5OH1lk+rZ0mMn7Lcpc1QveI8/BwuAZaERoUn1ELnOwfJQY3RG"
        "0PAkwFR9xosF96Wq53A6oCYDthsIXdKuwfm3aSeA0loviSBFwX+zhNuCdjdcUj7WgzBJo1fhgTuQtDpDqpQowbJYmDAz6MdrvjZQ"
        "8cpoWRIYrpFcz7hd/kcR0OUgjC68HVxkAXW1eVgcXDGk0QVEkq38FChxtXgoWVWUKGSKEup+xy70qghdPi3KhT6ICd025SxhVbfV"
        "vRPDJ97IDFJJvODkHWTQuXT54ivn3nvtwqtI1tYXgVrMscKPQgAutI1P157KJKKuuXbY2pIc3bwOt7WVdMy6rM7gr/z9u+fmYXiM"
        "cHuerFJz2lquI5NIMqV8TR/jZWma3OT/WK9N/3jrf9Rrx6H7Wi6QXBDbFiFK+64p9SvsS1SgQcL9ioRU57gD60fN96oNRoaGyT9z"
        "mfid4z8sZkYfhoq4EM/UML2s80NKpkjtIMRfq5Zlo0CjD4uiyV1czTuDV8zxKYWQkaGyDA5MGWZLiYQuUnoM4niOK5bH5jGm6spG"
        "8JGVGMg+eVPUU4O75GpjRzTOVYUUwJLniFPHT1wSyG9U5zIl4xBIpHy7TdB2da27bbsaofIh/NbofFRZOvHVIAnIUjvh9mlel7YV"
        "Tsc3pqrSnaZ0OJYat5itQs4NW6o4gpzUOW4Ip1Muh8tXEalnhic82lSyUu0IlZVhr6cgJIdBlKNYIUkvwaOSnlTyGaHZwNenoL2s"
        "SIphMVZd+f2daob2awprgKkkpXjNRt3afPGFYw+hxSwAIbqMbo9IXwrCorw8ArYUnpLhblPyxQaL3V5vHiN88eo9C5i1Mmf/dBmF"
        "C2Al6zUTLFyzAoU1icPOLcSgpWlCL1XWuKiJFGCEkRW+pThRB00D+QWR7uqmEN6aF/VbNW+95m3UPHSJH12j8AaLB21qjp+wLXGl"
        "XCDcqrXs8vBEx4qw6CurSTr0aQ4M9nTth0C9zrSWZQl8GxfZAKSMPyBB4L0kmxAZeRB5LWwMyZ29bl4b1gv5hxKZjiaisuTY0h1n"
        "RCnGTIAr5VMV/pfTeVeUIKS8sfZIjtk1Yr6xTtH4V7vXarhcJEaGQL/gdavez5FKw/9E+4rWKZDi/cWu4sxoT4LBatrx9TRhJ7FF"
        "zZtGaVAa8la94PjCpFG/TUDPzQeBhgmKjhgEHfyH4KOOn9bxnw3tgM49AUVd6aYRwGfPp9nYsZlwppzpzD7jgM1tvh+KlQdW1QlT"
        "PwwwTalwInbUQkx2Ung38ya/IHnHNEcK8PnexTet19MIo1dNoH00MV3zoA/sUFjV0+bnIAjoF7IC6nFQO9HMw1XVmwCIq5J7DUre"
        "JuiLxoyXM93AdOGXuB39Ii18Z351hWwYrQAE0NVW5PupSgQDh+fdhIOoWjwvw2q/6cAxYJXlJg6tvvbidOg2gVlbq68xcGB+7Bb7"
        "viwvpE2BGHYcgj/4I157q2v1FOb7NjzHaev9lMVM2k8xkRQDI5rEmqYNboTqTAXDcsnoeypTO4r6bsJdSxF23y6EzDohdhsXx/d7"
        "/BuTvn9sqMw/uv6w8be0clTcs0imSkJViNOIS7DksysSVaSQ/Hn1XeVaQb8s9cz4aMFBLctlEe8nC6vNI9ovw2wo3F545/WmpyIk"
        "JOUFLlmSncjNJrL7mOvCShQZ7gWLxsjRLwOHx4wsO/UCveZ8SEpOE+7jNheO5zBbPc1kONT4uQjdHndwrMpttyRo/hfd/vClM0kS"
        "bvhX6+szxwHY148D4unCbZUNYHxYveYg0qV4KD0ILvL9xJJ69UBoiY6GmO4RyK7PfH8iitaauYxs0tcSuT+wTMEDBcqIbWDm6isK"
        "wEF0M0o2fHQFeZ9eWVCtrr5/DdNoea1eFCZqfKT4iTh3Ye4nMeo4Kys9cS+Lxi/BfVYuEggLNRzXYle4OexUFQ+JCUauZ0RmGrvn"
        "lBIevZmix4QfAs5gnAbvoEGKoZAVeuJOsMtSgE6yfRtzG3IK6R1VKGLPqoPu+I3WULpgUzErHZXntzJ369A5YfM5CemTP6uSWShl"
        "oP+8I6HSvebsqaoiI0deUFzeQwPHHYdg1ExMz3knSwtd5EnPnwJJ9goyA+bGJuFaHqyvQDvo+3lvqpQjgfcMP4L0eoogh31iEBz9"
        "Lr4/e3xmZvr4i7ONqnfq1CmvMWvxCtgH8BTQ+Cb86L0kD8jZlx5yS3E847jAyzRdveRZa8nTdfmSxKv9tm9L8ZPWdLOrvxSy6YBW"
        "HmBhB3/T46ZNHm8E9/q9GrI57F8jKKaJbxNb2mSCfu6ds+8xZAGfSskIN5oebUPSqXo/8/zzAISwrbA+5BKb3hVgY5v4ZGTP6bIr"
        "2zEnqiaqQZh10yWiBUD2N7qaHAVyoPIX3aIlbFaV7pWkdipB4ZM/A4iTWlQlEdUK5I8xAFNlq8aMrY8w501JOFdNx0LvElLWw0iA"
        "pV5rS2Dv4uIipyg+S1VgfNiZ87BHS5SCLFPbAp081khSCYErRP+o/rAHO40oSvCS4NuEcm4siWUfyASgtdfhYRcN/Czj0ED4CjZG"
        "nvVs3IuTedRlwK+VZxuLs4sReuMVNQiOY5NoOpyeaRQ3aWCD6cWFl4/XmalecuQvfGFOnlmCl55U0cWbdc07bofXO2nPf26TgG7m"
        "RQS66dn6yHux/jOQpKfrAHr0U2MafzpeH/2sKlL4UrAQLXX7l+D+oJS5FIRJi6/wi9QWpsRvHm/gV0AvM6ozGmZqhmb+YlUtx9cI"
        "eikjcsLVr1CrmNU/jcZg3Us30mG0MrHarTjrxsi7xtQc/D3hncc/iGhmqtLnuwQSJd7fujhevTE1PXN8FkNez7xy9tVzrwEEwWw3"
        "LEjpriwRoGAGxJVwKXo1HIb2WVAyStN803t/EC3VAPqNww+gAWCXLy8thD70FiyQozu/XqNgzRsm3hDRsbZEYlcB8rBviTaafy5w"
        "UfpAFMIqxpJQwHObmQ5G3v4XmeuHJEWTL4t4Xbe24P1Bngxgz3ZQ9huDpb8I+b4/KMK9bxThuWIsjAMjFs5h4PcHWQSMm2Kh37qF"
        "aM8jntUI1NIPZZQ/j5oqRETyuWCNj5pWIxKrYHJt3rPqhFI+LrTvGCffXkjaW72zZ3vhyiBqGzp7Hq9q/rZP822n911CC+BPT5l0"
        "Th0/ngVMEIneL4ZM7s2FzZfqFkDmzuOqtdkZ6Fh4v/p0m39N7z0ZY0rrypaboZrsQvEFUSIyS3xLLt+OeeQxGwNZsLJtJaKMaVuc"
        "4iHRDYXm9eMU4c6viSXolAg+1QI1dEOz622lYsi8BVKofmzFHo+O6XNdRkc1nzlZfyEXJLNAVv+pmTr01EDp1bplC6spJTxb55fX"
        "Ob0KBvUHL2EmLkCGxRJmRbmEq55QPHd6ipdh3PUA811f1/loz5x907v4JqAl/GHCw1bGu1wrBDA//fKoqSzrz21eDkCWz0X9oC7P"
        "xx/75Lq2vOBbfBw3gXev0I9JZ+Ro+vA1Evh1rw185dHB7ec2cVP8y9UROjUCkMOnqgpeuo7+d4JZ3wgWB+7rpE7EH8bM9g0zW4P4"
        "ZLI3ntu8kZ3mG+On+Yae5hvZaZL/AawcxB2tz7hO369az5DtvpbrnYOJJBmR8Xfdqox00po2RQlQ8Tjyw9zyANN7tLA2In1gvqLz"
        "UTiQxREIcJ0ZadNDn5h0+Eovbi1bjTQlosQ7q4tvLkiMl4pnanoFd5LSs8Jk2KT9WGWJkQpSlMiH5mp3D7Mg1Ca774/HO1UJPs84"
        "n2QLJmXcyBeG/XmMR7FMdc/5uuhr3oIXDyIpASXO4tDBGWBQsz2oKqfFPVyigpOmByrzmG+aRioDLGKVApOhNZt0NVkMqTBVZQFY"
        "j5QcyN1ID9iZs2yAO8vZ63tR0rRtKjpIhiuwSl40ECY4rXZpeOaYfJRMg42J5WPLjKZK5E5mauceMwW/pFtVe0c6RGEo4wV3cCfA"
        "7XoNfTpfiTrhzS4gfx2ELdGfD9jKQ8WjC6qFOOV2aqaCDUpVdIluK6MYQ21g6VBaekfxBHLbTNnO10idL7ktck18O3OFVioPC9zi"
        "VrDK2aviTr6ks6xR8TNfaaOoplkTeAouaAYSFH6Bh2Gv6U0z19AEcQQ5M0nkNc8g1PQULI1UjGK42u5CZ1I4ZpBEwIGcXU0SkMTe"
        "DRf0D2nUW3yFgU/3VYnWyQMPy4/xs/m17rDV6faB06mIe15FDSQlqt/dGETSQ1rQKggC39pwIOib9gGMqjVHyyWR07rB6SALKT7G"
        "G5A/8ESrE/aXooqb71y0xagrdrMOu24ZFl7TeUUeSYopUWgyzIIUrYzCIAT9IjWOmGJ+VhFUUqf8oYqnt+tBUa92plKOmqLiHgWV"
        "1Oh1+55xGPcuy/Ra5tij8gcfiCR2j1Z3TytgLbdoLrPnj/duto2rheZgbUf8nakeaBtk06FOhWYnpJSMwxbDM6cafKuy8RdW7Qq4"
        "0rQqu1pQ+o4K3LmuBofVqMPkZUesflfDA9dHd9QqeEWGTvsIUKkytAr9RabKH4kSmyPbchD3OJkpvlxUdAV+P414hUooYkjR6dPe"
        "1WuoIMR6I1G/HZloQcw3TZ4jnFldlSVNsXCPKT5Ic5sz9QfFk4FwFBaPuLjwftQaOpNiOOMWlENSRyKzonyk3EP+iZycVDlh5zC3"
        "mh6/qko/bHOC8/umZvsOKdlU6osdk6RRnCDzouIO+Q19IBk5PhC6xynb3eqcbgYf31QdrRqnhC8YLJv5BD87bhZ0t76nOBhwbGVR"
        "8S/tmkklDi399CNj7UlYuOU9xwOncprq1LEsoM5MkBmCnEzobNEH24J8CiqS0hYaB2KSfoRIZAH9QyC9arL389nTv1d0/Iv18Lwd"
        "9c6TMNDpZxwSBTLRRRxDQezKMeRQLRyZ47tv19jVjinCCrFPfQGSsZKsuFc8Q6jRRSWLeoivxfz7OsBdWHJtcHzopJZXRIA3HG7C"
        "LtXk2lJJMjCJq3GoYZ2I7c1PLB7nYrS83K0wHCvBtRyq1CDMVCZ8zNEJwE/dJb/ePSfHEi9FgaxDxbaLoDdTH3XrmF1z1i2Raoc3"
        "aCEW2FhdYY5Suz8Fpi0IriiliSp2jkYHyrcO3DoFAkl58FzJ2MR427Bjj/GhkvvhOiJna7LmKsuKt2QZzf78sNVWdExhZq44lVyp"
        "2T09yJ5yiPN8JRoUXISMU/VRYbqq3KmksK3UjVeesBpSazlAOQxCzHKPtrpKgSeWInfGmbSodqaOdxT3AO16z950xHI1Hb+djFDr"
        "7J0MI2VFdWDRxdXhYHWcl5bETq0DwjPAOR+DPKnN0GQQXkPCSi46qU+IlJNP5ApccoUJGFOEF2sfCpm3bHGrTMVQ36o1aiV/ldoi"
        "+YANMbneoQ0jCHukdOpVnfDOAWO8aInr4qaiYCqHAY8JEhNfOIl1KSwDXVxdMIdcnvxZzBrZkAPnpoPA7dMavyd0CEcX9VNgHSar"
        "mZiZLEkZcxePePfYMcWlADZtMGVr8zoYWsIOSxY7TrV4EWAcohFQDMqX5eiuRIbxW7RIrN0mUFgtWBbL9bly7HNZEajwlCyhakeV"
        "6CAqaWDUOrxjlsOwpHzMommT8Mwt3byVVWJ8qksZO3tRLQ7706RHsvveVnWI5TLWxlLtQDKtKidCKnNDGopgEKfDt1lOQ1ayxf7B"
        "ExjaS7Lt95IlrrhAuIFXeTF4PwWKSAEDLJjka2ZL5kKVbbOwY1pBJ+r1UK3BAXv4AdnQkfcr6nRkZVcs6wMT5cpU5iMsclGvMXYc"
        "Jhvv6q+vhd2e+HxKrdf1ofJTidY8TAlSVT+d+7t333vz3N8jpiRbCvactEQCqDQqhclsnDwpJcDePEQg18yZU7umCNJ2cpBm5ZNH"
        "F3D0q8SQmxqVJrRERlH5u35PGIuv2WsxwiLX/cILvKtzSrWBW0Zh0ej5ia+pCNQsnPmbqNXBsWtkkAI5Eaj0AH4BcRZfpnigEadq"
        "wFkHcdJd6vZNqLTrcbWpSB/NoB3BiUdYSQVZ/xQGi9AqW6JDR8URDjWtiSRrlmXW+QBX0WkUhS2nTCdQ7hD1H4hIkUyeHmcWxL/j"
        "RpwOZCM4sBXWUrEFF972FQpfVQZuHHMlSMhhXK0dY9fp2enAX4GFZfaEfnJj4LkXHYBVYUGoouNHi4C1mZG8gdQ9twmdKCGxSCp8"
        "snud54MKMHFRQ/hhrcaKUFwdFWZPKYHJh2lEFV9Yq4CzyyoyeOJ/iS6jfOTVPtpDojYPrVPOCA6oqpoubGUUhQe1pAL0OUbsOIEY"
        "BQvb9xF3BBP3bjqFf2SQGlepxVG0ZY5YVHzD8f7TeM2pt8KRkw9z8gUScZ4nhmjtleHhiVM5ZBaIrkkrOin+5hOkysDlWaEcD8gf"
        "ySXWFEwB6IPZOxTbUJqEvv5ULdJ7GQjZZMRAIOYouNqDROdoudRdj3qX8YYhGDaK0tIcSckOJ5K4GnZXKU4U7AEWV5b8F6wFvIXm"
        "7qbHjATyRJpJ+4YKfH3CNFvVLsglLstq81fCfhvnt4FfmBWiWTE/CuAAfBHgodwvF9pN2q2VcP01YxCYrZsshPALqVmaticIc/5S"
        "0uB53Ngq9cG6l6KmUuKA26pqo0YX75LWYoWy1mYSJXZcwzwnwL04NQneBDUMmvNziujDpOLibBxulLuorm2otK/1SprzxLXuosNv"
        "WKTLdAKbnHL9ea5Y5nABeyZhtCNE5GwBnC7zcFvA/g4VjHOurY5xU4kCrE3DoEhgavOZfPLixY7AOxf4yEi12yQPo2Ds1N/TcdL5"
        "zkpUNsQH7ymn2x1Sy7jWQSnzobD3k90y3CIHoFzty7CpgTNEKwV04BmhA1RuIU8GsnTcpMZS3BjQOM6AZbK5YyEoTDeiG8qVSarV"
        "bN3mJCAOh8lRHygdzcR5SnrPdv55t38zXo6cTCpFv5ukVyX8wGNyeH7kqm/EyepjJkDiAOsmasSEXYZvoFRSKqUC8gwqz7t4GeG5"
        "KpTKhO0BS17emFw1Nhz6WZHwDrkm7WoTk50LkUDtu4MPrGxclZLlF9/GLM3NmuCUV29m8+xdKxeOjL07O9J2xeBfy9xoITa73oc6"
        "buRhcpi0DGPKS6Mc5ji4e/A5I9E871NnxsTPpqcsvRQk/9lXggbV0G8XwimU/DwRQRNt2yhVAdixxplTeywlZzjCnwCW0xOxL1XG"
        "BiUgzXnrD+OI2fxxXad/BcTh1v3TYx3Ofwq2cdAaMpu+w246o9DuP+ejtFFY+wu+HONrXwEGTWkrnhZalXNvEQJwLnzTVGPL6BaL"
        "1DvFiqBMNdZDFPp2FVXGcSglflnMPRRqtv4Kajggx/9bGXAMQ60yhyjbpWPLt8KOS9QfqoqAVi3uWKpFVMZi3djL5868+va5akC1"
        "eDLwp1OLiW1U87e0roO7TINds6jnMxNKkEhC2KUkBpY6jZOabNTkufZSVG1qJ1wnyc6e/MNJMQwfkNFmkDLrBHHJKJ14kniVDJrE"
        "7yL2WEB7J3qlGpMxgNUkBdKy9/Adle7QBUlS6YldALGZQMk/NsZkXMlwFnkVO9d84WyYxJFHYRt9U1oYKdUrMHerEprc0LJL9kKs"
        "CWZlhuIHGUfZSulBWM5JbtBcokbyMwOjBqysNxDL2LI8wvzFYRvzjCGK4rd9FSlMsvrcXDan46YnXvZt4FnsjJz0NnWY2RoYD9tq"
        "MUFH11EBzRhtNlwDQSU5zO6WOPdwFoedXNkAN3/Rzv53Wd39nkTrICiSexvX5tplW6eTSt+ZAgZJmWpjHgj1BB9UoFEvojBhQEGJ"
        "dZWoUessKqVXgI6brop72q0FK4OkO5ncNMQxo3QMv7VgEksepa0SqEQiT1o4sp6PLzt2GoOHmrJ/qv7kFY5/7WSfs4wKe9Lkt7L+"
        "BPRKzp+AE+yS1PVblQLCcIAFabV8p4jUTgYx1zSNqOW0JjVNKez448emUiLHW2ESW+XAgRmDxKWEDWrbBal/9h/VWNzS9oU9gmuH"
        "RjApyObqHlvJSKzN24Qqv1Ck0tqNWv5nVaFdqlhxgPRjyf1An91kRA7c2UXT0KtGwAKzNFCuZHSXTn8ZrJFnCHzocFYSBH+VS1n7"
        "5GDGHGyrPnTyMthiN6Fb+Yx6iV3eF7vKC5fAtOBGCmif6XdXSJXL2Q7UVTIFGTgdZDjAXMwql7MIkjS2xWEbV5+cfwQy27C8ETCV"
        "2qNIGM8jVPgy/GXeV1ozMU5PcIS5VH36QCnmYIdKPG4TcfywyKNj0yT+gKMbBd4y8yjsPkl+Ww9NFT3JLG8YIidm1/MxhnT5yYMr"
        "XFkTPp2vNikNnH1rtHKAOSxm0mBcRbFF8SCsHntNYhDRB+Tp+znXx7tFOaQf02Xzf/iyoWQbs+DPcluAJe/Qraqu8uXfY4sgkY8t"
        "dWPEJ4xqBFadEvdXDNajujKnrSh/OLzGbL3KHrvnixuKAg5aTr2kTVQtjFvC9jfRggIbx+GwOhgMn+losE4Xs0Hod+H3Ny3KUHQf"
        "dd5JK2pZd0e3bpLXhlcXL598P4+5TYhOqIzll9kP0AfukCPiE456X8c8bwn8kW8n+NsL8O8aP9vgFhvq2wn+hi06trhDecrf9FsA"
        "ki2ASWHEMtX2MtAIV2CZ6lB9xPG4ktRAOqmqKoBStZLh2bPYgo/YWSx3MUrRG4E4KlHVpnWsB+d9JzsHRmxZelg6apiZN+Hhtk9R"
        "HCSdATyoVim0K998A37t2M0xe0cHm8ullcwUdi7T4WtAvV5NwiV/HSPG4L/1BvyF/xaTKCrH3jj59QaVxMCx8SWZIsDChvlhQ//Q"
        "sfOXrEMDeH3Cw1HbSAY28NtGXSFTHB3RPAIuQO0Jr+EyOus6DBKgc52mjdtiP8XFbDTkIOhpuJD67XU5CfNkw9UOryEQvoQg2OFP"
        "p3Pns547gg2OJ7eerFWJObGedJDmYcnTkRNjpkPM9KZZ7+jbbS/Avon2MuwbWfMaNdk9a+OPApNmg9t0YzGmbb0OU4Z/JhCUcJfb"
        "G+qnDfxpA3/qHArR60cC5I2jwu9KfDOioG3ANO32Ov6zMR5k9eyCIEhqhXNklETdmbkChiqbLSMoGNmeNeArLPvhTveXcbyip9tN"
        "TIZAG8hlhonINDmPA4s6ZrQimay3Gv1hfguFGEVju23Fx7bwpA0eJvTR2vAszIvP5hwwTYJlOHn89wVciedsS2KTClMkyCKhOr5B"
        "eGCeL6tUCAHvf0fU/zsHie9/Zw4wQwD4JJZtmLespW4R8Qz5TtAWapMNDhGxKhanv2xaRENq2JGfUM2e35by5RRfb5PyGFmYKz98"
        "eb70vHy3OmlVWP8CdsrmjrSqy3a8s6POjb8UezbZ9G2vmLrpVQeW6HRUkBvLJ7kiguHHk1rmmlop/5Nyjl/jz78MiFeWFQV4WkZH"
        "QpgVRhITKCt1KZE8dA2YEcmVt2yTI/gZgHMZLkQGCc/lkLDxXNg0xIv7WNNEtuP+0FFE1k7n/X+WrxDXhHwIxGciwrHAakk8RXfl"
        "OycJaHEOSd8WcwqFXbEWeDKLb1imzlWytuTCQ+gGzf+kDbh6GbgnVisKHqFNRe0+7tbpAiGXZDhdzvreOBRVrCbfKfETy4dVfnpM"
        "R8+JQeaN+YvvcHZlP1NxKeA1SG2ZPsW0zjF443KuJpjaDy4V/rOG/3SuSTard1ZXFqIk6KavdfvdYUTWTH3QaKyxgvEsomikW/vi"
        "62te0bl1FFRULDrOdAgDrmVvYT4j77+QJWt9VMM/GyPvx49+g2I03zauwMIXbYQCITZaHtG/pG1ocEh+oymuOaZqj46NPmxAP48J"
        "a54+wUdkTHrOr6zEbV07fvRkFxPBqFv0e/vwJXEViuWOQLu/I2rMD0jx9NiYCO5RsCspvCQTHtKuO6Td4VoB33Mt7cBLVWogsjSQ"
        "PeXrPNuBW9iixEA1z48BBOIN5dBKOo5fO1FuRk4Lu/0hsTwtgBW4J/AivQzYeQ09XEDM4Bw0mA8nf/wuOxozel8HTJkyFxozct/g"
        "J2uE79f4S4e+oMNLSr24KXASzMVRr+H/BcePVyumiZUECKcIskHmBxyyo+aPMgshw3wHG5QqteO+jytYo99aiHPXmaFWr6fDJF6O"
        "1CQZuHXyIgRGlekI++x1+xHpQDEFyZx+Ww/T4Kk2cF8mEHfjZKcsDr+TFqWSYcxPp/K8Vw9mFQdHEILJ07Y5YfYdKi0NoMkwqAos"
        "2JpN29EcCzuiaYZTABblI3KDGK92cPM2rqEL4NWrqHq6VvOuqu2jz3IU9nP6fq1q73gH97iTMvnqbNhfEErsHKQc/nayBKt4ClVc"
        "z2OA63L8DMvXZ+t1wAj4bWQnVrpuZWlco7xaK1GYriYRZVGi0auiI4JzAxCis6VOX/BmrXmSvIxrhf+o8Yx3CoHxNAEjJe2cQaFM"
        "mswccgFerFZcIK3BEDD6Gs6gOld2YPLUTB4AHkY7jm/DX5y3xYT/K3olHXw2SdholxhWye7DeKXpWRGghvhZAUIOnqllUFbgDeP5"
        "pIUuZMDPk65ydETNJqEs3tnzZ9559a1z7136O8RI9TmTYZRSBXINPY71uS/U9S7ZDdmwsGvmvVOzOWUphmJNZX9HtuXfc29aTNEe"
        "ZWVGjf6g6W2G/VYHLoip0S0V4/dUDkW8bBTAo+fjE1FgjH+PeH8VwdxaTVJ09BCDBxJ63MKezo1vlnz0TbTKeCX9KDlDku6ghv0W"
        "EnfFw9v3fhGOblHde8TDeL8b8he+N+R7A++58RbUahBULE54IsUvIq0g2R1Vibg84GGsphvclMB1g5p2dNOqUH3NSvP+N5mp5v59"
        "VFotrld5FGKfuTf+YYN/6KAjOm94E6eEXAYMB7i9v5ZGE0mUAp9J+L0fpWv6+2jOrc3Du/Wfd5922F5h8RHZ4jOI5xVs5S4gR9D/"
        "pZeQAssvRcmldb+a09CzKqAgyFQsUJxYwb5wbLd1unAhNBwOw1ZH1/Fr3azx3GsYkIVZMPAfmZGkH8fEVQmnoHVkzwEpuyNHtY56"
        "erUXWrGe4ZARVKsIkPnnADinoQ/REjIkCOGIexcXtSbf4KvnyUNRbSDw7pKB6mZBqMMg7mJx0kwB02y+8aGPuW5RWliKhk4++0Em"
        "9lrnkcxf+4uL2llA9q5F6lSGcbb31/TNagX8iZXPTe8ZpMSjLPfNBgaxLmBnqAZUXQ1wymwu5scq34kyZMOOpFiLjLZAxUBGgezJ"
        "hbYOFhm/edj5IZtXvmP0DPeDHIxhQkhYA8YQ9jYucTZ7aytPq1anT3u+bIRqhZtRoXkhKmklcZp2wi6WFXQiQ3QuQfKvh0kEfBio"
        "0LPtAfQTnwfKfPbXDZPiXX5Q6vooSNEa9ma0Uc0eG7XD6cFAWnHL41N3gDDpm+rZfM/25fabn/RAz3fgTtWanTmIPtAjDMyAv0c7"
        "+tVBpeZZhmGNEca9u9aJol4xwBRdscQFGIDPJMIOX40Ww9WebovztrXKEUYEDcO/9054KhPdRIMv4Ag98gdhmnb1rVAxUWxBJnzO"
        "MdPsNqPy4Oh8LY9zwY5c0tn2Q4x6862w59r9cYHsowHLfAXli25/6WwPc8Belkp7FplNyEiSCCN82uhhSDGXaCPqO+E7WQW7ttIr"
        "D0jWQEghdtcJUjJDnPay5nW8PECAKkqtxzOnKvB4nAEGRIJYm/qVGLjgAjfwTcJAJ629sHIBxus6O9kr8TrMasyWQAeCGnrRopSV"
        "TfjzBPZEH0HCuD5nNR3GA9USP3JD+ETtpNM1ERtlM/l1sTmT1Ewf55wcwdgkkwZYRAPyr7fEZj1CzeqX2rrqANrumj7RSSeNtnXq"
        "Veq1rGPgBKcIjNGh7TJhsosLaZTchFsn8FANYn7iWxuPHkJI0nkab8VL7+ZrqpncbYkKpLQ1WsowSPiRWT8yAhIriGmlUSlLsLxM"
        "FNmx+2WqzSq9W81zHEJIUQegCtDRXdxw0s9YCR0P924x/ivZgAizfkuFKduRi8jkMJwjeKjAmc3U6zoXlrf/LWqfODGwys+jyjPY"
        "KgOu1sRBZCSZwMFmWLUUBc0Mu4Wq9syVc1TgUQB3FVaDfNIynZV68vf4BPCISW6r4FIffk1n8lOdB5hcAUGwoADuQo/y/1Vqxfn/"
        "xAWX8C2LbWjdcUXF78Z48fiSR4zTCvz4v/6oUiwYRE1FKLXNix2NnSPD157sUo78PE8N7+qieE92q4zfhbOh/DqMv/gzFqMftG7K"
        "o9ZNBEiqKXdZ6cu5Fu3gb7sRajw2vZRy0sacoDbmDLXtAfB+DTyBweVwkfO8Ityk2gNHwkV0qXTLk5i84Zoepen6BJe6A2D1mExp"
        "O6QBFSOZRSbs7I1GLFWO9gadc/rCwmyJyjtblLQ/fDkjTbWdEL2N8tFVUzP1H77ENLHYwcuz8OVlzCY+zn5XY9f8HSvMJONsBV+r"
        "Y2wX5jDEinFa7N/8DZGSskCfYvW3WFfFFjalrWBTloPRjLG0ClbjwWhfg0633Y76dkUwgA5drdtKaEvUSjFTRB90Xk0FDcWeefiq"
        "ck/Fz1LS0KggrIxQ4WDQ27AK8tlzdOg3uW1nBsJZFC5N4VYqmsEjmMsum56ZlLPAowe7ChXWpkDW0eKOtohluOKEdrY6Ze3O23Gd"
        "aur4M1NgDHdrkakVnwk/QA87KKiYhthszm6ETewiEcgw4M+FDEMJmPIltG29XCGRv7c6bnyQhRHs6pJbOvmGjurgsunbOtVaRqmB"
        "F5HRU4G90EzXNra28FbgTGmvJ9nuikgNQZn0+rSM5720ypcmpvzPZC2gdalfCKoMajTGEYSHUZHilYvFFVoqWkpV28X8+fMrcTzE"
        "BJ1/sxr2ukOcQKUDZ2WKO0JL5Aoo277yzYadJnbXzEStpGZm7hjyMkzdQJHMAkuPBZKNGQFCXZqyW8Sja77CuU0ZfmCAuhvhB3yi"
        "9r5N7ml/A9zQCfkckwMVf065QojNDRS8sGG9oDOTWv+TwqCaXUgUPjOY12IwzACTcPukV7zquBt4a4bhwoV+O1pn54JBoTyZ4zM2"
        "M0SXpVHc2otFOZBt9MhpG6jtWcKAh7RXgYf4QknW4/xs8gMihLeBIqxgepn8CpejjbyGaiz65mwdymu8cg6Fdcp4USA+F87Hzhdh"
        "d5S2wkF0pJ5UClinK7UVP/+5R70GlI0qvdIddvzKmSSJ1ypVpcsuk/SFTlCmEKXEQAkfne8adpOr5Ae3cY1QCnX+FkiJTe/qRJuV"
        "6PTsMof+X7Wf/WLQJA37RFs9eRX2n5+1r3mjqzT5azyYOV6ty9HwzzOQlLJFu3C18gIca+Uk/jNRuRZIbuCUN13vhRlD6zj0GNbx"
        "TGBi8gnUdTRUDIrhsrVfPBtBvpH44ntutUunkD05ZPx7kRu6ylyGP9ylKqTAzJFmi9GokyjtnteYzXmqA3e9qyu8k28Gl/lhckRe"
        "WDKWrhC0v6UCaobRgIvzRKq2pdF8wEmlJJxgnDpw3CmcQYr4Gx2GAPm24W+7YzTZ0IwJ8Dky252kF5BK4EtIj/BFpPT4cle5OVHw"
        "oPYrzHjx+T98OV2DHZmltB/CylIEFRNTE4rNsXgs6eRCszxybfumCT1Nq63R7meSko+bPpKmTkbUaD1k73PCGWvez2DpBCd19uiF"
        "7x3znXy9+Hdy8+pYD09gCRDMrNfpAvX117xT+PR5b0pcg7G1fHuGRvWrro9y3ymUhSdgeZwRZ40+VH2ngli747TqcKusot23YQGr"
        "kPzqV8VVnPprOEDVUi22LGavT7xVy2b1+sTqtTSj11+bMw3wZ1eJ3BquFxWIUhMerh+BG+F2hhdJE6fKrNL+yFJE8Ung25rzmEgS"
        "5NbZsw5n3JGpdl94IWNE2/Qy3SvfNRMW65FkKXG6Jgm+5HVBhjNraGKLG4BInCxXXQaTDFO3S9zYJBhL8hfTfZCu3PBFcUm1ZHyK"
        "lcXhLHOweHM+QlcgLqCcr9FVbUrZMnTEe/3SLyZkPC7qwqE0WHLvQ+rwMdkEt6jszg42r9E+beUDcAuibVlbTAly7GICYwJuSbnh"
        "luZkZEhFP7FkBg6j80V6UreSEGk1IMUDbYnSOqwxdLLGjWOelAfWYncoCZapeiji8mYutyXMXJcfzweUctVCoSK2U5bnv3b5zNvn"
        "sH8Es6pdKDRXJ46Awyp8pOz/Mik83mMmcX1jtvmyygL84ye/makDpp2ZAZxm1TWl+Pj5Sxc4iS9DDhWPO/i1ch3UEXyHFchuUuVr"
        "ZDUIzL7BcH46AI7lvuuUb6xZvtN7nDaCnLbR/dtKAKDH5GXeobp2u6pqTTYdK45/FiOjTP5FpuQq/7EJi/dcL2omup872RQpusp4"
        "aVMtgI9ZCYah6ipvgBjOq5xe8f81uaDtNCKHbp7no5RWU8lI7tPW7ZoJW4591YIIUJi4bP6cnZRWMldKZCEuRRcnp+kuArSPO7BM"
        "lcuSuuiSIf3X7NOFt/Q7vMUHt2s0ANrbVI6TPRXkKMnKdUZzrkqIHfj4DiZqlBSYFKNH5/6Qo/7U4Wt+jBLFIud1n/79hrHgnqfi"
        "dDF1QWZxVPRXnSpfNwfsGUEoeFY4QsOXeqD2z/5Oy6WskmohxA9p7ssqDw8Exgzh9oWUU6hm1O0Bc4ihfCaEDx/6N7Gy1Cy6jTRm"
        "53RVBUffyQpdDXz3GOdx0PK2yoCAKcFVBTU5CJ16mdHbZ003ojOleNyRqdSQcdmgUXx73Kn/miptSyNQ9YQxHg5jF8piBtCl3s5t"
        "gY6B39p3gi8+XjBGo8AIhUspxmMeDQsRaocppZQUKHcnOYUUHgwx3jT7J38exIMnuxJ1oVWxjuNtgdK55GLnfMxBlE9YlajDFDWr"
        "QTtRxBvU8pGwyjRAG69oqIpXpyPwQbz4fVHCJH2vKJW6KYdtHYIo0uSu7SnjAS606qjBSMygmFf0OsBIV7Jf0eM2erzEq0Ntpqty"
        "TeuCFsp6lxrlH4EYMKT41+JSr+hnFp96XrHaiuKXlTCVZKXMClAvT1/MdDRGbWlM3KJPh8luZgvwsbKw02QlmuXOgy7gbD2xncFV"
        "kEkqUS0oynEsCwp0bLhFsY6NtTUOp1SBlPgX21ypkaSDBQbRgDjIpBLhkVF+hgtTcQUXR9t5BTWca3iO8Ffx3+21orLHkkSQVZ/V"
        "OR6/rFVHWnF/pDu9gj4fa1WqlzbHq6GKvSi40jOrqpThvxQ5l1B0Kpbx9tlfMKPrA54drGPKhTtsMtlTXpYM8HBjHhDNeoyXo5Zl"
        "5og8Mka9pV76AtEg3Y672bqVePn3v6KmP3yJN9LcNV3DwVy5b+xwju9p3E8L/N7uKaX0dybFJ4Z0oUxNq5JsPncsxoa2hrgUUmp/"
        "AtvyBQnJ2hHBiSsCWGGaBFIqyqQLTnDRefOrI0r60MkJvp7wwgm8kxjxQveTbjwh8Pfmz55569x70+9NVTUgspoWj3tBjpv1sHjY"
        "Cx31BC7OAl+bBbk0ljrJhl9UQdp1QtaoqOcpj2DsiqmKTRYUfgjAfH4OL9gLJ+mFCfiRdfJ8w9DAwYKuxGFJD6QS4f4nvStzeDGp"
        "B9Tto42Ce+hYFhH8D9FPkSbf/qmo+vDa0SRooxw0eqCcRr9EI6SHMQJ4OyAZuU1uVOTiheimzZgGsYzzsoru3CY6vl3G7pqMclYs"
        "iyjf/CzQClVTd1H7QWOGqT0p4aNFhT3mUGqGKXIFN6e+1zG7EgSCaz8eRvP45TTtwKV4sDrwcUPkGACa2brpOBQUVFdVLFTTuw7s"
        "xORzm+nouo3qTbYTugSn9UcOHOKPG+ajBIvRZ4kXQ7alMuKuFR7n3mAhmu2EO4FjySNmbtGIBx+qTgA0vaqmzVM94hqN0sSuliDV"
        "eT3lIUbS/13RHmTSj/xJ2mrHdCttG6VMQxQsMrBv16aQM66hzFCz8827ugMKJXxI/KaSvkkI/U4Z/ljkz1eK4cE/VslGRM2xzZoP"
        "VU2wJObwM5ZPVKozt3yKyezDuUmyKYbQtXqsVmXHWQHG4NyW2vC6dxJ3y/OZ4RL+TZLm3aOsRNus29ojtYiJafAlpOx7LrcKRFLY"
        "Q6dmlcVVVnXGS3ebUefhXQGuK0pKDkjnTaFavUjxVzgxvZutXvnSaLclyq4r7iY6k5apS6BygTww+WTxeAREm07lUq8AvtSsuHSz"
        "SpjGK/ErwaQ8D95PiYHE3OJN9L5tr/YiSj7P9Qn6rQttpwJBv5WvQKD6ivuSrxh3YZOT+I/EnCYvUqAm/hB025gMHj9iLmL5VfLB"
        "qwZkYkMZ0uj8Lr/+yhlv7YcvO+ZgAnTkeGUDyIUVv24kANi2G2UFzLY8qSLBVTMUQGx7vtkfwtn6lm5K3fYa8NfdKMVTHLkCk1Us"
        "e4CuEKmSUG/UzERhS23/CVW4ALd77kgFD9SO5esaqJm7hQ2wjZ6GmpeaDjx8u9tven/z3tsX3kFD71Vucc2qPECi/B/wdhdeEz6K"
        "pi5Oess4AIn6ebzGVajfQ+uO5BMsOvu8RiPOU4VsSnX9l+1m8U6O2UW6500jFrhl6/FSc+0Gs2v/0xT7y19UK9GopDhERFAlr6k9"
        "naDaJOhdSa14L2p/Jkm6N7ngXDnq2XSQTDKX3b5g2InQTXTOU8ZHKcPLXnw3gIh9NYWnCNsThUmrM5lE7SjtLvUnpmbq8GUQJ8N0"
        "st6YYH/jlTbcmxtaebOl4+m3MRpXrinrpJEm2ekanHTEJnWhna4B5+efPXNpHk/gPSkvX7VrAAumNv5zFiJHxbmd2u4RTrQcGdS0"
        "3x7Reb4lAd4jlUrV1hc/ck6W/OBqWgvurFlXcxXzIZJV0Vj6tNQ9zn6CJkVtTRVMRqlO76tir+NW/ZDS4t7nbgj9VecUjuTasJlC"
        "yQ2Jh9WMiuEaFG3hMgOsw/2A4dTWl9mHFgikMmo56U3XGaMDA3VP5QGgLXlcUFPQUe+KAs/26Ae6/jtH3f6EAhFRH27tgK0/xHt1"
        "j8mJmGJtv1IMxShC5m8Azvdv1Oh3G9Gg4oWqFSB7KdUIzpMjL0625i1SFFU/eq3vq/plls4FuWFSu8Cg68akS983Mt/ZxHtFf2cT"
        "8HmlaBms67xTriaku4LRHSQfAeUl8ehVIK5ZOc3zSJ5IA/IDfBem7MObUgpn0dJBBYNVqxdow9ZNaTFYF6UxSAfqfeD7pe9WEg+I"
        "LJqur8ieWrLxpukpP23eq5rskfxdk7+dqq5BYxlMbXK8jrXiF6Mk+yIRRUpch7XeBZtos2oOUpsqU8wOsbxF0oIDy/6TP/PpI5/J"
        "L6lrqXz6biN/rAJUPhILAbzXwlIBQfr/V/f1zW1d553/61NcYdzOvREEUYqTpoBtrixTtRpZ0oryarMq1wSBSxEhCEAASErDxY4l"
        "Ny8dO/U409l0vNtk02bbPzKdZRQxpiSKmnG/gPQV8kn2eT3nOedegJTt/rGZJCLuy7nn5TnPeV5/z2ZPRVSZS8SgxWUCfR0J7Ooq"
        "OQjJ7Yld+dTzPIrTB3kG7Rn4aO0N37e3shOaldfLLzRba3kg2EnNTmfdxZzIcT1k5485WXi17myudGI8YIbhk3Mnfk/hxxZ64+E9"
        "rIXk45ddH2przRGXSVKrBeW7hANPpUQFSYn+VT3EQaKlTslbPEfpWI5mTx3+zdv0Jq26n5OLGLxD3YQjNOh3bVX42C+DUUfeDZJW"
        "2UV9WmEsfFxM0kpSxFXKinNHOP+WhkCm8SzRob6HzIoHQ6bjFm9umh/DsAxD6rQN8GcxCYgZR2sm1ziSZ7SmswsHs4vdudSD50ZU"
        "8KtxwvS2P9xg4zL1GX4x+zTp1m0qscT9uHH1ysIH185fP//eYsgEu80VMi1JqB5sxeY4X+jm+CutUOo/JgKMBs3ejOfwNj7W6Q1m"
        "PNXBoeBjsz65ogEm8O2a1sxu8198g4tR1zDd7TasVW9glLQhFYcH6R1F9jZaOEmSp7+baCQbo3zaruG/rmQNNAH6GfXOBRehqI3L"
        "tpPcalNoXD05hc+RDd+9iePGNc5BuqWOVBBeZsWMQG62a4KigG94hO0NvQ935apfc/kwmVSp8ZUqrOlEoZhph/2rd+uSv/wxqsGx"
        "8EBywa4UpaFi1p7pKh9SLluEHC4vYd1ATg0yxt9JCcYDBtfmZtCvXGYpfPzlU1eCCit7kO2tzq45ikhxEorDcEd3pTP9efavvY5L"
        "B/i4AwkPoL4UpsSoCTjfXEZVsFq1rOqbvrAqJt/qn/UEs3tXyfpKf0gJuVp/Kx92mxi4SSUO63KX1hP5yRTJLhDapHSBlBBiMGF/"
        "/qkh6atOO33x94R0bY21RDjiGXzGDscgHMnPFY3oBg2IAtXWOz2es5NTZsIcMZfaqX3oEmqL8D4mO8t1+AUTdQLzfqWFNKut3J6x"
        "EvIifuSGTjPP829I4zjgnKfCpCsZSkhLKcUXS31hU38f7gOUqQNphgG6lEqP+ohf2lLHMjGggvIuBJtqeD3+5nRTl71ystN25xce"
        "csUs1jFJ4sGpbZq7AtpwIWB/GUfz2g72IVoQz4UqDJ8TUEMPGpskX36RuOuw0Hx1mU3d8tXzFG3uBhF9yDx4Fc6aGsglWCgKRwHM"
        "O0YaWa+GTJMwR+TggOGgeSr1nJbEKc/doclb60sNutLujLBAAn7nJH0oWYnn5bUdfHwCw6tt9jpjGJPNllnDE6nthTRzEqNraJwP"
        "01RkKGX46GNr19r5ql2Txc2NwpJQj2gFkLps1NQhroR8u9bNe7cp3VovbIAIKx/F1eKzCXbp5f424iZg2YVJgsPiDpmhZbUf9jug"
        "scFJlzmUu2mczYOOELfmcI2g3gsGKnXaiGcienohGAbb8uEuccVprVpuWVUo8vGIgb5HXpyGHz4s3SmfSAOFMgphHQfYNCT2F7Qa"
        "PFOLpoaSmB61l/whMnsVzO7G9KXOIPVqBd2nq3rIZExk2F9SUUzxXhtlFs7ijMnnurghdAwaZT4C1QZNMg/isErORl4dYw8u9njO"
        "XvU/ZAuaeSaemARp3MQm+7P55FRWaNSn7WFnnIf6U5WdaaF2A9oTXOuLEPhq+hVpV563uwaETG912kuuvzCKk4YBFgoW4os31jY3"
        "Vkai5vGPstxulli4FisKN7ZdciZudrrtxXVEPsiorq6jdamxvU/r+7fkmopSvMW/+wW5osh0V5bojZaYoI9zlGPk+X4hy+jo1UQR"
        "LDoljnnW4dqOGCLFH1R4Lo2YN66zDjBTellHL0ysc93Fc4aYTUgXd4ks6lNJDe6Ps1lUw4UnirI9wk3Gx6qKNxJHYsQMwacsns9U"
        "6hc+YwkhJk4cFrB7t250DMOy0e0SxakPKljZiS25a3idAitLFl8bkRN7ddjfWJBTu+QYNccZn1hVPj6XCNM3EJEwPZwAQkJg1M0O"
        "T/iASEhKtMWv9sb927e7ZqQRyoNtpJoUP+sqAs+hiouNr4x71zd7JeNPh5s9UEhvowhNJY/RUoiJZYS45Jjf5qANqvPbm2P40sgj"
        "o7hmjfAyGPZXsEHMt027nR7BGacClIIVMnFaXcomtHANXsint4FNzNea3c5W3oi+GsoofiSVF78mon1Ok0A/KASkEjdAeCxX+Bg2"
        "r9Nrg2Fnozm8p+8Aizvio6Sx0YCxB79y4ZHqHojjzXcljFRcPFEo+pdPXdG5aO6keRYBHlF5PYw4CIrCPg2/4GYAW6U5IWQHOYip"
        "Ul9cx5nkLX/4MW3suPFqTn4stzixgH9GdOPr2P4D95sFk+d2MGTMVfWxXByrlyjoYZ3GUD4TgmbwFTcAzbyP+2ilIJFzLjM0ANvG"
        "Wwz3ddnDBQgUx7TOhkXC1AqiUlLDynNRNsIzh54UFQ+MJszAa1DFtcuCQapptFwE4MUBR2k8ESNGoUgVFSS033lEIU8cNHzggrq/"
        "kHS5pyJPPonSWrjkI6JAHYYxv8PWDa15aQqyUx0wrcp+a25pnrUErvnqJHgL2DxSReOt5PXvSQxUbQR8LUfj6Ot/lk3++OE/Y6zT"
        "iE6RsMClq7qkTKzFF6ZjOy3boo9cxNPPMigwcApCBzzUEIdcud8SdvXi57YWaNVgC8QWphCoxKjzLz+uVQxGeuiDKxoM0tAUwA7v"
        "aJ+zizvyJBzXNFfFA/+5iPJPig9Qdsh+BBZd5i+Mtius0tXNMejLIZ56ayhh05HRjLxGJF1zoVoBYUGCiWG3+GBl0K1qchLeU3Sh"
        "aI9yHptKPyR/VgNZ9GGkO7j9LOhY3kQCH/Hnzn/p9zcCA4q/S7LStWG+Ze/DmOQ2ZtluDMb3grdxyHhImiEzRcd2GtMOMrTotr8L"
        "XVwctsJXuWmeJqlUGxfF9SVJmXH8nij9oaDQB2hDpbWP+Mvn4UOhIMDXBR7AWkj8eMNKau6wLrUs6fm5LClEqqjilmb9tmhKkutG"
        "5l0Oz2VpLqCgEh6xLJBwiSsPCZuq4kXhYQsp1J8/SJtTUGsUkayh+AABMBerfQvtDkiNi2M42lLr6Rl0N4dNOht6VRCcQSNYzbfR"
        "ddG7F2lDTXRDJn9CGNIr7u85w4ebAnWPeh1pemcR9wcdonW499abnNbcxBzo10kKXMHqNOco1Bt499nXEWwSPg+P4/eZWUuI02y2"
        "Uo8QpojNxM/5U9ZmfO8mUuXgOUbLczQGJjIeOiqFvzQ4w9dk1rKHcshj9EqxXwdBllvI1cJVNvNs0fzwpo1OaFJwwi2MeaobfoeE"
        "WA/NoROyFYjOsnj1/esXFrzZjwOSTsK5CeSA6D5HPapPEk4DYv8Nc4JzurAGgwACS2N1dITqaLPbDX1+M91vJHCRy29z1nOjjSaV"
        "j6BmV1ALOj8GBQ1eBz4+7HfRCVcZNtud/rSHmsNO87TohPDwIgHhpaOaaPR8omTuZQOcEj0D1DpHYJj6KLpZMWWSDAf4sE9r0BnE"
        "VD7LudjaB0OOWFOFCO4LjG2qBEkD3FjB+qDFcostnXR8qRLWH7cVSI1gpbEh9ILIrrtUBWSPdIU//uLTWKatNMzXrRJlvh20O2hu"
        "jhhRtt+Tlyd2eOKG8cEGfazLoL4ZxpIY9Ac31/IhWuDKJrBfY1iQbfjeNglckan65cclE8sx+2pr4bWukbu+bI1Kp6IwCTRG+6Vi"
        "SyyxkhmIRVm0gjNrTsMbQNxqVamYv1/sBr+AJVYy9nEgXYqvd0QnFm0wR91FAwgiIC3SBBCd6ZOw6aUZX5TXMqljge2oRZirgD8l"
        "puwyrYqSwIsDF4GKApbn03tT+HSQtrIToNKcDeBn9BfD2Jw+a9BqTp8NUGkYVtma98rRdNRkSCgqwE+DuYFTe3hPwaXOd7vK7uq9"
        "/jitKzvIKtkS25RWaLosQwm+QU6q0S3xJwBvuroq3uMMa6fB//AOE0wGx7T/tSRorX6NvQNuSnfT5VvYjdOd9psV9MJNKkvL2byH"
        "3fNlkSN4yEKVuWN6Nmtw3nufQRRCQDHLsWF+r1FI8Q+S2xUF0clZmjPucHVib8K3Eolq3JW68vzEUwpg/Ei0JPu9QNwrBE0WcB7U"
        "zvOE05vVITNTDYpWzYgM/fWi29LZh/yZPupj8WE90eV5+AeVJD2fHMn31y3Nq5qV8JlWYoGEJyoc+TXVi6CI7avjZH6eY9q0h/gP"
        "G7oXsWmTDyjNhEbwTH/nERlPYj8Hc5yCc7wsWAWTMI/wls8eGot0OJT3OwqxhUrSq5NmWeku/9Z0wm1MDdGYkkP38lOMJLjPT0ue"
        "gAHqiLruRiTWRVfMO9WBYCz1p2hwhP+XWF+CoTh0UZCflYyoWsiL57UgRyTZRLjKIOU1OMpAEzCqNSl70VenRINkCcXCvYO3nNEu"
        "TNdzMK19MjMwNWZ6ZlOjat5jEhvd67XosBMD4Wqety9Dd9LKRt7uNCvRReDyndV7fNVaMxolbssTxiRqcWMKOmUY/8HB2h9xlPxD"
        "0UWzgJWGCYz3A1wAnuV4WZHXil0RvsXB9FF4I8+Yljzwrm4xlwY1DPqDkSrdNfxhgpxNHnnisyeTEiYhfqsdGaJPqZedXkbjUdhR"
        "SWxwwwXUkzmT9/5eoL65IjYmHW9Pak+ZPtdkmNEAxTXO4XkEeD3TLFxmMHDUVwLFbcBCGp7pBCjBBiKKkIep0lbCWZEY7yCKLCPR"
        "PBIAZIFfCZNjEAyjmArgP1ZC5SVG9fLtQUUB2SaflZnWp+yMgDsadqEMR1GQYtsm8z0mKtwtxrJrC6CiFRzz+B/6DZIEutHLj8q2"
        "hTASc1JvN90WcMG6U6ncx/PeGCJaTApvGzlwQDDH2OL8vKe/6ftA8rl8VkxE39EOOAx2TXUW+RMSY3+Qmb3NO8Btc4bigO4TZfSC"
        "lMqCKEWzbTJ2QuuisboUiJyjXChy5KFDRDysa+AILVspvX4NBl5C2oXjIXSKFQzMqaM0zh3NeP32mVdPc3uFB6ggOHE8OyIUPVDi"
        "UW+VeH2cKVuNt4H3iCDLyizZyDbihSLERXYw+vO+oRlYoaOR140wI6BrE66TYDb4VQPs3cQJTDzqtmUD7oQJ3s1sLh3Psi1PE39H"
        "2SZjFje3MXtWnrm+2eOAq9VOr9ntEqZxaS9JA2aG9LmFv4pt4Rob/BnNWSqzfv7C9zGHFRPVHdhI6MKNMtD2FACL1q8apI0/tYb3"
        "h+6Ml3XENLNHWgeXwqfNUYD73mWdcUA0JzF/Joh/BzZz7FDdfgL2ZkJ0YZJugi7a33amhAJGC8J+nOOcnvna8O7blPZDKMXnNOka"
        "7l3stAWtn4VNWtZL7QhkrIQnoJz7kIxmzziX9YDgIxADkLaG1J7TLH2EBxN2/mFJFJzzte4LKhQJRFKUUvJFT0yhVKIhItQ77zXR"
        "cHjH4WucAkX7joXkwdTN8YWxGOtxDrrN0XgRdBh4+vTZ/M+rdIFnBQ0VKNbebA4DHHxNYwwxTy2Y3N4UaLxU0h/3KHnxGYEf/JTq"
        "AjxR7ZtpYTfzGaIO7svg2hFQ3y7Ln6bwAM2UBeYQiDiY0brvODzEh9LudBzHMAX1ma9ioKv4gPSdZw5HzyDu7Nnyz+KQFuyGJ4mr"
        "kICHm+TuwxEkqzHM23071Xit2WrxoX2+1UJz5Pg6gQwM8iGmViDada3X37Z2ISCMG8U0LiXt02/h1qXyeZLwKQ7z3TKIYcSu4Nju"
        "/FyenfBgshrLQBqN6jaq2uwUz1oCFCaOsRcEIVANj0IUhZwvFHnwVO12uOS6Jsrc/alj9VtWIHwxKoyM4TAeY7wGdX7cHG+O0opk"
        "amBOH9DlF95OOAOuEU2g27Az1PAvX0qZvw9zWIoe1UEihZGvUuJ4iligCLrd7407vc1cNT8LSguL2+m3qYTn3FxUVwg39epgpNs6"
        "QNbtEUcsJQ0pFdZHoCAiobe4dQqsodxtc7OKVEfM8wb0NKTAhlIgPE4xNaqnfx7jThGdHwjWNOfYfqI++RncIzj2aSEI2pXhl+Pk"
        "+caMPcwlRhGO8rnAltzXSpKPqMACQjjSUbnrScXpO0jYuB/98tlce11FmJtapw0b4lTJvMNs0iTFS42z9Q9IxCgL/w3+8WMBy9IQ"
        "aVjguhn3oeM6h1zClYKnBCw19clNQRa5nVaTGPNIWa2I2wxD7SFDI1pxB8QbSpWnk7NT5sQ9EL2bZaVzcBlEWXhm3FqrcwcMJzIY"
        "uQ/VdbQniDmaQ38QR074tO7I/IDHMOe/K87TfoDE46iVItYFWeaxi1c6EW9v4if4F0shqZNHcLtnfqz0IpIIvTWDREzdPOGrLuKO"
        "aokIX12Bf9YbxigF3SBAWCBW/+Okw0rq96730Qvf9o8KMzBqvUiY8dnjYsfnprMUgQ7MCa88wIkMWhge1cJOUgRVqWPi9nsjCmvm"
        "Wbep+CzjmORxxzo5eVvOv/c7vfH3gDyb91L8Qtits7N5pbTk473i/HB/zPmKRy5ZY18ADwIGNmOL2kNEpa5MrDe6i1/biTt1Bnj4"
        "udez2rh/sXMXuVI2QUb8mfbhzms7dybHAtTAxqMBFlqf09YNZPdzEvaBxy+7g9AIjar7yKybXcFcoEy+9BKmB8q4Q9nlJtyeWLma"
        "KemEPiDzG8iJjVCbPw5GhYcNomALNsaTxOJNEtiLKWgmziL9xPb7CWWK8Gi43PZzqXf9zKgAbDUndCHhvV5+jxb7jWSu9j3QmuJl"
        "mjeFfcYYKAD/X7uT1EkhgE2FtdgxtvqO50eI/3snBKM0sNMKKnskFKtDM/a5TyFaSIiFjkkSSuQRRGqEr0pDFAhWQmgYZWUYqmVv"
        "KSyrvBZzY0ksJw2HFcBqgMPBOBumdyHghukBFtjrjQV6GT8tH1CtMpW/aPb/NJm7uwr/sZ0YEQyzoGWcOqXIzHWuVCFoHnhXu4C4"
        "dThsQWUmO4QDaNYnGhbwGT7RiBCjw/IHTXLHu/PsfGs9XcUpOTfnix8+YnP9A+ujZJWWbLt/kLhgEiUeU40/sXnTRpOc7YOCyYi2"
        "MExhm44MpUVC3KwzwFehiva+bolqkhIyPT9ihIVZlug0AF0llGXmkiVIzvuEUYyt303eeCMZZXbd7up0My5hGVKohOsItAu0wM8r"
        "Du7xX77nX5bUeTYjwSZeISCxU3o80iK6+eRldNMVw53QZxeuXPgARaaq7x1BbDpvFBfJwoCKHa2cGZDBLtbOzGsC+jZZzpwYwaFG"
        "sdAnB++3px+8QI8MRJWOxgbsTJEi/ZQB+X1w9ftenQu3i9sWb/qNQQoq7K+33vQ7hC7pJnZik0VA99vKAK3rOw1X29tEFK2Ks1st"
        "KaQXe3aFHX9n4cLVdxY+WLh+/ep1VsDMpMXZmHxcZo673CBfOC3veM6BMKjVZlUDwYxlZzxnWL0xtwY2lr3CHq9KtRCGHd4Xmwf7"
        "eOUAwxP5gXD1/ub4QgHsdaGnwWfmfJcnPV4rgyUxuIgB3/Yo25k/unDuT51izYtFTtwCYyx2BuOkyyAo0rWzeG3ort3EiyRUNrSl"
        "Nj33bXzurP8E1aPlVkEYRYWHXxgQ2K4cE9+SvaQ9ERm4NdaAJYmUp2gTBjoGrc4WkvDBSE4TFfNhoayIEzeeqNNJbBMPBerwQE/t"
        "SoUQnJ2ZFj/SzlFw/mBzxPILcu7U19uAA8rbcsUqC51avHYpE1HKFL01lqOHCSX4DTnPL0nfX3ybwI1CLE423XPaB3y4wecG4dn5"
        "CARjVX5EA/sD25QNNqpIWAdkNGAn0zM08TgjssUyE1bvCjXJd6blOyV//PHPyR2nuJBu0IQMGsXS9sdjEMhyOCnJSNIeo7Vk/SLC"
        "jMJEv0f/bF0mrgvKrcE3Uuollc75HSWeuWJwkNcxJtVz+DOO7kUiJ8mjLc/Qn2eoG9sMzOkUTr1KYX+R3UjNi2P1mEmnQc8BKfM7"
        "GeUML1MI3CFXS/CWvLqp1pJoygaRD5VShjkIVQaqe/PM4MfxhBNrsarJfwcdpMTiRS1moRqyisx3OTlFe3ZZFACVRY4juaahMhBh"
        "lmcuM+bDoOKOd2Md8oPLDVsnj9YCJ/C7ZfPnqKpedMAYbwDOgllYXfusOKfpazvrKwXdr+rnRVpSMmpj5VSZ4HLN7szL+woOeMA6"
        "EO69ovayF+suCLdiiz3ssbL0VIXB6WsRziDRrZ1BpzsD36jj3MCeKqGuw6iGqpNZiX0474ItM7Q3nVhjphRxnTKO42nRW7M9M3Np"
        "bcx7jfkN5usBxyZ+BdZU10XDXXjt0pW/yMLZZL6EEs9c7c9h7bep7jrPK+vN5Ivf00LopsOYQ219jfAR2DVvwpxhI5P4O2IFJRrD"
        "5RMGUikGZj4X9KOPKTKTePsBJ+xNdeFILn5kXsaN9RNSN0JLs/jPKq6HPN5fvfi8Tp+Cmz+lU/h3iewPESPK9tpZIYkq2xblBRQw"
        "Zj0dcrtlk7ayTMHtT3gLOb0Fxejx5K96yyZZhu3tPll6h6ROgjOn/czA5rBd6A9kFvQHj4X+hF7qvzfpD1wieWhV3hswTPodudwa"
        "cyVsxoA1SD3kIOCjTh0DNl2ntT5SNXIMkut5yqdshDGj+JBL9WjSoJo1lPdH5IYpiPb+9RluDQGlPoeGzP561DwJy4glyN8RDxic"
        "JBT37LowxsoH+CimykePRqkmTUo1gYFk/IbAVYcvxTA9qyCoEzQPT5vxw8BWIUU7aGzV5uDwBqaxiRXIcfD22D+3skl6ZeptzU42"
        "yKJHm1uYgJze5dBc+Ncj59xFdMX2ZgsDd6sJV3YCBTPZQsQ+aMY/WxfET5FXbJEU3RVVKWbqc3BZQYXFhsaHIqeowKwFQrm6BuVS"
        "EtwrZm6BhEnqkzHKgAQ1rK35q0ZLkJh8ZOz4ja3bKcxduOCwViwSvz+ikxBWIHiVBaE3dfa/Ja3xo94oopBXJBEzw65GmCFWrI3R"
        "eUPJiQTe1EvqbyaBhI7S+IlptsTiaewKVJV5xurO7iHSCYdxGlH/Dmt++4hcjNzMnRU+KMNZRhtTWjN+37gsOYULUVjNuEtpN+Nu"
        "jSObUpWkkaCNIB0IuiCheBupM306lwBZPzMLT0UWwiv9ca6kNayNMHWSD9fSYlK2ss1rO8PZxpoKlcohWDBMvz5LJpvaCJG/BD6K"
        "cx6Q9OO8UBEarOrNcsZh4uXAsd314XFD5Q2+ipynAov/BsxIFT0GZCCeyL/JGxxXgtOVkvr42g5egPtobIbJZGuzf6xaQqLJH//m"
        "N/QCNMxzMsnk36oTeKdoO0XvBr+Z6QCG8lXvJhlKIjzwiIkpV5L8B7pH1UqGtXsTFyDl5XntFebeCtFM3OeSyl/1KirnoSSHc4T0"
        "WlwRqYZ4KCLvIT/q+Odpz9AnVbvzOB4S4XtxUYmt01IGS/gnJoMfZtU7H1GEcHKoFUCfsF6B3BDjOEpUCZagywJAYrEao8mqljvF"
        "YrSXmSwHdAODHzA05bIlo/ODeBVdW8eWuQkIoL3r1M1Ra9hZyVMudBZO12zJcP14ImHJYwiFoLjz/tmbhYeN0uZtUEzYUzDXHF3J"
        "025nVWNT3m4S6pSlo9G9MEUIlxa8mD9z5VJisH79cfpB+ivbKheuX6CbrWFrYTjsD0ew+UhUWO/0JM1ou7PaqbjJMCFkMAHvv3ON"
        "Xt9sDy73R24SEI+9OcBew2eHef4u/prGDmWHc76ahgV5eJ1ljYSsF3e8GCM4Xx+7rUH02GY0Ad6rRdzJuKsmJe9Xk0p/vZKV1Sny"
        "YbJRUaJfR8WALBa+DblSgKkfghSIGRyUNUBGWHhJ7l3DaEE4pYaJ6O67HAbnqnJquqQNeA5Dvmq2YrGP4jcVCajXtqBuwokNJEvX"
        "1ZdIxTQDpMWo+I/b6EGosRLKJ2qKYGcHB5aTAir1lVwJJ1G6Uzq5njB9utx9rRQPf2JD1PX9REKInnDld1OmodgNqj3ga3246HCd"
        "AN649yUJRrvy15Ji9TTqpxbvMwlaJZ+EJfgXPzX7imhIfjiKhXmswbY0HhNsw0QhJ4trOy60ROZcj2X/uEEyLX3+vqApsoia4pPv"
        "XL967drCO868Fu1mEWYFPd5XnHKFHAqBPRK1dIJruB0WIywOLBc7gNn4rEgdOI3Xz9/8zne/QxWmOGvAhv5zBaY9JfApDsZQ+KfZ"
        "0G1RFO9kUtwmq+V3B6AL5W1YMZu2oJFRH1K+1X5Ub/WExJ8EWQgIOpFqYsMXNsnEuus1GG7Pm3t+7aPvNRFaqfXLp1lpZgPXJHb8"
        "wxUdpisXXPXyajAm+RVULaYXNBybGh0M85HP3QigM2MO5TvBJpPgHc4CNxWbxTpXiBd8pKXGXVggMTkvzEod+RMnnFe8JDRUt6WB"
        "VCpFNHpEICPPKc0Xkxqf0m2sFr378q9fPsimp0bYHf9QC97awlYv9rQiGU4JQkF5MxJFiM0nt2yEhTmIluDUutXujAZUMBH/XVtS"
        "WG/lIwTAbjI1wqwDSTTYO2aiweOvl2aA7cxMM5iaUfBMkNrMTH3NnAKFj6EgYmAr5gBl1hQczjD0uobIEMSaEep9ZUAjw8W9vYQu"
        "Y7TBYWRbPeHsgHR4e6XpCn25WlAmDi61wXRUFQVfcXVR9M2sRgFzVWjfhxrVZWZ4BmwI0nxy7nWSCM+9jq9sN9dzfdikJOItmqS/"
        "o3NE0IGZt6sxdDc4hCRON8jM/4QDZ+9zsBcdQBq8SZ4CXOJAeKEiejTJn7kK0ZGlhuz5RIY0zYlMJ8rL6aA5HIfZpS2qE8HDM4Hw"
        "Lg7e4EaShqzhBY7tmYBPaAuTirVEmUtMlViJUstnNRn2Kb6nPBw1OLlNRKNyyMzxypmBqeMgLhU/iI7L2f3lwCpl5iYnVWKi3N9T"
        "o6KmRSS53fjdOQTaA2LjoNZuc/we7cE5BEL9JiKWTJiNm6djxdoMxzUXcEO/tuXfNfkXNp38RdYF+ZvqY8tfXzP2xq+JtOLKoVIX"
        "cW65tEY1AiekgyKopOcI5vud1nqmc/F9xm9xMcPUulSaAy101O9uuWz2klp8gizuCwceWV3zqxcUPFYVRTH59nu5gayMilFShSHH"
        "xa4bqaR0ShhrNErH5rfwO43S6o1458jyjccrPOgKNipkvdS0nZpbWQ/VRMRDqJbkW4byiI9zjlIvXWZOEVO9hsWSHnEBFs2lMuUd"
        "P6p7AdWWwTIIKfs23DSx2zvTunhRsVpb2K4gfBwkfKQwrIsFB6CSvVH2EgPBwCzF2UqZwnxIRWAOdNzlQEfbjRrHq/zKKbWSS/ic"
        "ZZtHLCX4OB9XEyxl17VXW/fRTR+rrZLlwSIupZCUBJyLaiu4NqgLiaVYlV3GAnvE8bphgAZHMvEgpFzivqvmGIaDczV5U77y9xT5"
        "+anWvGkE0o41Dx5GST8munPfUCqH0+8SQ98LCnjTCe40gjjfVwBzXTmAH3EUi8/f9JnOkq8vWNzXz19ZvHTj0tUri1ni7S1T6g2E"
        "kdGc+pTGzvCqKUgksRJctXg3q8/OknouitszkqAltonUZtJUd798WtWaC7us5kUlEUW/s7WipUQlNGQb2Q3sQ6H+zcV47ssKfVJT"
        "yt41qd/BNFfDjKQCAStqU5w0n6RkC6yMh83eqIMnViVz9ayjScKGqYi5Fb+9wuQ3kQQfSK5z0XRiVNsbwwBEYGcMgjLCtdeTq6ur"
        "DMzDZdeqybhfdhE49WZv3OlO4jPXgC3QiRR97kSQQ1OkxNoqzEua3qWD667CLCnS6o1hkCXIRfYYtBWRHCizSFfWATDNhEkoQZMu"
        "4gkFSy4SO/MB9DHos9KhZQwoGTmwpcl/k99UJ0l/jddy9KxPlml4yyFgKj/moVLtb/disWTCKkfIo2wQrVfqJkUVZH/BOJqxAQwZ"
        "IFfe3XFaOddGoFgX1GqMqq5Cpkmpeqc5NnEMft13EqUuJqav1kFDc3X83ilotdbeHErd+5gIzyNqUcoFA5tBhVMHIXJj6GhoZGeT"
        "QRRpMnw6x03KX+OrJl/jXSdHmh3lsBNKc1Fog4sJYT+mLUnccY4LJaw4LAH09rPVQG5KKeoDKIsCG+Bfmp3M7ZN1yo/VFC9jg5UT"
        "e5fKblkWa0DVif0ULLmeC3nRMNjpco1t30QJCpXKl6rcMGMQNYx4r1g9Ql0tAgQd9wvESSgUrSNIVC13tVFzS4u3sC5EkwTvpvpI"
        "VZa4Sp+D7mlpSFjLovoSHrgEe4wtCrBxUZuJ6WRiOwe8HVFrzOYx09aDEYuY3Mo7XY0pTel76KwB4vw2qItoh2wOQaK+tSRzSzJC"
        "laZ2o48bpA7NyS4a1eiPKktWYVs2dgqa6mAwlj2tYEJ440UYDgYzJVS6PNJIUOzI4oyE0o1m2lFM7xSIAGAKrKtg4Ncw3zo/Zmtr"
        "EthO8+1F+WVWn+v/cup/ALelVHcLV35JmQXDzweZ8V6G0NTWm2EK2M3wRsQ2XJpHYGsu4Y2mpLF7nA3Rvu1oY1SpjnO3ez1vgkKP"
        "sNe9cfeeR/vyjVk8oSDx5KRmjrj0BXjsZsOkMCRYrdkzOWfftHj7Mwp1FMpcewQlUzXBoio8ZJTByDAs6Sp2ZQakEqu53aNDOQFK"
        "DgaxOrr5cOGf+Grtpl9E+v2uLh39gv8hSQSLI7VZ0UhWYkyLbGgnA2CcsAkDdMVcYL7Gu1cfY5tQIGvWTcXNSDougO2b9HMXLGv0"
        "kqpxbXp9sSQFvaCpmMxzn4se56A7Te2RJNpIAmVT0r6RS9sNMstw6In2+JZDt4uOay8Mt3yQte4pT4x941m9lGEWdj92hBf4PbbJ"
        "4VnODK0RTcM1D6JBdAgc+2J/6MDN/HeIMyJiPAZl0o9TyTVjKAXJcjDIKV+IDpbVbr+Pgab46TFZyM7A8/EoHZdtup4xmXL3L+db"
        "BHRKXes222j26eI1S7gPY9qNtGCtCH0oEdAPAnA1Q+ehS5KMDUFlWYN7SQqhMRFo5iT145mCHPnoon3cG+G2zimE0lEpbmY21Zp0"
        "5e/CQWSMuGeSc5lPf7XF60JhmdLb4JxrcxlLWCme1Eg4Ya6Ft7Ez7k1TJDt+NqgzKMbKInirscuo5ePlp7gAto4vcRhXrBbV4U+l"
        "kftitHrm1F6Dj4krVKj4aCknlNX94CLEteNaNzS03sVfeGDU/UCuimMPgiVaHYb81yEBxIl+kcA5NduPRlNy6tUDQFvFbN01CHOh"
        "NdIwkuhoiTNHCwhvFrLn2xFgT0nZloJdYYb5JgKRtCmYXocxfLQMvujfBcLoG4Axstzva6OUmMXhF5wDjSTjAN3RhhS0ODdXZa0Z"
        "c2ADUbzaWZ8K+ugqe8e4j0F/b7rR+Xj1d/01oXIzd8RpjKAWcuZC2EZgZonrmWr1EI8cZ7smk/YmT5uXzvKxlQ7kdB5RfazEW5QQ"
        "fMUXORSmg0CljAki8VUORb8M/TYYWsMp74FxW9y+Rn92DOc4sDQGmsb5SGmcg83RmmP6qAUQV4LDpZkyOyL5lJDw0QRTFWCaqz3U"
        "BmQ2KFkmQNYrVRHoexrTE1LzsIbOvlFm/Ysc/j7CxGYv4oymSlpzjWiTrQ5V5g2aRckkbFSyQVeH8nht1aaxG6F+WEMnfvJGcqm3"
        "2ul1xvcyOW/d6Q0/q+ZkhqOI3zFeWB9mVw2w90yMl8ArhTpJMJzjiXRuRKDmzsRBIxmA9WCRTozsx8IcjPoayCkqBmJJITxpr7mN"
        "eujqSyGR8lDU9QL3GhxFxFURp3hRCh4UShtD75KhdZ7xYI5ZUiXYqAK5c1awX1syWCAQF4gIjVI1KCkgclhPuA5JQC+9FSyNrVtZ"
        "JJM+pLWWXPGAUhlLDAYW0lPzLt6x9OSFaUnjE9tFKB0esdRTQe/CHRnKBi6WQ+T/60V8PBdKUdSRymwoQnUeOK+E5uWLcsZ6hzzO"
        "0univOCrBjjW2w9jh5egEbiswkXfT5daKOwnyi7ciJIMiZvwHdG+OPeQVSN5FnMUvz0XJRDaaZQswmPkDxLFEnTqT2zomQb0+Jpv"
        "zlLRSMh1yf6jGLDA52DtumC/A46/4k0qWbtc+uWLIBLNQXS289b7IyXD8sxAXgviTf2VUT7cwvGEOYLVKA2tGqRCmpCdmRmS0hnU"
        "gIPWQntwnHrHeNnYO5xqFCCpHrZPe+NWz5TlGQq0mtuyQYKWU8nnLQRBcEfzBunzzTbI3EB8npjss47cmnqOKXU15RircncmxrNy"
        "OVSmyVYrmYZC4jaTCugYnx/BN9sIOtfjX3Q6+za5QxddQ9EwqWu+1Xi4r5p4CYIHF+RpAq9fmZp4OTudzCsX9eT41QWrzv1sihKS"
        "B02N9FV9y5tuueBoZLUNEmtsEgllqsdhIaSIvrYTJYeceXk/iP9/bWeDkk8mJfH6eI8nfRKE2ON1KsM5KYmsx5sg9o6hSQMlEbAa"
        "DgqHJ3u3xCaKkEl8dWniEoCCu3htyWXzpAPMeda8uEeKZ8woAiWJCq/t8AvlSWdpRH/LRasmjErpNczx4dQ9KzHtsCdDtxNsJMnI"
        "KcRyHBrZRjKOhOlPPNoETB5m8tF2cvUisZfuytuS4Bc/wmk5RNuFXL8z3jJKhldMMiWYCR3MaJwPJklKCYaXcWgyiDv4E9MYL9fW"
        "mt1VTNOsJl9SyTnMkUIKtVmEx8fKOOtzKIM8vMB2CvMioNe0ov31SdXIvHyxy+lKnlCYGt8zjGG5hG4lj888X8zni8b2VTPxllHe"
        "tMwzTLTUxM0NzdqUx2b0J6Dm//9zxExmmDHohLxseoZYMcOrUMisXihAZgP5uIpVxpRFYszLT7S6zoMjS5m7KKZ/ib5A8Wg/dfku"
        "cYHmZ1r2h4rjsI+EOvJevlEsroQ9sJFB0wtUpSURJVk1iPJzXhW2pkaV1DjTQ0N9XM0mDKaiM0EdbCI6YihaYL3VIivUbehJLYkM"
        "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"
    ),
    "espd.js": (
        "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"
    ),
    "scenes.js": (
        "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"
        "0Hp+Y6ixBN6wAbsvkGbwzLm2ryCcgF8VmS4FP1/pbZmNjxsA3rZ3r3dNUStyt96CtHA4n+N0+SuFN5GI/+OMx+WjX0jcROBKCAMv"
        "dp2Fyo3RZcuFR38T+ieIQuKu7FDNhmCRqOjOc9tDoHwWpYyzsYsKNmsVL0IVfuZgWd7lDXELuff4QzVIHwkJQRf/mg4eXxCW98fm"
        "NHoqDm5A7oGzABJzjsqgHPTk5A2WV/ixOdieouKmCmuDZjUKlAReRaDO/w5JV0nTXYsL8CvxeEsl8RN3mHuapfRz74wPHxL4uG3u"
        "spMPiD+A5A30RDWnxpDx6O8qStbnNllgCOvjQ9DaXMMH0ka6yYhqzKVYWu5q+ILa+hUryTaNSd1jF7RrO1tE69zcpbp8WJIqpKiS"
        "VVwwCTmVNWpPF64ExI3O2eatjG82Pz0DT7YeoVD6kSUQZAoGwhHDvTZ3aew+hxoWhkYec5Y79zIat8Cni9lU1sHDGGMPOwroOtIb"
        "0y1aHIeJu4V/HfVEX3p0rHfekYYN2B6K1XabNEccDscomFwoWAbNznzJfD3wQUQp6nH4a43E+MXjt9vBqhEl5D0JuOfP6h/f/pdW"
        "oaiR1TZ652FSklX4nkOKwCRzxxw7PySNG1F0MgHxkB1p/apEu3ns4KxV6xpBKlz73nPNVjPwwbz8p2+8ePnCKxdxNAqTYMjowtR3"
        "ZjvVVqUFl8vvLM/WK5VlXq7WZirVjlyudpZqend1Za5l7642lhtTEpnBLAmJCxM1VT137dLzL6Oqqe+Y4me0glq30q3M8bJZM/eX"
        "eDmzXGtUiVf7nc5svVFZlcasNkzLeNnttjq1mlY7u1zvRNUGtb5y9dprF65JtZVOpV6Rj6q1SrPSkMvlyqxtzHJlpTLLy3q3Wq90"
        "bLvmdAxarVpFGzPTqc1Wa+OqvXz1e5cvvSbVNjquM61uvV6VaudajWZ1bLMvvvLcRW31TKfa0UatzDZmtfrV1blOrZX7+QIG+8K1"
        "l6kXxsUbL/Dy2qUr33MXb7ywKMXXlqozlRUZiaYZoSYvl+ZmWvWOdrRhhKlUTdbdNh39F0QgFoOl5yJLxan/8QdJWwAENaQqEwFW"
        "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"
    ),
    "encoder.js": (
        "eNqNVttuG1UUffdX7PahmqHTsVMoFLtp1ZS2CihQpUE8IISm9nE8dDJjz4zjhNQoFyiglEZcJCQk+AFe0jQmbpqLVH5gzi/0S1h7"
        "n/ElJRU8JHNmzzlrr7325bhYpPfv3Lx9IdvPjrLdrK9X8dzJtrPDrJ/1KNuhT6L4vorLBMs2ZUd6DQvewv8PKDuGaR3LfeyuRuGi"
        "itO5aCqI7lH2V7arf9Tr9OLP7Jhx9Rrv1FsvnhMvYRI3+qHedArFIgFfb5D+GmjGxVH2DAwA/Rw7d/Hsk8UOsdoWz9lz/SjbM4yB"
        "3eN3YGcHTAr4fXjH9239jdmhNyW2XnagN/Rjm8Z5sa8+YbWdPQNAT6/qTXq5+gsJzz2WAsi9bF9vgN6u3nCF80/AhnJlWvFrDnUc"
        "ajjUcqjpL6kgKdP1OPaWp9r1uopp9vbUdYcWvKWp5VQl17Bvxg+vdSuA1psnYL5oqvkTZ3EsEdw09lXSFdcDICEpauzi7wnTRaSP"
        "qJUb8wBMTCaNEu8BZwgp3mdxsadXllKg7IkRVn+Hr0MnwOrxplGhQIceHK3pLQhDDJ8dyqk+oFucKSmmp5LMPSEjioGApBRZRrqD"
        "0BrnZ3OJrXOkyBBXy7fYtTV0xCAE9ztwnhffGqB6MB2KXwn5GHKuS1wHtsMOeySfOVzWnBNtrOOh3pqe+3xudvrmXTq1GZ6ZfP9m"
        "1MrPI3G54muD2how7XMCeBPKH1QQyPAjGkDk4gbZGCUAdLO+S9nvgixh7QlVFrJvmEuuueN2GIyF51o5PWfSVJwzWMW34btnmOrH"
        "+nsJi7I/RL4jes0QuPhW6e9f8U+cl5xLL1d/nkAAek0UkYJNAqWaZTF2TdOM9VF5nDG2dwlimGLaMycNGpopnzavtqHoiIKQI0Jd"
        "dHSMdvv/OTaYp/W6PnZk8IwYfXWJs9Pn6hSFsXNVCqqPtJ4cCKN9esMuG9b7fORYb8lZ/VC6YlNGy0NsBqkTEynbdguFQKVU9cJF"
        "L6FJCttB4FA1XcrXFfncaqu2guVOHC34iXJjlUTBorLsChGX5SmZG7bL0TA47CgPPJkD2WE+2HdYlAImeJKOdcIkXXLk9QMsS27p"
        "Yv46c3329vSHYnv3nUohP1cNvIUmjNaiQ0GEUejbNHmVZry04aIoLbaZFz+0Gr5Di7aNw16yHFap3g6rqR+FpMJqVFPWCp0yUEfj"
        "k32bCYrVmyXq2rRSIDJE0hKMTRXXo3jBC6vKDaMOpMJ3v07WmVyBBw9yLdyOX0sbdGZykjpj1oby5xupmBsGncbSpDr0Ub2eVGOl"
        "whtitZiseKE8fznQvEpvRGGqllLr7MXaWYdWqOMHwazyardihdSGabBcxmxHirsC0C0IhNtsp9ML3rx6z0s9i12efPvYD9PLN1h1"
        "VZPbwjIy2UY4PKBRSRCNMNCW89NqSWJyeieubeieLjdVmc767KrI4wWMW20v8FOQbLWoSBOlUk6Ua/Me3/aT5HU8XzxYLTu/qGCd"
        "cOg+HlJDfKDT8ANF1jCNV6lE584Jhpv4XyoYht9gb+Fdkoy1gbwyKs9hUiS2FleClKAlRVYPoii2WnTB1FwQzVsjL8UxCm+MlbRt"
        "49N921QW/uP0xCCl4uWVSMP8o3A7f968cJHlfq6MIrNFiDGCrzIabAM39gtsh3uudFkebw9afez+JP2DXOVPzfDOrxHhkCflXgUx"
        "TAJrWFUShVwag0CEgzf6sWE6JVFB3W1GSTqjkgSVkDckn+RfI+V/9xc4p6XRrxTqOvQpb/8MeN1CQQCjcMHAcRmuUA2VzK2LYlzJ"
        "u5NNrrkVuPPaYU3V/VDVkGxwSuf8BRW1U8uSQ6eSLAus69eA7NAIDwLGKm3HYUWUGIxUebppQ4U5aD6A+KBtu1UvrTYsS/0Pfw6p"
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
