// Протокол ESPD v2 для браузера — пара к include/proto.h и host/espdisp/proto.py (менять синхронно!).
// Пакет = заголовок 24 Б + payload + CRC32 (zlib, LE, по заголовку и payload); на serial — COBS + 0x00.
// v2: x/y/w/h — 16 бит, len — 32 бита (дисплеи больше 255 px).

export const HELLO = 1, CAPS = 2, FRAME = 3, ACK = 4, STATS = 5, CONFIG = 6, PING = 7, PONG = 8;
// Настройка Wi-Fi платы — только по USB
export const WIFI_SET = 9, WIFI_STATUS = 10, WIFI_GET = 11, WIFI_SCAN = 12, WIFI_SCAN_RESULT = 13;
export const DIAG = 14; // плата -> ПК, только по USB; страница пока не разбирает
export const WIFI_FORGET = 1, WIFI_START = 2, WIFI_STOP = 4, SCAN_LAST = 1, SCAN_EMPTY = 2;
export const WIFI_OFF = 0, WIFI_CONNECTING = 1, WIFI_CONNECTED = 2, WIFI_NO_AP = 3, WIFI_AUTH_FAIL = 4, WIFI_DISCONNECTED = 5,
  WIFI_STOPPED = 6;
export const WIFI_STATE_NAMES = ["сеть не задана", "подключение…", "подключено", "сеть не найдена", "неверный пароль",
  "связь потеряна, переподключение", "радио выключено"];
export const WIFI_SOURCE_NAMES = ["нет", "include/secrets.h", "задана по USB"];
export const ENC_RAW565 = 0, ENC_JPEG = 1;
// FRAME.flags, биты 0–1 — s: кадр w×h растягивается платой в 2^s раз (меньше байт и декода)
export const FRAME_SCALE_MASK = 0x03, FRAME_SCALE_MAX = 2;
// s = 3 — растяжение ×1.5 (480×320 из 320×213), если плата объявила CAPS_SCALE_3_2 в CAPS.encMask (бит 7 — не
// кодировка; прошивка 0.7+, ILI9486 3.5")
export const FRAME_SCALE_3_2 = 3, CAPS_SCALE_3_2 = 0x80;
// Плата выводит 555 (зелёный 5 бит, как R и B; прошивка ESPD_555): RAW565 и точные цвета скинов — на сетке 555
// без дизера (scenes.setBoard555). Бит 6 CAPS.encMask — не кодировка
export const CAPS_555 = 0x40;
/** Сторона кадра, который шлёт страница, для стороны экрана n при растяжении s (FRAME.flags) — как proto.scaled_src */
export const scaledSrc = (n, s) => (s === FRAME_SCALE_3_2 ? Math.floor(n * 2 / 3) : n >> s);
export const ACK_OK = 0, ACK_DECODE_ERROR = 1, ACK_DROPPED = 2, ACK_RX_ERROR = 3;
// Скорость порта по умолчанию: USB Serial/JTAG (C3/C6) её игнорирует; UART-мосту (CP2102 у ESP32-WROOM) — DISPLAYS.baud
export const SERIAL_BAUD = 115200;

// ---------- дисплеи ----------
// Какой дисплей у платы — по контроллеру и разрешению. Размер экрана страница всё равно берёт из CAPS; профиль нужен
// до подключения (скорость порта, размер сцены и превью) и хранит свои настройки качества (q, разрешение кадра,
// адаптивное качество) — у каждого дисплея они разные. w×h — в ландшафтной ориентации.
//   baud — скорость Web Serial: 1,5 Мбод — UART-мост CP2102 у ESP32-WROOM; нативному USB безразлична;
//   scale32 — плата умеет растяжение ×1.5 (FRAME_SCALE_3_2; если ещё и объявила его в CAPS);
//   q, scale, adapt — настройки качества по умолчанию; usb — VID портов в окне выбора;
//   classicCapture — цикл трансляции экрана из ветки scenes-clock (index.html, captureRunClassic): JPEG готовится
//     до ожидания окна ACK, окно — всегда 2 кадра. Прошивка ILI9486 с ним давала ~25 fps, с новым циклом — ~15.
export const DISPLAYS = [
  { id: "st7789-240", ctrl: "ST7789", w: 240, h: 240, board: "ESP32-C3 SuperMini, 1.3\" IPS",
    baud: SERIAL_BAUD, scale32: false, q: 60, scale: 0, adapt: true, usb: [0x303a], classicCapture: false },
  { id: "ili9486-480", ctrl: "ILI9486", w: 480, h: 320, board: "ESP32-C6 или ESP32-WROOM, 3.5\" TN",
    baud: 1500000, scale32: true, q: 85, scale: 0, adapt: true, usb: [0x303a, 0x10c4, 0x1a86], classicCapture: true,
    j444: true },  // JPEG 4:4:4 своим кодером: без цветных точек у края на белом (esp3 docs/c6_pixel_accuracy.md)
];
export const displayName = (d) => `${d.ctrl} ${d.w}×${d.h}`;
export const displayById = (id) => DISPLAYS.find((d) => d.id === id) ?? DISPLAYS[0];
/** Профиль дисплея по размеру экрана из CAPS (поворот не важен); null — такого нет в DISPLAYS. */
export function displayForSize(w, h) {
  const a = Math.max(w, h), b = Math.min(w, h);
  return DISPLAYS.find((d) => Math.max(d.w, d.h) === a && Math.min(d.w, d.h) === b) ?? null;
}
const HDR_SIZE = 24, VERSION = 2;

const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();

export function crc32(buf, crc = 0) {
  crc = ~crc >>> 0;
  for (let i = 0; i < buf.length; i++) crc = CRC_TABLE[(crc ^ buf[i]) & 0xff] ^ (crc >>> 8);
  return ~crc >>> 0;
}

export function cobsEncode(data) {
  const out = new Uint8Array(data.length + Math.ceil(data.length / 254) + 2);
  let o = 0, codeAt = o++, code = 1;
  for (let i = 0; i < data.length; i++) {
    if (data[i] === 0) {
      out[codeAt] = code; codeAt = o++; code = 1;
    } else {
      out[o++] = data[i]; code++;
      if (code === 0xff) { out[codeAt] = code; codeAt = o++; code = 1; }
    }
  }
  out[codeAt] = code;
  return out.subarray(0, o);
}

export function cobsDecode(enc) {
  const out = new Uint8Array(enc.length);
  let i = 0, o = 0;
  while (i < enc.length) {
    const code = enc[i++];
    if (code === 0 || i + code - 1 > enc.length) return null;
    for (let k = 1; k < code; k++) out[o++] = enc[i++];
    if (code < 0xff && i < enc.length) out[o++] = 0;
  }
  return out.subarray(0, o);
}

/** Пакет без обрамления: hdr + payload + crc. */
export const UDP_PORT = 5005, UDP_FRAG = 1400;  // payload фрагмента FRAME по UDP (все, кроме последнего)

export function buildRaw(type, payload = new Uint8Array(0), { frameId = 0, x = 0, y = 0, w = 0, h = 0, enc = 0, flags = 0, fragIdx = 0, fragCnt = 1 } = {}) {
  const buf = new Uint8Array(HDR_SIZE + payload.length + 4);
  const dv = new DataView(buf.buffer);
  buf[0] = 0x45; buf[1] = 0x44; buf[2] = VERSION; buf[3] = type;  // 'E' 'D', версия
  dv.setUint16(4, frameId & 0xffff, true);
  buf[6] = fragIdx; buf[7] = fragCnt;  // фрагменты — только по UDP; на serial кадр целиком (0/1)
  dv.setUint16(8, x, true); dv.setUint16(10, y, true); dv.setUint16(12, w, true); dv.setUint16(14, h, true);
  buf[16] = enc; buf[17] = flags;  // 18..19 — резерв
  dv.setUint32(20, payload.length, true);
  buf.set(payload, HDR_SIZE);
  dv.setUint32(HDR_SIZE + payload.length, crc32(buf.subarray(0, HDR_SIZE + payload.length)), true);
  return buf;
}

/** Пакет для serial: COBS(...) + 0x00. */
export function build(type, payload, opts) {
  const c = cobsEncode(buildRaw(type, payload, opts));
  const out = new Uint8Array(c.length + 1);
  out.set(c);
  return out;
}

export function parse(raw) {
  if (!raw || raw.length < HDR_SIZE + 4) return null;
  const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  const n = raw.length - 4;
  if (crc32(raw.subarray(0, n)) !== dv.getUint32(n, true)) return null;
  if (raw[0] !== 0x45 || raw[1] !== 0x44 || raw[2] !== VERSION || HDR_SIZE + dv.getUint32(20, true) !== n) return null;
  return {
    type: raw[3], frameId: dv.getUint16(4, true), x: dv.getUint16(8, true), y: dv.getUint16(10, true),
    w: dv.getUint16(12, true), h: dv.getUint16(14, true), enc: raw[16], flags: raw[17], payload: raw.subarray(HDR_SIZE, n),
  };
}

const cstr = (b) => new TextDecoder().decode(b.subarray(0, b.indexOf(0) < 0 ? b.length : b.indexOf(0)));
const view = (p) => new DataView(p.buffer, p.byteOffset, p.byteLength);

export function parseCaps(p) {
  const d = view(p);
  return {
    width: d.getUint16(0, true), height: d.getUint16(2, true), rotation: p[4], encMask: p[5], rxBuffers: p[6],
    udpPace: p[7],  // биты 0–3 — датаграмм подряд, 4–7 — пауза после группы, мс; 0 — без пауз
    maxPayload: d.getUint32(8, true), profile: cstr(p.subarray(12, 36)), firmware: cstr(p.subarray(36, 52)),
  };
}

export function parseAck(p) {
  const d = view(p);
  return { frameId: d.getUint16(0, true), status: p[2], freeBufs: p[3], decodeUs: d.getUint32(4, true) };
}

export function parseStats(p) {
  const d = view(p);
  const u = (i) => d.getUint32(i * 4, true);
  return {
    uptimeMs: u(0), framesShown: u(1), framesDropped: u(2), crcErrors: u(3), framingErrors: u(4),
    rxBytes: u(5), freeHeap: u(6), fps: d.getUint16(28, true) / 100, udpLost: d.getUint16(30, true),
  };
}

/** DIAG (только по USB, раз в секунду вслед за STATS). Накопительные поля — с загрузки платы, rxProcPeakUs — пик
 *  с прошлого DIAG. bufKb — размер приёмного буфера, КБ (CAPS.max_payload). Два вида EspdDiag:
 *  26 Б — ESP32-C3 + ST7789; 44 Б — прошивка ILI9486 (ещё счётчики UART-моста и смены буферов). */
export function parseDiag(p) {
  const d = view(p);
  const u = (i) => d.getUint32(i * 4, true);
  if (p.length >= 44) {
    return {
      framesRx: u(0), decodeErrors: u(1), uartFifoOvf: u(2), uartRingFull: u(3), uartLineErr: u(4), nackSent: u(5),
      ringPeak: u(6), rxProcPeakUs: u(7), minFreeHeap: u(8), largestBlock: u(9),
      wifiState: p[40], bufKb: p[41], bufFlags: p[42], bufLargestKb: p[43],
    };
  }
  return {
    framesRx: u(0), decodeErrors: u(1), nackSent: u(2), rxProcPeakUs: u(3), minFreeHeap: u(4), largestBlock: u(5),
    wifiState: p[24], bufKb: p[25],
  };
}

/** WIFI_SET: flags u8, ssid[33], password[65] = 99 Б (EspdWifiSet в include/proto.h).
 *  flags (WIFI_START / WIFI_STOP) — включить / выключить радио платы, сеть в пакете не нужна. */
export function wifiSetPayload(ssid, password = "", forget = false, flags = 0) {
  if (flags) { const p = new Uint8Array(99); p[0] = flags; return p; }
  const enc = new TextEncoder();
  const sb = enc.encode(ssid), pb = enc.encode(password);
  if (!forget && (sb.length < 1 || sb.length > 32)) throw new Error("имя сети: 1–32 байта");
  if (pb.length > 64 || (pb.length > 0 && pb.length < 8)) throw new Error("пароль WPA: 8–64 символа (пустой — открытая сеть)");
  const p = new Uint8Array(99);
  p[0] = forget ? WIFI_FORGET : 0;
  p.set(sb, 1);
  p.set(pb, 34);
  return p;
}

export function parseWifiStatus(p) {
  const ip = p.subarray(4, 8);
  return {
    state: p[0], source: p[1], rssi: view(p).getInt8(2), channel: p[3],
    ip: ip.some((b) => b) ? Array.from(ip).join(".") : "", reason: p[8], ssid: cstr(p.subarray(12, 45)),
  };
}

export function describeWifi(w) {
  let s = WIFI_STATE_NAMES[w.state] ?? `состояние ${w.state}`;
  if (w.ssid) s += `, сеть «${w.ssid}» (${WIFI_SOURCE_NAMES[w.source] ?? w.source})`;
  if (w.ip) s += `, IP ${w.ip}, ${w.rssi} дБм, канал ${w.channel}`;
  if (w.reason && w.state !== WIFI_CONNECTED) s += `, код ${w.reason}`;
  return s;
}

export function parseScanResult(p) {
  return { index: p[0], count: p[1], flags: p[2], rssi: view(p).getInt8(3), channel: p[4], secure: !!p[5], ssid: cstr(p.subarray(6, 39)) };
}

/** Режет поток байт по 0x00 и отдаёт разобранные пакеты; мусор (логи) считается в bad. */
export class StreamParser {
  constructor() { this.buf = new Uint8Array(0); this.bad = 0; }
  *feed(data) {
    const b = new Uint8Array(this.buf.length + data.length);
    b.set(this.buf); b.set(data, this.buf.length);
    let start = 0;
    for (let z = b.indexOf(0, start); z >= 0; z = b.indexOf(0, start)) {
      const chunk = b.subarray(start, z);
      start = z + 1;
      if (!chunk.length) continue;
      const pkt = parse(cobsDecode(chunk));
      if (pkt) yield pkt; else this.bad++;
    }
    this.buf = b.slice(start);
  }
}

// ---------- отладка: последние кадры, ушедшие на плату ----------
// Проверка точности пикселей на плате (esp3: docs/c6_pixel_accuracy.md): снятый JPEG вшивается в тестовую прошивку
// tft35c6test (host/tools/c6_frame_h.py) и там декодируется разными способами. В консоли DevTools: espdFrames() —
// список, espdSaveFrame(i) — скачать кадр i (по умолчанию последний). Имя файла — место, размер, кодировка и флаги
// FRAME: espd_x0_y0_320x213_e1_f3.jpg. Остановить трансляцию, когда на экране платы виден дефект: последний кадр —
// тот, что на экране.
const RECENT_MAX = 8;
const recentFrames = [];
function keepFrame(payload, w, h, enc, flags, x, y) {
  recentFrames.push({ t: new Date(), payload: payload.slice(), w, h, enc, flags, x, y });
  if (recentFrames.length > RECENT_MAX) recentFrames.shift();
}
globalThis.espdFrames = () => console.table(recentFrames.map((f, i) => ({
  i, time: f.t.toLocaleTimeString(), x: f.x, y: f.y, w: f.w, h: f.h, enc: f.enc, flags: f.flags, bytes: f.payload.length,
})));
globalThis.espdSaveFrame = (i = recentFrames.length - 1) => {
  const f = recentFrames[i];
  if (!f) return "кадров нет";
  const jpeg = f.enc === ENC_JPEG, a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([f.payload], { type: jpeg ? "image/jpeg" : "application/octet-stream" }));
  a.download = `espd_x${f.x}_y${f.y}_${f.w}x${f.h}_e${f.enc}_f${f.flags}.${jpeg ? "jpg" : "bin"}`;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  return a.download;
};

/** Общая часть связи: HELLO/CAPS, ACK-окно, STATS, Wi-Fi-команды. Пара к host/espdisp/link.py (BaseLink).
 *  Подклассы: SerialLink (USB, Web Serial) и WsLink (Wi-Fi через мост start_web.py). */
class BaseLink {
  constructor(log = console.log) {
    this.log = log;
    this.caps = null; this.stats = null; this.wifi = null;
    this.inflight = new Map();  // frameId -> время отправки
    this.acks = [];             // {ack, lat (мс от отправки), at (время прихода)}
    this.alive = false;
    this.expireMs = 500;  // ACK старше считаем потерянным (нижняя граница, см. _expire)
    this.latMs = null;    // средняя задержка ACK (EWMA)
    this._ackWaiters = new Map();  // frameId -> resolve(status): waitAck
  }

  /** Статус ACK кадра frameId или null, если за ms не пришёл (кадр или ACK потерян). Вызывать до отправки кадра:
   *  ACK может прийти раньше, чем закончится sendFrame. Сцены по нему решают, что область на экране уже есть. */
  waitAck(frameId, ms) {
    const fid = frameId & 0xffff;
    return new Promise((resolve) => {
      const t = setTimeout(() => { this._ackWaiters.delete(fid); resolve(null); }, ms);
      this._ackWaiters.set(fid, (status) => { clearTimeout(t); resolve(status); });
    });
  }

  /** Порог «ACK потерян»: не меньше 2.5 × средней задержки ACK — как _expire в host/espdisp/link.py. */
  _expire() { return this.latMs ? Math.max(this.expireMs, 2.5 * this.latMs) : this.expireMs; }

  /** После открытия канала: HELLO до ответа CAPS. */
  async _hello(timeoutMs) {
    const end = performance.now() + timeoutMs;
    while (performance.now() < end && this.alive) {
      const got = this._waitCaps(500);
      await this.sendPacket(HELLO);
      if (await got) return this.caps;
    }
    await this.close();
    throw new Error("устройство не ответило CAPS");
  }

  _waitCaps(ms) {
    return new Promise((resolve) => {
      const t = setTimeout(() => { this._capsWaiter = null; resolve(false); }, ms);
      this._capsWaiter = () => { clearTimeout(t); this._capsWaiter = null; resolve(true); };
    });
  }

  async configRotation(rot) {
    const got = this._waitCaps(2000);
    await this.sendPacket(CONFIG, new Uint8Array([rot, 0, 0, 0]));
    await got;
    return this.caps;
  }

  /** Ждать, пока «в полёте» меньше window кадров. */
  async waitWindow(window) {
    while (this.alive) {
      const now = performance.now();
      const expire = this._expire();
      for (const [fid, t] of this.inflight) if (now - t > expire) this.inflight.delete(fid);
      if (this.inflight.size < window) return true;
      // ждём ACK событием; таймер — только чтобы списать потерянный ACK
      await new Promise((r) => { this._ackWake = r; setTimeout(r, expire / 4); });
    }
    return false;
  }

  takeAcks() { const a = this.acks; this.acks = []; return a; }

  // ---- Wi-Fi платы (плата принимает эти команды только по USB) ----

  _waitWifi(ms) {
    return new Promise((resolve, reject) => {
      const t = setTimeout(() => { this._wifiWaiter = null; reject(new Error("нет ответа WIFI_STATUS (прошивка старше 0.3?)")); }, ms);
      this._wifiWaiter = (w) => { clearTimeout(t); this._wifiWaiter = null; resolve(w); };
    });
  }

  async wifiStatus() {
    const got = this._waitWifi(2000);
    await this.sendPacket(WIFI_GET);
    return got;
  }

  async wifiSet(ssid, password, forget = false) {
    const payload = wifiSetPayload(ssid, password, forget);
    const got = this._waitWifi(2000);
    await this.sendPacket(WIFI_SET, payload);
    return got;
  }

  /** Включить (start) или выключить радио платы. По USB плата сама выключает Wi-Fi на HELLO; START возвращает его
   *  до следующего HELLO. Включение сжимает буферы кадров, поэтому ответ ждём дольше. */
  async wifiCtl(start) {
    const payload = wifiSetPayload("", "", false, start ? WIFI_START : WIFI_STOP);
    const got = this._waitWifi(5000);
    await this.sendPacket(WIFI_SET, payload);
    return got;
  }

  async wifiScan(ms = 15000) {
    const got = new Promise((resolve, reject) => {
      const list = [];
      const t = setTimeout(() => { this._scanSink = null; reject(new Error("поиск сетей не завершился")); }, ms);
      this._scanSink = (r) => {
        if (!(r.flags & SCAN_EMPTY)) list.push(r);
        if (r.flags & SCAN_LAST) { clearTimeout(t); this._scanSink = null; resolve(list.sort((a, b) => b.rssi - a.rssi)); }
      };
    });
    await this.sendPacket(WIFI_SCAN);
    return got;
  }

  _handle(pkt) {
    this.lastRx = performance.now();
    if (pkt.type === CAPS) {
      this.caps = parseCaps(pkt.payload);
      if (this._capsWaiter) this._capsWaiter();
    } else if (pkt.type === ACK) {
      const ack = parseAck(pkt.payload);
      const t = this.inflight.get(ack.frameId);
      this.inflight.delete(ack.frameId);
      const at = performance.now();
      this.acks.push({ ack, lat: t ? at - t : null, at });
      if (t && ack.status === ACK_OK) this.latMs = this.latMs == null ? at - t : 0.9 * this.latMs + 0.1 * (at - t);
      const w = this._ackWaiters.get(ack.frameId);
      if (w) { this._ackWaiters.delete(ack.frameId); w(ack.status); }
      this._ackWake?.();
    } else if (pkt.type === WIFI_STATUS) {
      this.wifi = parseWifiStatus(pkt.payload);
      this._wifiWaiter?.(this.wifi);
    } else if (pkt.type === WIFI_SCAN_RESULT) {
      this._scanSink?.(parseScanResult(pkt.payload));
    } else if (pkt.type === STATS) {
      this.stats = parseStats(pkt.payload);
    }
  }
}

/** USB: Web Serial, пакеты в COBS. Пара к host/espdisp/link.py (SerialLink). */
export class SerialLink extends BaseLink {
  /** baud — скорость порта: важна только UART-мосту (DISPLAYS.baud), нативный USB её игнорирует. */
  constructor(port, log, baud = SERIAL_BAUD) {
    super(log);
    this.port = port;
    this.baud = baud;
    this.kind = "usb";
    this.name = "USB";
  }

  async connect(timeoutMs = 5000) {
    await this.port.open({ baudRate: this.baud, bufferSize: 65536 });
    // DTR/RTS при открытии не трогаем: Chrome открывает порт с DTR=1, RTS=1, а сочетание DTR=0 + RTS=1
    // на USB Serial/JTAG — сброс чипа. setSignals снимает сначала DTR, затем RTS → плата перезагружалась
    // и пропадала с USB (проверено pyserial: uptime обнулялся). Прошивке состояние линий не важно.
    this.writer = this.port.writable.getWriter();
    this.alive = true;
    this.readLoop = this._reader();
    return this._hello(timeoutMs);
  }

  async send(bytes) {
    try {
      await this.writer.write(bytes);  // ждёт, пока данные уйдут в порт — естественное обратное давление
    } catch (e) {
      this.alive = false;
      throw e;
    }
  }

  sendPacket(type, payload, opts) { return this.send(build(type, payload, opts)); }

  /** Кадр w×h в (x, y) экрана: весь экран — x = y = 0, сцены шлют только изменившиеся области. */
  async sendFrame(frameId, payload, w, h, enc, flags = 0, x = 0, y = 0) {
    const pkt = build(FRAME, payload, { frameId, x, y, w, h, enc, flags });
    keepFrame(payload, w, h, enc, flags, x, y);
    this.inflight.set(frameId & 0xffff, performance.now());
    await this.send(pkt);
    return pkt.length;
  }

  async _reader() {
    const parser = new StreamParser();
    this.reader = this.port.readable.getReader();
    try {
      for (;;) {
        const { value, done } = await this.reader.read();
        if (done) break;
        for (const pkt of parser.feed(value)) this._handle(pkt);
      }
    } catch (e) {
      if (this.alive) this.log(`чтение: ${e.message}`);
    } finally {
      this.alive = false;
      this.reader.releaseLock();
    }
  }

  async close() {
    this.alive = false;
    try { await this.reader?.cancel(); } catch {}
    try { await this.readLoop; } catch {}
    try { this.writer?.releaseLock(); } catch {}
    // При закрытии Windows снимает обе линии; сняв сначала RTS, затем DTR, обходим DTR=0 + RTS=1 (сброс)
    try { await this.port.setSignals({ requestToSend: false }); } catch {}
    try { await this.port.setSignals({ dataTerminalReady: false }); } catch {}
    try { await this.port.close(); } catch {}
  }
}

/** Wi-Fi: WebSocket к мосту start_web.py, одно бинарное сообщение = одна UDP-датаграмма ESPD.
 *  Пара к host/espdisp/link.py (UdpLink): кадр режется на фрагменты по UDP_FRAG, ACK ждём недолго. */
export class WsLink extends BaseLink {
  constructor(host, log) {
    super(log);
    this.host = host;
    this.kind = "wifi";
    this.name = host;
    this.expireMs = 250;   // по Wi-Fi потерянный ACK ждать дольше незачем
    this.silenceMs = 3000; // нет ни STATS, ни ACK — связь потеряна
  }

  connect(timeoutMs = 5000) {
    return new Promise((resolve, reject) => {
      const url = `ws://${location.host}/ws?host=${encodeURIComponent(this.host)}`;
      const ws = (this.ws = new WebSocket(url));
      ws.binaryType = "arraybuffer";
      let opened = false;
      ws.onopen = () => { opened = true; this.alive = true; this.lastRx = performance.now(); };
      ws.onmessage = (e) => {
        if (typeof e.data === "string") {  // первое сообщение моста: адрес платы
          try { this.ip = JSON.parse(e.data).ip; this.name = this.ip === this.host ? this.host : `${this.host} (${this.ip})`; } catch {}
          this._hello(timeoutMs).then(resolve, reject);
          return;
        }
        const pkt = parse(new Uint8Array(e.data));
        if (pkt) this._handle(pkt);
      };
      ws.onclose = () => {
        this.alive = false;
        clearInterval(this.keepalive);
        if (!opened) reject(new Error(`мост не подключился к «${this.host}» (start_web.py запущен? адрес из локальной сети?)`));
      };
      ws.onerror = () => {};
      // Плата шлёт STATS только тому, от кого слышала пакет за 5 с: без потока — PING раз в секунду.
      // Заодно сторож тишины: 3 с без пакетов от платы — связь потеряна (перезагрузка, ушла из сети).
      this.keepalive = setInterval(() => {
        if (!this.alive) return;
        if (performance.now() - (this.lastRx || 0) > this.silenceMs) { this.log(`Wi-Fi: ${this.name} молчит — переподключение`); this.close(); return; }
        if (performance.now() - (this.lastTx || 0) > 900) this.sendPacket(PING).catch(() => {});
      }, 1000);
    });
  }

  async sendRaw(bytes) {
    if (!this.alive || this.ws.readyState !== WebSocket.OPEN) { this.alive = false; throw new Error("нет связи по Wi-Fi"); }
    this.ws.send(bytes);
    this.lastTx = performance.now();
    // Обратное давление: не копить в WebSocket больше ~3 кадров (мост отдаёт в UDP в темпе платы)
    while (this.ws.bufferedAmount > 64 * 1024 && this.alive) await new Promise((r) => setTimeout(r, 2));
  }

  sendPacket(type, payload, opts) { return this.sendRaw(buildRaw(type, payload, opts)); }

  async sendFrame(frameId, payload, w, h, enc, flags = 0, x = 0, y = 0) {
    const cnt = Math.max(1, Math.ceil(payload.length / UDP_FRAG));
    if (cnt > 255) throw new Error("кадр слишком велик для UDP");
    keepFrame(payload, w, h, enc, flags, x, y);
    this.inflight.set(frameId & 0xffff, performance.now());
    // Темп фрагментов (CAPS.udp_pace) выдерживает мост start_web.py: таймеры фоновой вкладки Chrome урезает
    // до раза в секунду и реже — с паузами здесь кадр уходил секундами
    let n = 0;
    for (let i = 0; i < cnt; i++) {
      const pkt = buildRaw(FRAME, payload.subarray(i * UDP_FRAG, (i + 1) * UDP_FRAG), { frameId, x, y, w, h, enc, flags, fragIdx: i, fragCnt: cnt });
      await this.sendRaw(pkt);
      n += pkt.length;
    }
    return n;
  }

  async close() {
    this.alive = false;
    clearInterval(this.keepalive);
    try { this.ws?.close(); } catch {}
  }
}

/** Адаптивное качество — копия host/espdisp/adapt.py (q в 0..100).
 *  devLoad — ACK fps × среднее время декода, с: при упоре в плату q не снижается. */
export class AdaptiveQuality {
  constructor(target, qStart = 92, qMin = 40, qMax = 92, busyHi = 0.85, busyLo = 0.6, calmSecs = 3, devHi = 0.85) {
    Object.assign(this, { target, q: qStart, qMin, qMax, busyHi, busyLo, calmSecs, devHi, calm: 0 });
  }
  update(ackedFps, busy, devLoad = 0, send = null) {
    if (ackedFps === 0) { this.calm = 0; return this.q; }
    if (devLoad >= this.devHi) {
      this.calm = (send ?? busy) < this.busyLo ? this.calm + 1 : 0;
      if (this.calm >= this.calmSecs && this.q < this.qMax) this.q = Math.min(this.qMax, this.q + 2);
      return this.q;
    }
    const behind = this.target > 0 && ackedFps < 0.9 * this.target;
    if (busy > this.busyHi || (behind && busy > this.busyLo)) {
      const step = this.target && ackedFps < 0.7 * this.target ? 10 : 5;
      this.q = Math.max(this.qMin, this.q - step);
      this.calm = 0;
    } else if (busy < this.busyLo) {
      if (++this.calm >= this.calmSecs && this.q < this.qMax) this.q = Math.min(this.qMax, this.q + 2);
    } else {
      this.calm = 0;
    }
    return this.q;
  }
}
