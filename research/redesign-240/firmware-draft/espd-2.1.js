// ============================================================
// Выпуск 2.1 протокола (CAPS.apiMinor = 1): QOI-565, пакетный FRAME, TIME_SET, MODE_SET/STATE, BACKLIGHT,
// LCD_CMD, INPUT, резерв FILE_*. Пара к разделу «Выпуск 2.1» в reference/proto.h; описание — docs/protocol.md.
// Совместимость: страница шлёт новое, только если плата объявила его в CAPS — кодировки битом в encMask
// (hasEnc), пакеты битом в features (hasFeature). Старая плата присылает CAPS без хвоста → features = 0.
// ============================================================

// QOI-565 — RGB565 без потерь (бит 2 в encMask), пакет областей — бит 3
export const ENC_QOI565 = 2, ENC_BATCH = 3;
export const RESULT = 15, FILE_BEGIN = 16, FILE_DATA = 17, FILE_END = 18, FILE_CMD = 19, FILE_ENTRY = 20,
  TIME_SET = 21, MODE_SET = 22, STATE = 23, VARS = 24, BACKLIGHT = 25, LCD_CMD = 26, INPUT = 27;
export const API_MINOR = 1;
// CAPS.features
export const F_TIME = 1 << 0, F_MODE = 1 << 1, F_BACKLIGHT = 1 << 2, F_LCD_CMD = 1 << 3, F_INPUT = 1 << 4,
  F_FILES = 1 << 5, F_VARS = 1 << 6, F_OTA = 1 << 7;  // FILES/VARS/OTA — резерв (MVP-2)
// ACK: кадр показан, но остальной экран не от ПК (плата была в LOCAL) — прислать весь экран. Только после
// MODE_SET с MF_SCREEN_RESET
export const ACK_SCREEN_RESET = 4;
/** Кадр на экране: OK или SCREEN_RESET (тогда ещё и весь экран заново). */
export const ackShown = (status) => status === ACK_OK || status === ACK_SCREEN_RESET;
export const RES_OK = 0, RES_BUSY = 1, RES_NO_SPACE = 2, RES_BAD_CRC = 3, RES_BAD_ARG = 4, RES_NOT_FOUND = 5,
  RES_DENIED = 6, RES_SEQ = 7, RES_UNSUPPORTED = 8;
export const RES_NAMES = ["ок", "занято", "нет места", "CRC не сошёлся", "неверные параметры", "не найдено",
  "запрещено", "не та позиция", "не поддерживается"];
export const MODE_AUTO = 0, MODE_STREAM = 1, MODE_LOCAL = 2;
export const MF_PERSIST = 1, MF_SCREEN_RESET = 2;
export const ACT_BOOT = 0, ACT_STREAM = 1, ACT_HOLD = 2, ACT_LOCAL = 3, ACT_SLEEP = 4, ACT_RECV = 5;
export const ACT_NAMES = ["загрузка", "поток", "ожидание", "дежурный экран", "экран выключен", "приём файлов"];
export const TS_NONE = 0, TS_RTC = 1, TS_PC = 2, TS_NTP = 3;
export const SR_BOOT = 0, SR_FRAME = 1, SR_PACKET = 2, SR_TIMEOUT = 3, SR_MODE_SET = 4, SR_LINK_LOST = 5,
  SR_BUTTON = 6, SR_BACKLIGHT = 7;
export const TF_SAVE_TZ = 1;
export const BL_SAVE = 1, BL_DISPLAY_OFF = 2, BL_DISPLAY_ON = 4;
export const LCD_SAVE = 1, LCD_FORGET = 2;
export const IN_BOOT = 0;
export const EV_DOWN = 1, EV_UP = 2, EV_CLICK = 3, EV_DOUBLE = 4, EV_LONG = 5, EV_REPEAT = 6;
export const HOLD_AFTER_S_DEF = 5, LOCAL_AFTER_S_DEF = 20, LOCAL_NEVER = 0xffff, FADE_MS_DEF = 120;
// FILE_* — только константы (MVP-2, страница пока не реализует)
export const FK_BLOB = 0, FK_IMAGE = 1, FK_CLIP = 2, FK_GIF = 3, FK_FONT = 4, FK_FACE = 5, FK_CONFIG = 6, FK_FIRMWARE = 7;
export const FF_ACTIVATE = 1, FF_REBOOT = 2;
export const FO_LIST = 1, FO_DELETE = 2, FO_ABORT = 3, FO_FORMAT = 4;

/** Плата принимает кодировку enc (бит в CAPS.encMask). */
export const hasEnc = (caps, enc) => !!caps && enc < 8 && ((caps.encMask >> enc) & 1) === 1;
/** Плата понимает пакеты выпуска 2.1 с битом f (CAPS.features). */
export const hasFeature = (caps, f) => !!caps && ((caps.features ?? 0) & f) === f && f !== 0;

// ---- QOI-565: RGB565 без потерь (битовый поток — docs/protocol.md, «QOI-565») ----
// Состояние: прошлый пиксель (сначала 0x0000) и индекс 64 пикселей (сначала нули). Операции по старшим битам байта:
//   00iiiiii INDEX  пиксель = index[i]
//   01rrggbb DIFF   dr, dg, db ∈ −2..1 (смещение 2), по модулю 32/64/32
//   10gggggg LUMA   + байт rrrrbbbb: dg ∈ −32..31; dr − ⌊dg/2⌋, db − ⌊dg/2⌋ ∈ −8..7
//   110nnnnn RUN    повтор прошлого пикселя n + 1 раз (1..32)
//   1110nnnn RUNL   + байт m: повтор 33 + (n << 8 | m) раз (33..4128)
//   1111nnnn LIT    n + 1 пикселей (1..16) по 2 Б big-endian
// После DIFF, LUMA и каждого литерала: index[hash(p)] = p; hash = (r·3 + g·5 + b·7) & 63.
// Ровно w·h пикселей, серии переходят через строки, но не за конец; лишние байты — ошибка.
const qoiHash = (v) => ((v >> 11) * 3 + ((v >> 5) & 63) * 5 + (v & 31) * 7) & 63;
export const QOI565_RUN_MAX = 32, QOI565_RUNL_MAX = 4128, QOI565_LIT_MAX = 16;

/** Сжать w×h пикселей RGB565 big-endian (как scenes.rgb565, 2 Б на пиксель) в QOI-565 (payload FRAME с ENC_QOI565).
 *  На шуме и фото поток может выйти больше RAW565 (до 2.5 Б на пиксель) — тогда слать ENC_RAW565 или JPEG. */
export function encodeQoi565(px, w, h) {
  const n = w * h;
  if (px.length < n * 2) throw new Error(`QOI-565: ждали ${n * 2} Б пикселей, есть ${px.length}`);
  // Худший случай — 2.5 Б на пиксель (одиночный литерал 3 Б через LUMA 2 Б); с запасом — 3 Б
  const out = new Uint8Array(n * 3 + 2);
  const index = new Uint16Array(64);
  let o = 0, prev = 0, run = 0, litAt = 0, lit = 0;
  const flushRun = () => {
    while (run > QOI565_RUN_MAX) {
      const r = Math.min(run, QOI565_RUNL_MAX);
      out[o++] = 0xe0 | ((r - 33) >> 8); out[o++] = (r - 33) & 0xff;
      run -= r;
    }
    if (run) out[o++] = 0xc0 | (run - 1);
    run = 0; lit = 0;
  };
  for (let i = 0; i < n; i++) {
    const v = (px[2 * i] << 8) | px[2 * i + 1];
    if (v === prev) { run++; continue; }
    if (run) flushRun();
    const hsh = qoiHash(v);
    if (index[hsh] === v) { out[o++] = hsh; lit = 0; prev = v; continue; }
    index[hsh] = v;
    const dr = (((v >> 11) - (prev >> 11) + 16) & 31) - 16;
    const dg = ((((v >> 5) & 63) - ((prev >> 5) & 63) + 32) & 63) - 32;
    const db = (((v & 31) - (prev & 31) + 16) & 31) - 16;
    prev = v;
    if (dr >= -2 && dr <= 1 && dg >= -2 && dg <= 1 && db >= -2 && db <= 1) {
      out[o++] = 0x40 | ((dr + 2) << 4) | ((dg + 2) << 2) | (db + 2); lit = 0; continue;
    }
    const half = dg >> 1;  // ⌊dg/2⌋: у зелёного 6 бит, у красного и синего 5 — серый шаг даёт dg ≈ 2·dr
    const drg = ((dr - half + 16) & 31) - 16, dbg = ((db - half + 16) & 31) - 16;
    // LUMA стоит 2 Б, как литерал в открытой группе, но рвёт группу (следующий литерал — ещё тег): группу продолжаем
    if (drg >= -8 && drg <= 7 && dbg >= -8 && dbg <= 7 && (lit === 0 || lit === QOI565_LIT_MAX)) {
      out[o++] = 0x80 | (dg + 32); out[o++] = ((drg + 8) << 4) | (dbg + 8); lit = 0; continue;
    }
    if (lit === 0 || lit === QOI565_LIT_MAX) { litAt = o++; lit = 0; }
    out[litAt] = 0xf0 | lit++;
    out[o++] = v >> 8; out[o++] = v & 0xff;
  }
  flushRun();
  return out.slice(0, o);
}

/** Распаковать QOI-565 в w×h пикселей RGB565 big-endian — для тестов и превью; ошибка формата — исключение. */
export function decodeQoi565(data, w, h) {
  const n = w * h, out = new Uint8Array(n * 2), index = new Uint16Array(64), len = data.length;
  let p = 0, i = 0, prev = 0;
  const need = (k) => { if (p + k > len) throw new Error("QOI-565: данные кончились раньше кадра"); };
  const fill = (v, cnt) => {
    if (i + cnt > n) throw new Error("QOI-565: серия за концом кадра");
    for (const e = i + cnt; i < e; i++) { out[2 * i] = v >> 8; out[2 * i + 1] = v & 0xff; }
  };
  while (i < n) {
    need(1);
    const b = data[p++];
    if (b < 0x40) { prev = index[b]; fill(prev, 1); continue; }
    if (b >= 0xc0 && b < 0xf0) {
      let cnt = (b & 0x1f) + 1;
      if (b >= 0xe0) { need(1); cnt = 33 + (((b & 0x0f) << 8) | data[p++]); }
      fill(prev, cnt); continue;
    }
    if (b >= 0xf0) {
      const cnt = (b & 0x0f) + 1;
      need(2 * cnt);
      if (i + cnt > n) throw new Error("QOI-565: литералы за концом кадра");
      for (let k = 0; k < cnt; k++, p += 2) { prev = (data[p] << 8) | data[p + 1]; index[qoiHash(prev)] = prev; fill(prev, 1); }
      continue;
    }
    let r = prev >> 11, g = (prev >> 5) & 63, bl = prev & 31;
    if (b < 0x80) {
      r += ((b >> 4) & 3) - 2; g += ((b >> 2) & 3) - 2; bl += (b & 3) - 2;
    } else {
      need(1);
      const b2 = data[p++], half = ((b & 63) >> 1) - 16;
      g += (b & 63) - 32; r += half + (b2 >> 4) - 8; bl += half + (b2 & 15) - 8;
    }
    prev = ((r & 31) << 11) | ((g & 63) << 5) | (bl & 31);
    index[qoiHash(prev)] = prev;
    fill(prev, 1);
  }
  if (p !== len) throw new Error(`QOI-565: ${len - p} лишних байт после кадра`);
  return out;
}

// ---- Пакетный FRAME (ENC_BATCH): несколько областей — один пакет и один ACK ----
// payload = count u8, flags u8 (0), reserved u16 | count × {x, y, w, h u16, enc u8, flags u8, reserved u16, len u32}
//         | данные областей подряд. x/y/w/h заголовка FRAME — охватывающий прямоугольник на экране, flags = 0.
export const BATCH_MAX_RECTS = 16, BATCH_HDR = 4, BATCH_RECT = 16;

/** Собрать пакет областей rects: [{x, y, w, h, enc, flags = 0, data}] (enc — не BATCH; в пределах CAPS.encMask).
 *  Ответ: {payload, x, y, w, h} — для sendFrame(id, payload, w, h, ENC_BATCH, 0, x, y). */
export function buildBatch(rects) {
  if (!rects.length || rects.length > BATCH_MAX_RECTS) throw new Error(`пакет областей: 1–${BATCH_MAX_RECTS} шт.`);
  const total = rects.reduce((s, r) => s + r.data.length, BATCH_HDR + BATCH_RECT * rects.length);
  const payload = new Uint8Array(total), d = new DataView(payload.buffer);
  payload[0] = rects.length;
  let x0 = Infinity, y0 = Infinity, x1 = 0, y1 = 0, o = BATCH_HDR + BATCH_RECT * rects.length;
  rects.forEach((r, k) => {
    if (r.enc === ENC_BATCH) throw new Error("пакет областей не вкладывается");
    const t = BATCH_HDR + BATCH_RECT * k, s = (r.flags ?? 0) & FRAME_SCALE_MASK;
    d.setUint16(t, r.x, true); d.setUint16(t + 2, r.y, true); d.setUint16(t + 4, r.w, true); d.setUint16(t + 6, r.h, true);
    payload[t + 8] = r.enc; payload[t + 9] = r.flags ?? 0; d.setUint32(t + 12, r.data.length, true);
    payload.set(r.data, o); o += r.data.length;
    x0 = Math.min(x0, r.x); y0 = Math.min(y0, r.y);
    x1 = Math.max(x1, r.x + (r.w << s)); y1 = Math.max(y1, r.y + (r.h << s));
  });
  return { payload, x: x0, y: y0, w: x1 - x0, h: y1 - y0 };
}

/** Разобрать payload ENC_BATCH (как плата: проверка счётчика и суммы длин) — для тестов. */
export function parseBatch(p) {
  const d = view(p), count = p[0];
  if (!count || count > BATCH_MAX_RECTS || p.length < BATCH_HDR + BATCH_RECT * count) throw new Error("пакет областей: заголовок");
  let o = BATCH_HDR + BATCH_RECT * count;
  const rects = [];
  for (let k = 0; k < count; k++) {
    const t = BATCH_HDR + BATCH_RECT * k, len = d.getUint32(t + 12, true);
    if (o + len > p.length) throw new Error("пакет областей: данные короче таблицы");
    rects.push({ x: d.getUint16(t, true), y: d.getUint16(t + 2, true), w: d.getUint16(t + 4, true), h: d.getUint16(t + 6, true),
      enc: p[t + 8], flags: p[t + 9], data: p.subarray(o, o + len) });
    o += len;
  }
  if (o !== p.length) throw new Error("пакет областей: лишние байты");
  return rects;
}

// ---- Новые пакеты: payload-ы (поля little-endian, строки — UTF-8 с нулём) ----
const putStr = (p, off, size, s, what) => {
  const b = new TextEncoder().encode(s ?? "");
  if (b.length > size - 1) throw new Error(`${what}: не длиннее ${size - 1} байт`);
  p.set(b, off);
};

/** POSIX TZ для зоны без перехода на летнее время ("<+03>-3"), иначе "" — плата возьмёт utc_offset_min, а страница
 *  повторяет TIME_SET при каждом подключении и раз в час. */
export function posixTz(now = new Date()) {
  const y = now.getFullYear(), jan = new Date(y, 0, 1).getTimezoneOffset(), jul = new Date(y, 6, 1).getTimezoneOffset();
  if (jan !== jul) return "";
  const off = -jan, a = Math.abs(off), hh = String(Math.floor(a / 60)).padStart(2, "0"), mm = a % 60;
  const name = `<${off < 0 ? "-" : "+"}${hh}${mm ? String(mm).padStart(2, "0") : ""}>`;
  // В POSIX знак обратный: местное = UTC − смещение
  return `${name}${off <= 0 ? "" : "-"}${Math.floor(a / 60)}${mm ? `:${String(mm).padStart(2, "0")}` : ""}`;
}

/** TIME_SET (60 Б): unix_ms i64, utc_offset_min i16, flags, reserved, tz[48]. */
export function timeSetPayload({ unixMs = Date.now(), offsetMin, tz, flags = 0 } = {}) {
  const p = new Uint8Array(60), d = view(p);
  d.setBigInt64(0, BigInt(Math.round(unixMs)), true);
  d.setInt16(8, offsetMin ?? -new Date(unixMs).getTimezoneOffset(), true);
  p[10] = flags;
  putStr(p, 12, 48, tz ?? posixTz(new Date(unixMs)), "tz");
  return p;
}

export function parseTimeSet(p) {
  const d = view(p);
  return { unixMs: Number(d.getBigInt64(0, true)), offsetMin: d.getInt16(8, true), flags: p[10], tz: cstr(p.subarray(12, 60)) };
}

/** MODE_SET (40 Б): mode, flags, hold_after_s, local_after_s, fade_ms (0 — не менять), screen[32] ("" — не менять). */
export function modeSetPayload({ mode = MODE_AUTO, flags = MF_SCREEN_RESET, holdAfterS = 0, localAfterS = 0, fadeMs = 0, screen = "" } = {}) {
  const p = new Uint8Array(40), d = view(p);
  p[0] = mode; p[1] = flags;
  d.setUint16(2, holdAfterS, true); d.setUint16(4, localAfterS, true); d.setUint16(6, fadeMs, true);
  putStr(p, 8, 32, screen, "screen");
  return p;
}

export function parseModeSet(p) {
  const d = view(p);
  return { mode: p[0], flags: p[1], holdAfterS: d.getUint16(2, true), localAfterS: d.getUint16(4, true),
    fadeMs: d.getUint16(6, true), screen: cstr(p.subarray(8, 40)) };
}

/** STATE (44 Б, плата → ПК). */
export function parseState(p) {
  const d = view(p);
  return { active: p[0], mode: p[1], timeState: p[2], screenEpoch: p[3], backlight: p[4], reason: p[5],
    holdAfterS: d.getUint16(6, true), localAfterS: d.getUint16(8, true), fadeMs: d.getUint16(10, true),
    screen: cstr(p.subarray(12, 44)) };
}

/** BACKLIGHT (8 Б): level 0..255 (перцептивно), flags (BL_*), fade_ms. */
export function backlightPayload({ level = 255, flags = 0, fadeMs = 0 } = {}) {
  if (!(level >= 0 && level <= 255)) throw new Error("подсветка: 0–255");
  const p = new Uint8Array(8);
  p[0] = level; p[1] = flags; view(p).setUint16(2, fadeMs, true);
  return p;
}

export function parseBacklight(p) { return { level: p[0], flags: p[1], fadeMs: view(p).getUint16(2, true) }; }

// Белый список LCD_CMD — копия ESPD_LCD_WHITELIST (reference/proto.h): код → [имя, байт параметров, флаги].
// Плата проверяет то же самое; страница — чтобы не слать заведомо отвергнутое
export const LCDR_SAVEABLE = 1, LCDR_MIRROR = 2, LCDR_WAIT120 = 4, LCDR_ONEOF = 8;
export const LCD_MADCTL_MIRROR = 0xd4;  // MY 0x80, MX 0x40, ML 0x10, MH 0x04 — XOR с битами поворота на плате
export const LCD_WHITELIST = new Map([
  [0x10, ["SLPIN", 0, LCDR_WAIT120]], [0x11, ["SLPOUT", 0, LCDR_WAIT120]],
  [0x20, ["INVOFF", 0, LCDR_SAVEABLE]], [0x21, ["INVON", 0, LCDR_SAVEABLE]],
  [0x26, ["GAMSET", 1, LCDR_SAVEABLE | LCDR_ONEOF]],
  [0x28, ["DISPOFF", 0, 0]], [0x29, ["DISPON", 0, 0]],
  [0x36, ["MADCTL", 1, LCDR_SAVEABLE | LCDR_MIRROR]],
  [0xba, ["DGMEN", 1, LCDR_SAVEABLE | LCDR_ONEOF]],
  [0xc6, ["FRCTRL2", 1, LCDR_SAVEABLE]],
  [0xe0, ["PVGAMCTRL", 14, LCDR_SAVEABLE]], [0xe1, ["NVGAMCTRL", 14, LCDR_SAVEABLE]],
  [0xe2, ["DGMLUTR", 64, LCDR_SAVEABLE]], [0xe3, ["DGMLUTB", 64, LCDR_SAVEABLE]],
]);

/** Ошибка проверки LCD_CMD по белому списку (как на плате) или null. */
export function lcdCmdError(cmd, params = [], flags = 0) {
  if (flags & LCD_FORGET) return null;
  const rule = LCD_WHITELIST.get(cmd);
  if (!rule) return `команда 0x${cmd.toString(16)} не в белом списке`;
  const [name, len, rf] = rule;
  if (params.length !== len) return `${name}: ждали ${len} Б параметров`;
  if ((flags & LCD_SAVE) && !(rf & LCDR_SAVEABLE)) return `${name} не сохраняется`;
  if (rf & LCDR_MIRROR && params[0] & ~LCD_MADCTL_MIRROR) return `${name}: только биты зеркала 0x${LCD_MADCTL_MIRROR.toString(16)}`;
  if (rf & LCDR_ONEOF && !(cmd === 0x26 ? [1, 2, 4, 8] : [0, 4]).includes(params[0])) return `${name}: недопустимое значение`;
  return null;
}

/** LCD_CMD (2 + n Б): cmd, flags (LCD_SAVE / LCD_FORGET), параметры. Вне белого списка — исключение. */
export function lcdCmdPayload(cmd, params = [], flags = 0) {
  const err = lcdCmdError(cmd, params, flags);
  if (err) throw new Error(`LCD_CMD: ${err}`);
  const p = new Uint8Array(2 + params.length);
  p[0] = cmd; p[1] = flags; p.set(params, 2);
  return p;
}

/** INPUT (8 Б, плата → ПК): source, event (EV_*), seq, value. */
export function parseInput(p) {
  const d = view(p);
  return { source: p[0], event: p[1], seq: d.getUint16(2, true), value: d.getUint32(4, true) };
}

/** RESULT (12 Б, плата → ПК): ответ на запрос с frame_id = reqId. */
export function parseResult(p) {
  const d = view(p);
  return { reqId: d.getUint16(0, true), reqType: p[2], status: p[3], arg0: d.getUint32(4, true), arg1: d.getUint32(8, true) };
}

// ---- Связь: запросы выпуска 2.1 и разбор STATE / RESULT / INPUT. Методы добавляются к BaseLink отсюда, чтобы
// выпуск 2.1 оставался одним разделом файла. link.state — последний STATE, link.onState(state) и
// link.onInput(ev) — обработчики страницы (повторы INPUT по seq отброшены) ----
const handleV20 = BaseLink.prototype._handle;
BaseLink.prototype._handle = function (pkt) {
  handleV20.call(this, pkt);
  if (pkt.type === RESULT) {
    const r = parseResult(pkt.payload), key = `${r.reqType}:${r.reqId}`, w = this._resWaiters?.get(key);
    if (w) { this._resWaiters.delete(key); w(r); }
  } else if (pkt.type === STATE) {
    this.state = parseState(pkt.payload);
    this.onState?.(this.state);
  } else if (pkt.type === INPUT) {
    const ev = parseInput(pkt.payload);
    if (ev.seq === this._inputSeq) return;
    this._inputSeq = ev.seq;
    this.onInput?.(ev);
  }
};

Object.assign(BaseLink.prototype, {
  /** Запрос type с ответом RESULT: разобранный RESULT или null (нет ответа за ms). Номер запроса — frame_id. */
  request(type, payload, ms = 1500) {
    this._resWaiters ??= new Map();
    this._reqId = ((this._reqId ?? 0) % 0xffff) + 1;
    const key = `${type}:${this._reqId}`;
    const got = new Promise((resolve) => {
      const t = setTimeout(() => { this._resWaiters.delete(key); resolve(null); }, ms);
      this._resWaiters.set(key, (r) => { clearTimeout(t); resolve(r); });
    });
    return this.sendPacket(type, payload, { frameId: this._reqId }).then(() => got);
  },
  /** Возможность платы по CAPS.features (F_*). */
  has(f) { return hasFeature(this.caps, f); },
  /** Часы платы по часам ПК; null — плата не умеет (нет F_TIME) или не ответила. */
  timeSet(opts) { return this.has(F_TIME) ? this.request(TIME_SET, timeSetPayload(opts)) : Promise.resolve(null); },
  /** Режим и дежурный экран (modeSetPayload). По умолчанию — AUTO и согласие на ACK_SCREEN_RESET. */
  modeSet(opts) { return this.has(F_MODE) ? this.request(MODE_SET, modeSetPayload(opts)) : Promise.resolve(null); },
  backlight(opts) { return this.has(F_BACKLIGHT) ? this.request(BACKLIGHT, backlightPayload(opts)) : Promise.resolve(null); },
  lcdCmd(cmd, params, flags) { return this.has(F_LCD_CMD) ? this.request(LCD_CMD, lcdCmdPayload(cmd, params, flags)) : Promise.resolve(null); },
});
