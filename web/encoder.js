// JPEG-кодирование в Worker: на основном потоке convertToBlob ждёт «простоя» страницы,
// а у фоновой вкладки (пока пользователь смотрит захватываемую) простой и таймеры — раз в секунду.
// Вход: {id, w, h, q, pixels: ArrayBuffer RGBA, maxBytes?, qMin?, s444?, grid?}; выход: {id, jpeg: ArrayBuffer, ms, q, tries}.
// s444 — свой кодер 4:4:4 (ниже, encode444) вместо convertToBlob: Chrome при q < 100 прореживает цвет (4:2:0).
// grid — плата усекает 8 бит до этой сетки (555 — 5 бит во всех каналах): перед JPEG каждый канал ставится в середину
// своего уровня (centerGrid), звон JPEG в несколько единиц не перебрасывает пиксель на соседний уровень.
// maxBytes — подобрать q под размер на том же кадре: JPEG больше maxBytes перекодируется с меньшим q (прогноз по
// наклону ln(размер) от q, уточняется по двум последним попыткам), не ниже qMin и не больше FIT_TRIES кодирований.
// Кадр не выбрасывается и q не «качается» между кадрами. Не влез и при qMin — ответ с jpeg больше maxBytes,
// решает вызывающий. Одно кодирование 240×240 — 0,5–1 мс.
// {id, sleep: мс} — таймер: ответ {id} через sleep мс. В Worker таймеры не урезаются, как у фоновой вкладки
// (раз в секунду, а через ~5 минут скрытия — раз в минуту): так спят сцены и цикл захвата.

// ---------- свой кодер JPEG 4:4:4 ----------
// Свой кодер JPEG baseline 4:4:4 — цвет без прореживания. convertToBlob в Chrome кодирует 4:2:0 при любом q < 100
// (проверено на Chrome 156): Cb и Cr — один на квадрат 2×2, сжаты блоками 8×8 (16×16 пикселей), и белый рядом с
// цветным получает часть цвета — на плате (555/565) это цветные точки у края картинки (esp3:
// docs/c6_pixel_accuracy.md, раздел 10). Здесь Cb и Cr — у каждого пикселя, MCU 8×8.
// Качество — как у libjpeg (jpeg_set_quality): стандартные таблицы квантования Annex K, масштаб от q; Хаффман —
// стандартные таблицы Annex K (без оптимизации: файл на ~5–10 % больше, чем мог бы). Кодирование в два этапа:
// prepare() — цвет и DCT один раз на кадр, encode444(prep, q) — квантование и Хаффман (подбор q под буфер платы не
// пересчитывает DCT). Проверка — web/tests/jpeg444.test.mjs. Модуль без импортов: однофайловая сборка и вшивка в
// start_web.py грузят encoder.js из blob: URL, где относительный import не работает.

const ZIGZAG = new Uint8Array([
  0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5, 12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
  35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51, 58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55,
  62, 63]);  // номер коэффициента (y·8 + x) для k-го в зигзаге

// Таблицы квантования Annex K, в естественном порядке (строки по 8)
const Q_LUM = [16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55, 14, 13, 16, 24, 40, 57, 69, 56,
  14, 17, 22, 29, 51, 87, 80, 62, 18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92,
  49, 64, 78, 87, 103, 121, 120, 101, 72, 92, 95, 98, 112, 100, 103, 99];
const Q_CHR = [17, 18, 24, 47, 99, 99, 99, 99, 18, 21, 26, 66, 99, 99, 99, 99, 24, 26, 56, 99, 99, 99, 99, 99,
  47, 66, 99, 99, 99, 99, 99, 99, ...new Array(32).fill(99)];

// Хаффман Annex K: число кодов длины 1..16 и значения. Таблицы пишутся в DHT, так что декодеру годится любая полная
// таблица; стандартные — чтобы размер был как у libjpeg без оптимизации
const DC_LUM = { bits: [0, 1, 5, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], vals: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] };
const DC_CHR = { bits: [0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], vals: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] };
const AC_LUM = {
  bits: [0, 2, 1, 3, 3, 2, 4, 3, 5, 5, 4, 4, 0, 0, 1, 0x7d],
  vals: [
    0x01, 0x02, 0x03, 0x00, 0x04, 0x11, 0x05, 0x12, 0x21, 0x31, 0x41, 0x06, 0x13, 0x51, 0x61, 0x07, 0x22, 0x71, 0x14, 0x32,
    0x81, 0x91, 0xa1, 0x08, 0x23, 0x42, 0xb1, 0xc1, 0x15, 0x52, 0xd1, 0xf0, 0x24, 0x33, 0x62, 0x72, 0x82, 0x09, 0x0a, 0x16,
    0x17, 0x18, 0x19, 0x1a, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x43, 0x44, 0x45,
    0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69,
    0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92, 0x93, 0x94,
    0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6,
    0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7, 0xd8,
    0xd9, 0xda, 0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8,
    0xf9, 0xfa],
};
const AC_CHR = {
  bits: [0, 2, 1, 2, 4, 4, 3, 4, 7, 5, 4, 4, 0, 1, 2, 0x77],
  vals: [
    0x00, 0x01, 0x02, 0x03, 0x11, 0x04, 0x05, 0x21, 0x31, 0x06, 0x12, 0x41, 0x51, 0x07, 0x61, 0x71, 0x13, 0x22, 0x32, 0x81,
    0x08, 0x14, 0x42, 0x91, 0xa1, 0xb1, 0xc1, 0x09, 0x23, 0x33, 0x52, 0xf0, 0x15, 0x62, 0x72, 0xd1, 0x0a, 0x16, 0x24, 0x34,
    0xe1, 0x25, 0xf1, 0x17, 0x18, 0x19, 0x1a, 0x26, 0x27, 0x28, 0x29, 0x2a, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x43, 0x44,
    0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68,
    0x69, 0x6a, 0x73, 0x74, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8a, 0x92,
    0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0x99, 0x9a, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb2, 0xb3, 0xb4,
    0xb5, 0xb6, 0xb7, 0xb8, 0xb9, 0xba, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xca, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6,
    0xd7, 0xd8, 0xd9, 0xda, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8,
    0xf9, 0xfa],
};
export const HUFF_TABLES = { DC_LUM, DC_CHR, AC_LUM, AC_CHR };  // для теста полноты

/** Коды Хаффмана (Annex C): code[v], len[v] для значения v. */
function buildCodes({ bits, vals }) {
  const code = new Uint16Array(256), len = new Uint8Array(256);
  let c = 0, k = 0;
  for (let l = 1; l <= 16; l++) {
    for (let i = 0; i < bits[l - 1]; i++) { code[vals[k]] = c++; len[vals[k++]] = l; }
    c <<= 1;
  }
  return { code, len };
}
const H = { dcL: buildCodes(DC_LUM), dcC: buildCodes(DC_CHR), acL: buildCodes(AC_LUM), acC: buildCodes(AC_CHR) };

// DCT 8×8 (точное определение — dctRef): F(u, v) = c(u)·c(v)/4 · ΣΣ f(x, y)·cos((2x+1)uπ/16)·cos((2y+1)vπ/16),
// c(0) = 1/√2. Считается быстрым AAN (libjpeg jfdctflt.c: 5 умножений на 8 точек вместо 64), его выход больше
// точного в AAN[u]·AAN[v]·8 раз — делится в DCT_SCALE
const AAN = [1, 1.387039845, 1.306562965, 1.175875602, 1, 0.785694958, 0.5411961, 0.275899379];
const DCT_SCALE = Float64Array.from({ length: 64 }, (_, k) => 1 / (AAN[k >> 3] * AAN[k & 7] * 8));

/** AAN по 8 точкам d[o], d[o+s], … d[o+7s] на месте. */
function aan8(d, o, s) {
  const d0 = d[o], d1 = d[o + s], d2 = d[o + 2 * s], d3 = d[o + 3 * s];
  const d4 = d[o + 4 * s], d5 = d[o + 5 * s], d6 = d[o + 6 * s], d7 = d[o + 7 * s];
  const t0 = d0 + d7, t7 = d0 - d7, t1 = d1 + d6, t6 = d1 - d6, t2 = d2 + d5, t5 = d2 - d5, t3 = d3 + d4, t4 = d3 - d4;
  let t10 = t0 + t3, t13 = t0 - t3, t11 = t1 + t2, t12 = t1 - t2;
  d[o] = t10 + t11;
  d[o + 4 * s] = t10 - t11;
  const z1 = (t12 + t13) * 0.707106781;
  d[o + 2 * s] = t13 + z1;
  d[o + 6 * s] = t13 - z1;
  t10 = t4 + t5; t11 = t5 + t6; t12 = t6 + t7;
  const z5 = (t10 - t12) * 0.382683433, z2 = 0.5411961 * t10 + z5, z4 = 1.306562965 * t12 + z5, z3 = t11 * 0.707106781;
  const z11 = t7 + z3, z13 = t7 - z3;
  d[o + 5 * s] = z13 + z2;
  d[o + 3 * s] = z13 - z2;
  d[o + s] = z11 + z4;
  d[o + 7 * s] = z11 - z4;
}

/** DCT блока f (64, строки по 8) в out[o + v·8 + u] — точные коэффициенты; f портится. */
function dct8x8(f, out, o) {
  for (let y = 0; y < 64; y += 8) aan8(f, y, 1);  // строки
  for (let x = 0; x < 8; x++) aan8(f, x, 8);      // столбцы
  for (let k = 0; k < 64; k++) out[o + k] = f[k] * DCT_SCALE[k];
}

/** Эталон DCT по определению — для теста быстрого. */
export function dctRef(f) {
  const c = (u) => (u ? 1 : Math.SQRT1_2), out = new Float64Array(64);
  for (let v = 0; v < 8; v++)
    for (let u = 0; u < 8; u++) {
      let s = 0;
      for (let y = 0; y < 8; y++)
        for (let x = 0; x < 8; x++)
          s += f[y * 8 + x] * Math.cos(((2 * x + 1) * u * Math.PI) / 16) * Math.cos(((2 * y + 1) * v * Math.PI) / 16);
      out[v * 8 + u] = (c(u) * c(v) * s) / 4;
    }
  return out;
}
export function dctFast(f) { const out = new Float64Array(64); dct8x8(Float64Array.from(f), out, 0); return out; }

/** Таблица квантования для q (1–100) — как jpeg_set_quality в libjpeg (force_baseline: не больше 255). */
export function quantTable(base, q) {
  q = Math.max(1, Math.min(100, Math.round(q)));
  const s = q < 50 ? 5000 / q : 200 - 2 * q;
  return base.map((v) => Math.max(1, Math.min(255, Math.floor((v * s + 50) / 100))));
}

/** Цвет и DCT кадра RGBA w×h: Float32Array коэффициентов (блоки Y, Cb, Cr по очереди, MCU слева направо, сверху вниз).
 *  Края кадра не кратны 8 — повтор последнего пикселя. */
export function prepare(rgba, w, h) {
  const bw = (w + 7) >> 3, bh = (h + 7) >> 3, out = new Float32Array(bw * bh * 3 * 64);
  const blk = [new Float64Array(64), new Float64Array(64), new Float64Array(64)];
  let o = 0;
  for (let by = 0; by < bh; by++) {
    for (let bx = 0; bx < bw; bx++) {
      for (let y = 0; y < 8; y++) {
        const sy = Math.min(h - 1, by * 8 + y);
        for (let x = 0; x < 8; x++) {
          const i = (sy * w + Math.min(w - 1, bx * 8 + x)) * 4, r = rgba[i], g = rgba[i + 1], b = rgba[i + 2], k = y * 8 + x;
          blk[0][k] = 0.299 * r + 0.587 * g + 0.114 * b - 128;
          blk[1][k] = -0.168735892 * r - 0.331264108 * g + 0.5 * b;
          blk[2][k] = 0.5 * r - 0.418687589 * g - 0.081312411 * b;
        }
      }
      for (const f of blk) {
        dct8x8(f, out, o);
        o += 64;
      }
    }
  }
  return { w, h, bw, bh, coef: out };
}

class BitWriter {
  constructor(n) { this.buf = new Uint8Array(n); this.n = 0; this.acc = 0; this.bits = 0; }
  byte(b) {
    if (this.n + 2 > this.buf.length) { const nb = new Uint8Array(this.buf.length * 2); nb.set(this.buf); this.buf = nb; }
    this.buf[this.n++] = b;
  }
  bytes(a) { for (const b of a) this.byte(b); }
  put(code, len) {  // старшими битами вперёд; 0xFF в данных — 0xFF 0x00
    this.acc = (this.acc << len) | code;
    this.bits += len;
    while (this.bits >= 8) {
      const b = (this.acc >>> (this.bits - 8)) & 0xff;
      this.byte(b);
      if (b === 0xff) this.byte(0);
      this.bits -= 8;
    }
    this.acc &= (1 << this.bits) - 1;
  }
  flush() { if (this.bits) this.put((1 << (8 - this.bits)) - 1, 8 - this.bits); }  // добить единицами
}

const nbits = (v) => (v ? 32 - Math.clz32(v < 0 ? -v : v) : 0);

function marker(wr, m, payload) {
  wr.byte(0xff); wr.byte(m);
  wr.byte((payload.length + 2) >> 8); wr.byte((payload.length + 2) & 0xff);
  wr.bytes(payload);
}
const dht = (cls, id, t) => [(cls << 4) | id, ...t.bits, ...t.vals];

/** JPEG из prepare() с качеством q: Uint8Array. */
export function encode444(prep, q) {
  const qt = [quantTable(Q_LUM, q), quantTable(Q_CHR, q)];
  const inv = qt.map((t) => Float64Array.from(t, (v) => 1 / v));
  const { w, h, bw, bh, coef } = prep;
  const wr = new BitWriter(Math.max(4096, (w * h) >> 1));
  wr.byte(0xff); wr.byte(0xd8);  // SOI
  marker(wr, 0xe0, [0x4a, 0x46, 0x49, 0x46, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0]);  // JFIF 1.1
  marker(wr, 0xdb, [0, ...Array.from(ZIGZAG, (k) => qt[0][k]), 1, ...Array.from(ZIGZAG, (k) => qt[1][k])]);
  marker(wr, 0xc0, [8, h >> 8, h & 0xff, w >> 8, w & 0xff, 3, 1, 0x11, 0, 2, 0x11, 1, 3, 0x11, 1]);  // SOF0, все 1×1
  marker(wr, 0xc4, [...dht(0, 0, DC_LUM), ...dht(1, 0, AC_LUM), ...dht(0, 1, DC_CHR), ...dht(1, 1, AC_CHR)]);
  marker(wr, 0xda, [3, 1, 0x00, 2, 0x11, 3, 0x11, 0, 63, 0]);  // SOS
  const pred = [0, 0, 0], zz = new Int32Array(64);
  for (let b = 0, o = 0; b < bw * bh; b++) {
    for (let c = 0; c < 3; c++, o += 64) {
      const t = inv[c ? 1 : 0], dc = c ? H.dcC : H.dcL, ac = c ? H.acC : H.acL;
      for (let k = 0; k < 64; k++) { const n = ZIGZAG[k]; zz[k] = Math.round(coef[o + n] * t[n]); }
      const diff = zz[0] - pred[c];
      pred[c] = zz[0];
      const dn = nbits(diff);
      wr.put(dc.code[dn], dc.len[dn]);
      if (dn) wr.put(diff < 0 ? (diff - 1) & ((1 << dn) - 1) : diff, dn);
      let run = 0;
      for (let k = 1; k < 64; k++) {
        const v = zz[k];
        if (!v) { run++; continue; }
        while (run > 15) { wr.put(ac.code[0xf0], ac.len[0xf0]); run -= 16; }
        const n = nbits(v), s = (run << 4) | n;
        wr.put(ac.code[s], ac.len[s]);
        wr.put(v < 0 ? (v - 1) & ((1 << n) - 1) : v, n);
        run = 0;
      }
      if (run) wr.put(ac.code[0], ac.len[0]);  // EOB
    }
  }
  wr.flush();
  wr.byte(0xff); wr.byte(0xd9);  // EOI
  return wr.buf.slice(0, wr.n);
}

// ---------- середина уровня платы ----------
// Плата 555 без дизера усекает канал до 5 бит: уровень l — значения 8l … 8l+7. Цвет у края окна (120 = 8·15) от
// звона JPEG на −1 уходит на уровень ниже — мелкие точки на ровном цветном у текста и деталей. В середине (8l+4)
// запас ±4. Крайние уровни — 0 и 255: выброс за край декодер обрезает, запас там и так 8. На экране цвет тот же
// (плата показала бы тот же уровень). Модель (esp3 docs/c6_pixel_accuracy.md, раздел 11): точек дальше 3 px от края
// на 50–80 % меньше, у края — на треть–половину, JPEG на ~1 % больше. Только для платы без дизера: с дизером середина
// уровня рассыпалась бы в узор.
const CENTER5 = Uint8Array.from({ length: 256 }, (_, v) => {
  const l = v >> 3;
  return l === 31 ? 255 : l === 0 ? 0 : l * 8 + 4;
});

/** Каналы RGB кадра RGBA — в середину уровней сетки (555) на месте. */
export function centerGrid(px) {
  for (let i = 0; i < px.length; i += 4) {
    px[i] = CENTER5[px[i]];
    px[i + 1] = CENTER5[px[i + 1]];
    px[i + 2] = CENTER5[px[i + 2]];
  }
  return px;
}

// ---------- Worker ----------

let canvas = null, ctx = null;
let queue = Promise.resolve();  // кодирования по очереди: canvas один на все
const FIT_TRIES = 5, FIT_K = 0.025, FIT_MARGIN = 0.97;

const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

async function encode({ id, w, h, q, pixels, maxBytes = 0, qMin = 30, s444 = false, grid = 0 }) {
  const t0 = performance.now();
  if (grid === 555) centerGrid(new Uint8Array(pixels));
  let enc;
  if (s444) {
    const prep = prepare(new Uint8Array(pixels), w, h);  // цвет и DCT — один раз, подбор q их не повторяет
    enc = async (qq) => encode444(prep, qq);
  } else {
    if (!canvas || canvas.width !== w || canvas.height !== h) {
      canvas = new OffscreenCanvas(w, h);
      ctx = canvas.getContext("2d", { willReadFrequently: true });
    }
    ctx.putImageData(new ImageData(new Uint8ClampedArray(pixels), w, h), 0, 0);
    enc = async (qq) => new Uint8Array(await (await canvas.convertToBlob({ type: "image/jpeg", quality: qq / 100 })).arrayBuffer());
  }
  let jpg = await enc(q), tries = 1, k = FIT_K;
  while (maxBytes > 0 && jpg.length > maxBytes && q > qMin && tries < FIT_TRIES) {
    const qn = clamp(Math.floor(q - Math.log(jpg.length / (maxBytes * FIT_MARGIN)) / k), qMin, q - 1);
    const b = await enc(qn);
    tries++;
    if (b.length < jpg.length) k = clamp(Math.log(jpg.length / b.length) / (q - qn), 0.008, 0.06);  // наклон этого кадра
    jpg = b; q = qn;
  }
  const jpeg = jpg.buffer.byteLength === jpg.length ? jpg.buffer : jpg.slice().buffer;
  self.postMessage({ id, jpeg, ms: performance.now() - t0, q, tries }, [jpeg]);
}

// В Worker; в node (тесты) self нет — модуль только отдаёт кодер
if (typeof self !== "undefined") {
  self.onmessage = ({ data }) => {
    if (data.sleep !== undefined) { setTimeout(() => self.postMessage({ id: data.id }), data.sleep); return; }
    queue = queue.then(() => encode(data)).catch((e) => self.postMessage({ id: data.id, error: String(e) }));
  };
}
