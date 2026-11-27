// Бенчмарк транспорта анимированных сцен 240x240: доля изменившихся плиток, площадь dirtyRects, RAW565, JPEG (браузерный
// кодер, как encoder.js), сжатие RAW565 кандидатами для прошивки (RLE, QOI565, LZ4, палитра).
import * as sc from "../../../web/scenes.js";  // запуск: python3 -m http.server из корня репозитория, открыть research/redesign-240/bench/

const W = 240, H = 240, FPS = 30, T = 16;
const store = new Map();
const st = { get: (k) => store.get(k) ?? null, set: (k, v) => store.set(k, v) };

const cv = new OffscreenCanvas(W, H), c = cv.getContext("2d", { willReadFrequently: true });
const enc = new OffscreenCanvas(W, H), ec = enc.getContext("2d", { willReadFrequently: true });

const jw = new Worker("./jw.js"); let jid = 0; const jwait = new Map();
jw.onmessage = ({ data }) => { jwait.get(data.id)(data.size); jwait.delete(data.id); };
function jpegSize(px, r, q) {
  const id = ++jid, crop = sc.cropRgba(px, W, r);
  return new Promise((res) => { jwait.set(id, res); jw.postMessage({ id, w: r.w, h: r.h, q, px: crop.buffer }, [crop.buffer]); });
}

// --- кандидаты сжатия RAW565 на плате ---
function words(b) { const n = b.length >> 1, w = new Uint16Array(n); for (let i = 0; i < n; i++) w[i] = (b[2 * i] << 8) | b[2 * i + 1]; return w; }
/** PackBits по 16-битным пикселям: повтор ≥2 — 1 Б + 2 Б; литералы — 1 Б на ≤128 + 2 Б/пикс. */
function rleSize(w) {
  let s = 0, i = 0, lit = 0;
  while (i < w.length) {
    let j = i + 1; while (j < w.length && w[j] === w[i] && j - i < 128) j++;
    if (j - i >= 2) { if (lit) { s += Math.ceil(lit / 128) + lit * 2; lit = 0; } s += 3; i = j; }
    else { lit++; i++; }
  }
  if (lit) s += Math.ceil(lit / 128) + lit * 2;
  return s;
}
/** QOI-подобный для RGB565: индекс 64, run, diff — оценка по правилам QOI (1/2/4 Б на токен, RGB полный — 3 Б). */
function qoiSize(w) {
  const idx = new Uint16Array(64).fill(0xffff); let prev = 0, run = 0, s = 0;
  for (const p of w) {
    if (p === prev) { run++; if (run === 62) { s++; run = 0; } continue; }
    if (run) { s++; run = 0; }
    const h = ((p >> 11) * 3 + ((p >> 5) & 63) * 5 + (p & 31) * 7) & 63;
    if (idx[h] === p) { s += 1; }
    else {
      idx[h] = p;
      const dr = (p >> 11) - (prev >> 11), dg = ((p >> 5) & 63) - ((prev >> 5) & 63), db = (p & 31) - (prev & 31);
      if (dr >= -2 && dr <= 1 && dg >= -2 && dg <= 1 && db >= -2 && db <= 1) s += 1;
      else if (dg >= -32 && dg <= 31 && dr - dg >= -8 && dr - dg <= 7 && db - dg >= -8 && db - dg <= 7) s += 2;
      else s += 3;
    }
    prev = p;
  }
  if (run) s++;
  return s + 8;
}
/** LZ4 block: жадный поиск по хешу 4 байт, точный размер выхода. */
function lz4Size(b) {
  const n = b.length, ht = new Int32Array(1 << 14).fill(-1);
  let s = 0, anchor = 0, i = 0;
  const hash = (p) => ((((b[p] | (b[p + 1] << 8) | (b[p + 2] << 16) | (b[p + 3] << 24)) >>> 0) * 2654435761) >>> 18) & 0x3fff;
  while (i + 12 < n) {
    const h = hash(i), r = ht[h]; ht[h] = i;
    if (r >= 0 && i - r < 65536 && b[r] === b[i] && b[r + 1] === b[i + 1] && b[r + 2] === b[i + 2] && b[r + 3] === b[i + 3]) {
      let m = 4; while (i + m < n - 5 && b[r + m] === b[i + m]) m++;
      const lit = i - anchor;
      s += 1 + (lit >= 15 ? Math.floor((lit - 15) / 255) + 1 : 0) + lit + 2 + (m - 4 >= 15 ? Math.floor((m - 4 - 15) / 255) + 1 : 0);
      i += m; anchor = i;
    } else i++;
  }
  const lit = n - anchor;
  return s + 1 + (lit >= 15 ? Math.floor((lit - 15) / 255) + 1 : 0) + lit;
}
function palSize(w) {
  const u = new Set(w);
  if (u.size <= 2) return { n: u.size, s: Math.ceil(w.length / 8) + 4 };
  if (u.size <= 16) return { n: u.size, s: Math.ceil(w.length / 2) + 32 };
  if (u.size <= 256) return { n: u.size, s: w.length + 512 };
  return { n: u.size, s: w.length * 2 };
}

// --- сценарии: draw(c, t) — t в мс от начала; кадры по 1000/FPS ---
const rnd = (s) => () => ((s = (s * 1664525 + 1013904223) >>> 0) / 4294967296);
const ease = (k) => (k >= 1 ? 1 : 1 - (1 - k) ** 3);
const BG = "#000000", FG = "#ffffff", ACC = "#ffb000", ACC2 = "#4cc2ff";

function bigClock(c, hh, mm, opts = {}) {
  c.fillStyle = BG; c.fillRect(0, 0, W, H);
  c.font = `600 92px system-ui`; c.textBaseline = "alphabetic"; c.textAlign = "center"; c.fillStyle = FG;
  c.fillText(`${hh}:${mm}`, W / 2, 130);
  c.font = "20px system-ui"; c.fillStyle = ACC; c.fillText("пятница, 27 ноября", W / 2, 190);
}

const scenarios = {
  // реальный скин: Крупные цифры с полосой секунд, 2 с — раз в секунду меняется полоса (и двоеточие)
  "clock.big (реальный скин), покой 1/с": { dur: 2000, real: { src: "clock", skin: "big" } },
  // реальный Flip: переворот минуты (360 мс, again=120)
  "clock.flip (реальный скин), переворот": { dur: 600, real: { src: "clock", skin: "flip" }, t0: Date.UTC(2026, 10, 27, 9, 59, 59, 800) },
  // цифры минут «въезжают» снизу за 400 мс (rolling digits), остальное неподвижно
  "часы: роллинг 2 цифр минут (400 мс)": { dur: 500, draw(c, t) {
    bigClock(c, "12", "  ");
    const k = ease(Math.min(1, t / 400)), y = 130;
    c.save(); c.beginPath(); c.rect(124, 40, 110, 110); c.clip();
    c.font = "600 92px system-ui"; c.fillStyle = FG; c.textAlign = "left";
    c.fillText("34", 128, y - k * 100); c.fillText("35", 128, y + 100 - k * 100);
    c.restore();
  } },
  // плавная секундная стрелка аналога, 30 fps
  "аналог: плавная секундная": { dur: 1000, draw(c, t) {
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const cx = 120, cy = 120, r = 110;
    c.strokeStyle = FG; c.lineWidth = 3;
    for (let i = 0; i < 12; i++) { const a = i * Math.PI / 6; c.beginPath(); c.moveTo(cx + Math.sin(a) * r * 0.85, cy - Math.cos(a) * r * 0.85); c.lineTo(cx + Math.sin(a) * r, cy - Math.cos(a) * r); c.stroke(); }
    const hand = (a, len, w, col) => { c.strokeStyle = col; c.lineWidth = w; c.lineCap = "round"; c.beginPath(); c.moveTo(cx, cy); c.lineTo(cx + Math.sin(a) * len, cy - Math.cos(a) * len); c.stroke(); };
    hand(2.1, 60, 7, FG); hand(4.2, 90, 5, FG); hand((12 + t / 1000) * Math.PI / 30, 100, 2, ACC);
  } },
  // эквалайзер: 16 столбиков в нижней половине, 30 fps
  "спектр: 16 столбиков, низ 50%": { dur: 1000, draw(c, t) {
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    c.font = "600 22px system-ui"; c.fillStyle = FG; c.textAlign = "left"; c.fillText("Название трека", 12, 40);
    c.font = "16px system-ui"; c.fillStyle = ACC2; c.fillText("Исполнитель", 12, 64);
    for (let i = 0; i < 16; i++) {
      const v = 0.5 + 0.5 * Math.sin(t / 90 + i * 1.7) * Math.sin(t / 230 + i * 0.6);
      const h = Math.round(10 + v * 100);
      c.fillStyle = i % 2 ? ACC : ACC2; c.fillRect(8 + i * 14, 230 - h, 10, h);
    }
  } },
  // частицы: 30 точек r=3 по всему экрану поверх неподвижных часов
  "частицы: 30 точек поверх часов": { dur: 1000, draw(c, t) {
    bigClock(c, "12", "34");
    const R = rnd(7);
    for (let i = 0; i < 30; i++) {
      const x0 = R() * W, y0 = R() * H, vx = (R() - 0.5) * 60, vy = (R() - 0.5) * 60;
      const x = ((x0 + vx * t / 1000) % W + W) % W, y = ((y0 + vy * t / 1000) % H + H) % H;
      c.fillStyle = i % 3 ? ACC2 : ACC; c.beginPath(); c.arc(x, y, 3, 0, Math.PI * 2); c.fill();
    }
  } },
  // бегущая строка 240x28 внизу, 60 px/с
  "бегущая строка 240×28": { dur: 1000, draw(c, t) {
    bigClock(c, "12", "34");
    c.fillStyle = "#101010"; c.fillRect(0, 206, W, 28);
    c.save(); c.beginPath(); c.rect(0, 206, W, 28); c.clip();
    c.font = "18px system-ui"; c.fillStyle = FG; c.textAlign = "left";
    c.fillText("Сейчас играет: Исполнитель — Очень длинное название трека, которое не влезает", 240 - t * 0.06, 226);
    c.restore();
  } },
  // тост 220×70 выезжает снизу за 320 мс поверх часов
  "уведомление: тост 220×70 выезжает": { dur: 400, draw(c, t) {
    bigClock(c, "12", "34");
    const k = ease(Math.min(1, t / 320)), y = Math.round(240 - k * 80);
    c.fillStyle = "#1c1c1c"; c.fillRect(10, y, 220, 70);
    c.fillStyle = ACC2; c.beginPath(); c.arc(38, y + 35, 18, 0, Math.PI * 2); c.fill();
    c.font = "600 16px system-ui"; c.fillStyle = FG; c.textAlign = "left"; c.fillText("Анна", 64, y + 28);
    c.font = "14px system-ui"; c.fillStyle = "#cfcfcf"; c.fillText("Срочно перезвони, как…", 64, y + 50);
  } },
  // пластинка: диск 200 px вращается (обложка-«шум» в центре) — крупная движущаяся область
  "пластинка 200px вращается": { dur: 1000, draw(c, t) {
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    c.save(); c.translate(120, 120); c.rotate(t / 1000 * Math.PI * 2 * 0.55);
    c.fillStyle = "#111"; c.beginPath(); c.arc(0, 0, 100, 0, Math.PI * 2); c.fill();
    c.strokeStyle = "#2a2a2a"; c.lineWidth = 1; for (let r = 50; r < 100; r += 4) { c.beginPath(); c.arc(0, 0, r, 0, Math.PI * 2); c.stroke(); }
    const R = rnd(3); for (let i = 0; i < 40; i++) { c.fillStyle = `hsl(${R() * 360},70%,50%)`; c.fillRect(-45 + R() * 80, -45 + R() * 80, 10, 10); }
    c.restore();
  } },
  // полный переход между сценами: сдвиг всего экрана за 400 мс
  "переход сцен: сдвиг всего экрана": { dur: 400, draw(c, t) {
    const k = ease(Math.min(1, t / 400));
    c.save(); c.translate(-k * W, 0); bigClock(c, "12", "34"); c.restore();
    c.save(); c.translate(W - k * W, 0);
    c.fillStyle = "#0a0a0a"; c.fillRect(0, 0, W, H);
    c.font = "600 26px system-ui"; c.fillStyle = FG; c.textAlign = "center"; c.fillText("Сейчас играет", 120, 60);
    const R = rnd(5); for (let i = 0; i < 36; i++) { c.fillStyle = `hsl(${R() * 360},60%,45%)`; c.fillRect(60 + (i % 6) * 20, 80 + Math.floor(i / 6) * 20, 20, 20); }
    c.restore();
  } },
};

async function runScenario(name, s) {
  const frames = Math.round(s.dur / (1000 / FPS));
  let scene = null, t0 = s.t0 ?? Date.UTC(2026, 10, 27, 9, 34, 12, 0);
  if (s.real) { scene = new sc.Scene(st); scene.setSource(s.real.src); scene.setSkin(s.real.skin); }
  const draw = (t) => {
    c.save();
    if (scene) scene.draw(c, W, H, t0 + t); else s.draw(c, t);
    c.restore();
    return c.getImageData(0, 0, W, H).data.slice();
  };
  let prev = draw(-1000 / FPS);
  if (scene) prev = draw(-1000 / FPS);  // flip: память скина
  const rows = []; let prev2 = null;
  for (let f = 0; f < frames; f++) {
    const t = f * 1000 / FPS, px = draw(t);
    // плитки
    let tiles = 0;
    const a = new Uint32Array(px.buffer), b = new Uint32Array(prev.buffer);
    for (let ty = 0; ty < H / T; ty++) for (let tx = 0; tx < W / T; tx++) {
      let d = false;
      for (let y = ty * T; y < ty * T + T && !d; y++) for (let x = tx * T; x < tx * T + T; x++) if (a[y * W + x] !== b[y * W + x]) { d = true; break; }
      if (d) tiles++;
    }
    const rects = sc.dirtyRects(px, prev, W, H);
    let area = 0, j80 = 0, j92 = 0, rle = 0, qoi = 0, lz4 = 0, pal = 0, maxCol = 0;
    for (const r of rects) {
      area += r.w * r.h;
      j80 += await jpegSize(px, r, 80) + 28;
      j92 += await jpegSize(px, r, 92) + 28;
      const raw = sc.rgb565(px, W, r, window.DITHER !== false), w = words(raw);
      rle += rleSize(w); qoi += qoiSize(w); lz4 += lz4Size(raw);
      const p = palSize(w); pal += p.s; maxCol = Math.max(maxCol, p.n);
    }
    const bbox = (rs) => { if (!rs.length) return null; const x0 = Math.min(...rs.map((r) => r.x)), y0 = Math.min(...rs.map((r) => r.y)), x1 = Math.max(...rs.map((r) => r.x + r.w)), y1 = Math.max(...rs.map((r) => r.y + r.h)); return { x: x0, y: y0, w: x1 - x0, h: y1 - y0 }; };
    const bb = bbox(rects), jbb = bb ? await jpegSize(px, bb, 80) + 28 : 0;
    // накопленный ущерб относительно кадра f-2 (окно 2: подтверждено то, что ушло 2 кадра назад)
    const r2 = prev2 ? sc.dirtyRects(px, prev2, W, H) : rects, bb2 = bbox(r2);
    const area2 = r2.reduce((s, r) => s + r.w * r.h, 0), jbb2 = bb2 ? await jpegSize(px, bb2, 80) + 28 : 0;
    const full = { x: 0, y: 0, w: W, h: H };
    const f80 = await jpegSize(px, full, 80), f92 = await jpegSize(px, full, 92);
    rows.push({ bbArea: bb ? bb.w * bb.h / (W * H) : 0, jbb, area2: area2 / (W * H), jbb2, tiles: tiles / ((W / T) * (H / T)), rects: rects.length, area: area / (W * H), raw: area * 2, j80, j92, rle, qoi, lz4, pal, maxCol, f80, f92 });
    prev2 = prev; prev = px;
  }
  const changed = rows.filter((r) => r.rects > 0);
  const avg = (k, xs = changed) => xs.length ? xs.reduce((s, r) => s + r[k], 0) / xs.length : 0;
  const max = (k, xs = changed) => xs.reduce((m, r) => Math.max(m, r[k]), 0);
  const kb = (v) => +(v / 1024).toFixed(1);
  return { name, frames, changedFrames: changed.length,
    tilesPct: +(avg("tiles") * 100).toFixed(1), tilesMaxPct: +(max("tiles") * 100).toFixed(1), rects: +avg("rects").toFixed(1),
    areaPct: +(avg("area") * 100).toFixed(1),
    rawKB: kb(avg("raw")), rawMaxKB: kb(max("raw")), j80KB: kb(avg("j80")), j92KB: kb(avg("j92")),
    rleKB: kb(avg("rle")), qoiKB: kb(avg("qoi")), lz4KB: kb(avg("lz4")), palKB: kb(avg("pal")), maxColors: max("maxCol"),
    bbPct: +(avg("bbArea") * 100).toFixed(1), jbbKB: kb(avg("jbb")), area2Pct: +(avg("area2") * 100).toFixed(1), jbb2KB: kb(avg("jbb2")), full80KB: kb(avg("f80", rows)), full92KB: kb(avg("f92", rows)) };
}

export async function run() {
  const out = [];
  for (const [n, s] of Object.entries(scenarios)) out.push(await runScenario(n, s));
  return out;
}
window.benchRun = run;
document.title = "bench ready";
