// Часы 240×240 — живые циферблаты (стенд).
// API стенда: SCENES.push({ id, group, name, desc, fps, draw(ctx, t, S, mem) }); t — мс с запуска, S.now — Date.
// Всё в одной IIFE: вверху общие хелперы (перенести в web/scenes.js как модульные функции), ниже — сцены,
// у каждой палитра — константами в начале. Каждый кадр рисуется целиком.
(() => {
"use strict";
const W = 240, H = 240, TAU = Math.PI * 2, DAY = 86400000, RAD = Math.PI / 180;
const SANS = 'system-ui, -apple-system, "Segoe UI", sans-serif';
const SERIF = 'Georgia, "Times New Roman", serif';
const G1 = "Часы — переработка", G2 = "Часы — новые";
const BG = "#000000";

// ================= общие хелперы =================

const clamp = (v, a = 0, b = 1) => Math.max(a, Math.min(b, v));
const lerp = (a, b, k) => a + (b - a) * k;
const P2 = (n) => String(n).padStart(2, "0");
/** Сглаживания: k 0..1 -> 0..1 (back и spring перелетают и возвращаются). */
const E = {
  out: (k) => 1 - (1 - k) ** 3,
  inOut: (k) => (k < 0.5 ? 4 * k * k * k : 1 - (-2 * k + 2) ** 3 / 2),
  back: (k) => 1 + 2.70158 * (k - 1) ** 3 + 1.70158 * (k - 1) ** 2,
  spring: (k) => (k >= 1 ? 1 : 1 - Math.exp(-7 * k) * Math.cos(9 * k)),
  bounce: (k) => {
    const n = 7.5625, d = 2.75;
    if (k < 1 / d) return n * k * k;
    if (k < 2 / d) return n * (k -= 1.5 / d) * k + 0.75;
    if (k < 2.5 / d) return n * (k -= 2.25 / d) * k + 0.9375;
    return n * (k -= 2.625 / d) * k + 0.984375;
  },
};
/** Детерминированный «случай» 0..1 от целого: звёзды, окна, пузыри не прыгают между кадрами. */
const hash = (n) => { let x = Math.imul((n | 0) ^ 0x9e3779b9, 0x85ebca6b); x ^= x >>> 13; x = Math.imul(x, 0xc2b2ae35); x ^= x >>> 16; return (x >>> 0) / 4294967296; };

/** Переход значения: при смене запоминает прежнее (p) и момент (t0). prog — доля 0..1 за dur мс после delay. */
function track(mem, key, v, t) {
  const m = (mem[key] ??= { v, p: v, t0: -1e9 });
  if (m.v !== v) { m.p = m.v; m.v = v; m.t0 = t; }
  return m;
}
const prog = (m, t, dur, delay = 0) => clamp((t - m.t0 - delay) / dur);

// ---------- цвет ----------
const rgb = (h) => { const n = parseInt(h.slice(1), 16); return [n >> 16, (n >> 8) & 255, n & 255]; };
const hex = (a) => "#" + a.map((v) => Math.round(clamp(v, 0, 255)).toString(16).padStart(2, "0")).join("");
const mix = (a, b, k) => { const x = rgb(a), y = rgb(b); return hex(x.map((v, i) => v + (y[i] - v) * k)); };
/** Довести цвет до «одного канала 255» — такие не плывут на панели. */
const vivid = (h) => { const x = rgb(h), m = Math.max(...x, 1); return hex(x.map((v) => (v * 255) / m)); };
const vmix = (a, b, k) => vivid(mix(a, b, k));
const rgba = (h, a) => `rgba(${rgb(h).join(",")},${a})`;

// ---------- солнце и луна (как в web/scenes.js) ----------
const LAT = 55.75, LON = 37.62;
function sunTimes(ms, lat, lon) {
  const mid = new Date(ms); mid.setHours(12, 0, 0, 0);
  const n = Math.round(mid.getTime() / DAY + 2440587.5 - 2451545 + lon / 360), js = n - lon / 360;
  const M = (357.5291 + 0.98560028 * js) % 360;
  const C = 1.9148 * Math.sin(M * RAD) + 0.02 * Math.sin(2 * M * RAD) + 0.0003 * Math.sin(3 * M * RAD);
  const L = (M + C + 180 + 102.9372) % 360;
  const jt = js + 0.0053 * Math.sin(M * RAD) - 0.0069 * Math.sin(2 * L * RAD);
  const dec = Math.asin(Math.sin(L * RAD) * Math.sin(23.4397 * RAD));
  const cosW = (Math.sin(-0.833 * RAD) - Math.sin(lat * RAD) * Math.sin(dec)) / (Math.cos(lat * RAD) * Math.cos(dec));
  const toMs = (j) => Math.round((j + 2451545 - 2440587.5) * DAY), noon = toMs(jt);
  const noonElev = 90 - Math.abs(lat - dec / RAD);
  if (cosW < -1) return { polar: "day", noon, noonElev };
  if (cosW > 1) return { polar: "night", noon, noonElev };
  const w = Math.acos(cosW) / RAD / 360;
  return { rise: toMs(jt - w), noon, set: toMs(jt + w), noonElev };
}
function moonPhase(ms) { const p = ((ms / DAY + 2440587.5 - 2451550.26) / 29.530588853) % 1; return p < 0 ? p + 1 : p; }
function drawMoon(c, x, y, r, p, color) {
  c.strokeStyle = color; c.lineWidth = 1;
  c.beginPath(); c.arc(x, y, r, 0, TAU); c.stroke();
  const k = Math.cos(TAU * p), right = p < 0.5;
  if ((1 - k) / 2 < 0.02) return;
  c.fillStyle = color; c.beginPath();
  c.arc(x, y, r, -Math.PI / 2, Math.PI / 2, !right);
  c.ellipse(x, y, Math.max(0.01, r * Math.abs(k)), r, 0, Math.PI / 2, -Math.PI / 2, right ? k > 0 : k <= 0);
  c.fill();
}

/** Положение солнца: e ≈ «высота» −1..1 (0 — горизонт, 1 — полдень, −1 — полночь), f — доля светового дня. */
function solar(ms) {
  const s = sunTimes(ms, LAT, LON);
  if (s.polar) return { e: s.polar === "day" ? 0.6 : -0.6, s, f: null };
  if (ms >= s.rise && ms <= s.set) { const f = (ms - s.rise) / (s.set - s.rise); return { e: Math.sin(Math.PI * f), s, f }; }
  const a = ms > s.set ? s.set : sunTimes(ms - DAY, LAT, LON).set ?? s.set - DAY;
  const b = ms > s.set ? sunTimes(ms + DAY, LAT, LON).rise ?? s.rise + DAY : s.rise;
  return { e: -Math.sin(Math.PI * (ms - a) / (b - a)), s, f: null };
}

/** «Хронопалитра»: акцент следует за небом. Ключи по высоте солнца; все цвета — с одним каналом 255.
 *  acc — главный акцент, acc2 — парный, ink — «белый», ночью уходит в лунный, night 0..1. */
const SKY_KEYS = [
  [-1, "#5a4bff", "#00d8ff"],   // ночь — индиго
  [-0.3, "#8c4bff", "#00d8ff"], // поздние сумерки — фиолет
  [-0.1, "#ff3d8e", "#8c5cff"], // синий час — роза
  [0, "#ff5a1e", "#ff3d8e"],    // восход/закат — киноварь
  [0.22, "#ffa200", "#ff4a4a"], // золотой час
  [0.5, "#00ccff", "#ffb000"],  // день — небо
  [1, "#00ccff", "#ffb000"],
];
const chronoCache = { key: -1, v: null };
function chrono(ms) {
  const key = Math.floor(ms / 20000);
  if (chronoCache.key === key) return chronoCache.v;
  const { e } = solar(ms);
  let i = 0;
  while (i < SKY_KEYS.length - 2 && e > SKY_KEYS[i + 1][0]) i++;
  const [e0, a0, b0] = SKY_KEYS[i], [e1, a1, b1] = SKY_KEYS[i + 1], k = clamp((e - e0) / (e1 - e0));
  const night = clamp(-e / 0.3), acc = vmix(a0, a1, k);
  chronoCache.key = key;
  return (chronoCache.v = { e, acc, acc2: vmix(b0, b1, k), night, ink: vmix("#ffffff", acc, night * 0.3) });
}

// ---------- даты по-русски ----------
const WD = ["воскресенье", "понедельник", "вторник", "среда", "четверг", "пятница", "суббота"];
const WD2 = ["вс", "пн", "вт", "ср", "чт", "пт", "сб"];
const MON = ["января", "февраля", "марта", "апреля", "мая", "июня", "июля", "августа", "сентября", "октября", "ноября", "декабря"];
const MON3 = ["янв", "фев", "мар", "апр", "мая", "июн", "июл", "авг", "сен", "окт", "ноя", "дек"];
const dateLong = (d) => `${WD[d.getDay()]}, ${d.getDate()} ${MON[d.getMonth()]}`;
const hm = (ms) => { const d = new Date(ms); return `${P2(d.getHours())}:${P2(d.getMinutes())}`; };

/** Текст по центру/краю; кегль уменьшается, чтобы влезть в maxW. */
function text(c, s, x, y, px, color, { w = 600, fam = SANS, align = "center", maxW = 228, italic = false } = {}) {
  const f = (p) => `${italic ? "italic " : ""}${w} ${p}px ${fam}`;
  c.font = f(px);
  const tw = c.measureText(s).width;
  if (tw > maxW) c.font = f(Math.floor((px * maxW) / tw));
  c.fillStyle = color; c.textAlign = align; c.textBaseline = "alphabetic";
  c.fillText(s, x, y);
}

// ---------- «Нить»: однолинейные векторные цифры ----------
// Каждая цифра — одна линия из N точек, равномерно по длине: их можно морфить точка в точку,
// рассыпать на частицы, рисовать проволокой (nixie) или точками (радар). Ширина знака — GW высоты.
const GW = 0.6, GN = 72;
const GLYPH = (() => {
  const D = RAD, arc = (cx, cy, rx, ry, a0, a1, n = 24) =>
    Array.from({ length: n + 1 }, (_, i) => { const a = (a0 + ((a1 - a0) * i) / n) * D; return [cx + rx * Math.cos(a), cy + ry * Math.sin(a)]; });
  const raw = {
    0: arc(0.3, 0.5, 0.28, 0.48, -90, 270, 48),
    1: [[0.1, 0.22], [0.36, 0.02], [0.36, 0.98]],
    2: [...arc(0.3, 0.27, 0.26, 0.25, 198, 385), [0.03, 0.98], [0.58, 0.98]],
    3: [...arc(0.29, 0.255, 0.235, 0.235, 205, 450), ...arc(0.29, 0.735, 0.275, 0.255, -90, 160)],
    4: [[0.46, 0.98], [0.46, 0.02], [0.02, 0.68], [0.6, 0.68]],
    5: [[0.55, 0.02], [0.12, 0.02], [0.08, 0.47], ...arc(0.3, 0.68, 0.27, 0.3, -140, 155, 28)],
    6: [...arc(0.33, 0.52, 0.29, 0.5, -55, -180, 18), ...arc(0.3, 0.73, 0.27, 0.25, 180, -180, 30)],
    7: [[0.02, 0.02], [0.58, 0.02], [0.2, 0.98]],
    8: [...arc(0.3, 0.255, 0.22, 0.23, 90, 450, 30), ...arc(0.3, 0.735, 0.27, 0.255, -90, 270, 30)],
  };
  raw[9] = raw[6].map(([x, y]) => [GW - x, 1 - y]).reverse();
  const resample = (pts) => {
    const L = [0];
    for (let i = 1; i < pts.length; i++) L.push(L[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]));
    const tot = L[L.length - 1], out = [];
    for (let i = 0, j = 0; i < GN; i++) {
      const s = (tot * i) / (GN - 1);
      while (j < pts.length - 2 && L[j + 1] < s) j++;
      const k = (s - L[j]) / (L[j + 1] - L[j] || 1);
      out.push([lerp(pts[j][0], pts[j + 1][0], k), lerp(pts[j][1], pts[j + 1][1], k)]);
    }
    return out;
  };
  const g = {};
  for (const d in raw) g[d] = resample(raw[d]);
  return g;
})();
const morph = (a, b, k) => a.map((p, i) => [lerp(p[0], b[i][0], k), lerp(p[1], b[i][1], k)]);
function glyphPath(c, pts, x, y, h, sx = 1) {
  c.beginPath();
  for (let i = 0; i < pts.length; i++) { const X = x + pts[i][0] * h * sx, Y = y + pts[i][1] * h; i ? c.lineTo(X, Y) : c.moveTo(X, Y); }
}
function strokeGlyph(c, pts, x, y, h, lw, color, sx = 1) {
  glyphPath(c, pts, x, y, h, sx);
  c.lineWidth = lw; c.strokeStyle = color; c.lineCap = "round"; c.lineJoin = "round"; c.stroke();
}

// ---------- 7 сегментов и матрица 5×7 ----------
const SEGS = ["abcdef", "bc", "abdeg", "abcdg", "bcfg", "acdfg", "acdefg", "abc", "abcdefg", "abcdfg"];
/** Путь сегмента s цифры в (x, y, w, h), толщина t: шестигранники, концы сходятся в углах. */
function segPath(c, s, x, y, w, h, t) {
  const L = x + t / 2, R = x + w - t / 2, T = y + t / 2, M = y + h / 2, B = y + h - t / 2, g = Math.max(0.8, t * 0.14), q = t / 2;
  const hz = (x1, x2, yy) => { c.moveTo(x1, yy); c.lineTo(x1 + q, yy - q); c.lineTo(x2 - q, yy - q); c.lineTo(x2, yy); c.lineTo(x2 - q, yy + q); c.lineTo(x1 + q, yy + q); c.closePath(); };
  const vt = (xx, y1, y2) => { c.moveTo(xx, y1); c.lineTo(xx + q, y1 + q); c.lineTo(xx + q, y2 - q); c.lineTo(xx, y2); c.lineTo(xx - q, y2 - q); c.lineTo(xx - q, y1 + q); c.closePath(); };
  c.beginPath();
  ({ a: () => hz(L + g, R - g, T), g: () => hz(L + g, R - g, M), d: () => hz(L + g, R - g, B), f: () => vt(L, T + g, M - g),
     b: () => vt(R, T + g, M - g), e: () => vt(L, M + g, B - g), c: () => vt(R, M + g, B - g) })[s]();
}
const DOTS = {
  0: "01110 10001 10011 10101 11001 10001 01110", 1: "00100 01100 00100 00100 00100 00100 01110",
  2: "01110 10001 00001 00010 00100 01000 11111", 3: "11111 00010 00100 00010 00001 10001 01110",
  4: "00010 00110 01010 10010 11111 00010 00010", 5: "11111 10000 11110 00001 00001 10001 01110",
  6: "00110 01000 10000 11110 10001 10001 01110", 7: "11111 00001 00010 00100 01000 01000 01000",
  8: "01110 10001 10001 01110 10001 10001 01110", 9: "01110 10001 10001 01111 00001 00010 01100",
};
/** Горящие клетки [col, row] строки цифр от (col0, row0); шаг знака — 6 колонок. */
function dotCells(str, col0 = 0, row0 = 0) {
  const out = [];
  [...str].forEach((ch, n) => DOTS[ch].split(" ").forEach((row, j) => [...row].forEach((v, i) => { if (v === "1") out.push([col0 + n * 6 + i, row0 + j]); })));
  return out;
}

// ================= переработка =================

// ---- Барабан (бывш. «Крупные цифры») ----
SCENES.push({
  id: "roll", group: G1, name: "Барабан", fps: 30,
  desc: "Крупные цифры на барабане: новая цифра выкатывается снизу с перелётом, перенос разряда бежит справа налево; двоеточие вспыхивает на каждой секунде, секунды — шкала из 60 рисок. Покой ~1–3% экрана раз в секунду, смена минуты — столбик цифры на 0,6 с.",
  draw(c, t, S, mem) {
    const d = S.now, P = chrono(+d), ms = d.getMilliseconds(), sec = d.getSeconds();
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    c.font = `800 100px ${SANS}`;
    let cw = 0;
    for (const ch of "0123456789") cw = Math.max(cw, c.measureText(ch).width);
    const px = Math.floor((100 * 226) / (cw * 0.94 * 4 + 22)), cell = (cw * 0.94 * px) / 100, colon = 0.22 * px;
    c.font = `800 ${px}px ${SANS}`;
    const cap = c.measureText("0").actualBoundingBoxAscent, base = Math.round(122 + cap / 2), x0 = (W - cell * 4 - colon) / 2;
    const xs = [x0, x0 + cell, x0 + 2 * cell + colon, x0 + 3 * cell + colon], s = P2(d.getHours()) + P2(d.getMinutes()), roll = px * 0.9;
    c.textAlign = "center"; c.textBaseline = "alphabetic"; c.fillStyle = P.ink;
    for (let i = 0; i < 4; i++) {
      const m = track(mem, "d" + i, s[i], t), k = prog(m, t, 640, (3 - i) * 90), cx = xs[i] + cell / 2;
      if (k >= 1 || m.p === m.v) { c.fillText(m.v, cx, base); continue; }
      c.save(); c.beginPath(); c.rect(xs[i] - 3, base - cap - 3, cell + 6, cap + 6); c.clip();  // окно барабана — ровно по цифре
      c.fillText(m.p, cx, base - roll * E.inOut(clamp(k * 1.25)));
      c.fillText(m.v, cx, base + roll * (1 - E.back(k)));
      c.restore();
    }
    const f = Math.exp(-ms / 240), ccx = x0 + 2 * cell + colon / 2, r = px * 0.06 * (1 + 0.15 * f);
    c.fillStyle = vmix(P.acc, "#ffffff", f * 0.75);
    for (const fy of [0.28, 0.72]) { c.beginPath(); c.arc(ccx, base - cap * fy, r, 0, TAU); c.fill(); }
    text(c, dateLong(d), 120, 42, 17, P.acc, { maxW: 216 });
    // секунды: прошедшие — риски, будущие — точки, текущая растёт; на :00 шкала сворачивается
    const tx0 = 30, ty = 210, fold = sec === 0 ? 59 * (1 - E.out(clamp(ms / 450))) : 0;
    for (let i = 0; i < 60; i++) {
      const x = tx0 + i * 3;
      if (i === sec) { const hh = 7 + 9 * E.back(clamp(ms / 220)); c.fillStyle = P.ink; c.fillRect(x, ty - hh, 2, hh); continue; }
      c.fillStyle = P.acc;
      if (i < sec || (i > 0 && i < fold)) c.fillRect(x, ty - 7, 2, 7);
      else c.fillRect(x, ty - (i % 5 ? 2 : 4), 2, i % 5 ? 2 : 4);
    }
  },
});

// ---- ВЛИ (бывш. «7-сегмент»): вакуумно-люминесцентный индикатор ----
SCENES.push({
  id: "vfd", group: G1, name: "ВЛИ", fps: 30,
  desc: "Вакуумно-люминесцентный индикатор: каждый сегмент живёт сам — загорается со вспышкой, гаснет с послесвечением люминофора; сетка-катод и нити накала, погашенное — пунктиром. Покой — только секунды (~4% экрана), смена минуты ~10% на 0,5 с.",
  draw(c, t, S, mem) {
    const ON = "#00ffd0", FLASH = "#e0fff8", GLOW = "rgba(0,255,208,0.75)", GHOST = "#00ffd0";
    const d = S.now, ms = d.getMilliseconds();
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    c.save();
    c.transform(1, 0, -0.07, 1, 0.07 * 120, 0);
    const digit = (key, ch, x, y, w, h, th, glow) => {
      const lit = ch == null ? "" : SEGS[ch], st = (mem[key] ??= {});
      for (const s of "abcdefg") {
        const want = lit.includes(s), o = (st[s] ??= { on: want, t0: -1e9 });
        if (o.on !== want) { o.on = want; o.t0 = t; }
        const age = t - o.t0;
        let col = null;
        if (o.on) col = age < 60 ? FLASH : age < 260 ? mix(FLASH, ON, (age - 60) / 200) : ON;
        else { const v = Math.exp(-age / 140); if (v > 0.07) col = mix(BG, ON, v * 0.85); }
        segPath(c, s, x, y, w, h, th);
        if (col) { c.shadowColor = GLOW; c.shadowBlur = glow; c.fillStyle = col; c.fill(); c.shadowBlur = 0; }
        else { c.setLineDash([1, 3]); c.lineWidth = 1; c.strokeStyle = GHOST; c.stroke(); c.setLineDash([]); }
      }
    };
    const hh = P2(d.getHours()), mm = P2(d.getMinutes()), ss = P2(d.getSeconds());
    const X = [3, 57, 128, 182];
    [...hh + mm].forEach((ch, i) => digit("m" + i, ch, X[i], 30, 45, 96, 11, 10));
    // двоеточие: горит полсекунды, гаснет с послесвечением
    const cv = ms < 500 ? 1 : Math.exp(-(ms - 500) / 140);
    for (const cy of [60, 96]) {
      c.beginPath(); c.moveTo(115, cy - 6); c.lineTo(121, cy); c.lineTo(115, cy + 6); c.lineTo(109, cy); c.closePath();
      if (cv > 0.07) { c.shadowColor = GLOW; c.shadowBlur = 8; c.fillStyle = ms < 60 ? FLASH : mix(BG, ON, cv); c.fill(); c.shadowBlur = 0; }
      else { c.setLineDash([1, 3]); c.strokeStyle = GHOST; c.lineWidth = 1; c.stroke(); c.setLineDash([]); }
    }
    // нижний ряд: число.месяц слева, секунды справа
    const dd = P2(d.getDate()), mo = P2(d.getMonth() + 1);
    [dd[0], dd[1], mo[0], mo[1]].forEach((ch, i) => digit("d" + i, ch, 14 + i * 27 + (i > 1 ? 10 : 0), 148, 22, 42, 5.5, 6));
    c.beginPath(); c.arc(73, 187, 2.6, 0, TAU); c.fillStyle = ON; c.fill();
    [...ss].forEach((ch, i) => digit("s" + i, ch, 170 + i * 30, 148, 24, 42, 5.5, 6));
    c.restore();
    // аннунциаторы дня недели: сегодняшний горит, остальные — точки
    const today = (d.getDay() + 6) % 7, names = ["пн", "вт", "ср", "чт", "пт", "сб", "вс"];
    names.forEach((n, i) => {
      const x = 22 + i * 32.6;
      if (i === today) { c.shadowColor = GLOW; c.shadowBlur = 8; text(c, n, x, 222, 15, ON, { w: 700 }); c.shadowBlur = 0; }
      else { c.fillStyle = ON; c.fillRect(Math.round(x) - 1, 216, 2, 2); }
    });
    // сетка и нити накала поверх свечения
    c.fillStyle = "rgba(0,0,0,0.34)";
    for (let y = 26; y < 232; y += 3) c.fillRect(0, y, W, 1);
    for (let x = 0; x < W; x += 3) c.fillRect(x, 26, 1, 206);
    c.fillStyle = "rgba(0,0,0,0.75)";
    for (const y of [55, 101, 171]) c.fillRect(4, y, 232, 1);
  },
});

// ---- Хронограф (бывш. «Аналог») ----
SCENES.push({
  id: "chrono", group: G1, name: "Хронограф", fps: 30,
  desc: "Плавная секундная стрелка с хвостом-шлейфом, риски вспыхивают, когда она проходит; стрелки-скелеты со светомассой, окно даты и 24-часовой подциферблат с дугой светового дня. Цвет — по высоте солнца. Шлейф и стрелка — ~18% экрана каждый кадр при 30 fps (можно 15).",
  draw(c, t, S) {
    const d = S.now, P = chrono(+d), cx = 120, cy = 120;
    const sec = d.getSeconds() + d.getMilliseconds() / 1000, min = d.getMinutes() + sec / 60, hr = (d.getHours() % 12) + min / 60;
    const ang = (turn) => turn * TAU - Math.PI / 2, at = (a, r) => [cx + Math.cos(a) * r, cy + Math.sin(a) * r];
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    // 24-часовой подциферблат: день — дуга, ночь — точки, сейчас — точка
    const sub = { x: 120, y: 172, r: 19 }, sol = solar(+d), a24 = (ms) => { const q = new Date(ms); return ((q.getHours() + q.getMinutes() / 60) / 24) * TAU + Math.PI / 2; };
    if (sol.s.rise) {
      c.strokeStyle = P.acc2; c.lineWidth = 2.5; c.lineCap = "round";
      c.beginPath(); c.arc(sub.x, sub.y, sub.r, a24(sol.s.rise), a24(sol.s.set)); c.stroke();
    }
    c.fillStyle = P.acc2;
    for (let i = 0; i < 24; i++) { const a = (i / 24) * TAU; c.fillRect(Math.round(sub.x + Math.cos(a) * sub.r) - 0.5, Math.round(sub.y + Math.sin(a) * sub.r) - 0.5, 1, 1); }
    { const a = a24(+d); c.fillStyle = P.ink; c.beginPath(); c.arc(sub.x + Math.cos(a) * (sub.r - 6), sub.y + Math.sin(a) * (sub.r - 6), 2.5, 0, TAU); c.fill(); }
    // окно даты на 3 часах, день недели на 12
    c.strokeStyle = P.acc2; c.lineWidth = 1.5; c.beginPath(); c.roundRect(160.5, 109.5, 28, 22, 3); c.stroke();
    text(c, String(d.getDate()), 174.5, 126, 15, P.ink, { w: 700 });
    text(c, WD2[d.getDay()], 120, 70, 14, P.acc, { w: 600 });
    // шлейф секундной
    const sa = ang(sec / 60), span = 70 * RAD;
    const g = c.createConicGradient(sa - span, cx, cy);
    g.addColorStop(0, rgba(P.acc, 0)); g.addColorStop(span / TAU, rgba(P.acc, 0.32)); g.addColorStop(span / TAU + 0.001, rgba(P.acc, 0)); g.addColorStop(1, rgba(P.acc, 0));
    c.fillStyle = g; c.beginPath(); c.moveTo(cx, cy); c.arc(cx, cy, 104, sa - span, sa); c.closePath(); c.fill();
    // риски: вспыхивают за стрелкой и остывают
    for (let i = 0; i < 60; i++) {
      const a = ang(i / 60), behind = (sec - i + 60) % 60, gl = behind < 8 ? Math.exp(-behind / 1.8) : 0;
      if (i % 5 === 0) {
        c.strokeStyle = gl > 0.05 ? vmix(P.ink, P.acc, gl) : P.ink; c.lineWidth = i ? 3 : 4; c.lineCap = "butt";
        c.beginPath(); c.moveTo(...at(a, 95)); c.lineTo(...at(a, 111)); c.stroke();
      } else {
        c.fillStyle = gl > 0.05 ? vmix(P.acc, "#ffffff", gl * 0.6) : P.acc;
        const [x, y] = at(a, 106); c.beginPath(); c.arc(x, y, 1.1 + 1.6 * gl, 0, TAU); c.fill();
      }
    }
    // стрелки-скелеты со светомассой
    const hand = (a, len, wd) => {
      const ux = Math.cos(a), uy = Math.sin(a), nx = -uy, ny = ux, b = len * 0.22;
      c.beginPath(); c.moveTo(cx - ux * 9, cy - uy * 9);
      c.lineTo(cx + ux * b + nx * wd, cy + uy * b + ny * wd); c.lineTo(cx + ux * len, cy + uy * len);
      c.lineTo(cx + ux * b - nx * wd, cy + uy * b - ny * wd); c.closePath();
      c.fillStyle = BG; c.fill(); c.strokeStyle = P.ink; c.lineWidth = 2; c.lineJoin = "round"; c.stroke();
      c.strokeStyle = P.acc2; c.lineWidth = 2.5; c.lineCap = "round";
      c.beginPath(); c.moveTo(cx + ux * len * 0.36, cy + uy * len * 0.36); c.lineTo(cx + ux * len * 0.82, cy + uy * len * 0.82); c.stroke();
    };
    hand(ang(hr / 12), 60, 8.5);
    hand(ang(min / 60), 92, 6.5);
    c.strokeStyle = P.acc; c.lineWidth = 1.6; c.lineCap = "round";
    c.beginPath(); c.moveTo(...at(sa, -24)); c.lineTo(...at(sa, 102)); c.stroke();
    c.beginPath(); c.arc(...at(sa, -17), 4, 0, TAU); c.stroke();
    c.fillStyle = P.acc; c.beginPath(); c.arc(cx, cy, 4.5, 0, TAU); c.fill();
    c.fillStyle = BG; c.beginPath(); c.arc(cx, cy, 1.6, 0, TAU); c.fill();
  },
});

// ---- Табло (бывш. Flip) ----
SCENES.push({
  id: "flap", group: G1, name: "Перекидное табло", fps: 30,
  desc: "Настоящий перекид: верхний лепесток падает с затенением, нижний ложится и пружинит; разряды срываются с задержкой справа налево, секунды — маленькие карточки. Карточки цвета неба, цифры чёрные. Покой ~2% (секунды), смена минуты — карточка на 0,6 с.",
  draw(c, t, S, mem) {
    const INKC = "#000000";
    const d = S.now, P = chrono(+d), CARD = P.acc;
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const half = (x, y, w, h, ch, bottom, s, shade, px, blank) => {
      const hy = y + h / 2;
      c.save();
      c.beginPath(); c.rect(x - 1, bottom ? hy + 1 : y - 1, w + 2, h / 2); c.clip();
      c.translate(0, hy); c.scale(1, Math.max(0.001, s)); c.translate(0, -hy);
      c.fillStyle = shade ? mix(CARD, "#000000", shade) : CARD;
      c.beginPath(); c.roundRect(x, y, w, h, Math.max(3, w * 0.1)); c.fill();
      if (!blank) {
        c.font = `800 ${px}px ${SANS}`; c.textAlign = "center"; c.textBaseline = "alphabetic";
        const cap = c.measureText("0").actualBoundingBoxAscent;
        c.fillStyle = INKC; c.fillText(ch, x + w / 2, hy + cap / 2);
      }
      c.restore();
    };
    const card = (key, ch, x, y, w, h, px, F, B, delay) => {
      const m = track(mem, key, ch, t), tau = t - m.t0 - delay;
      if (m.p === m.v || tau >= F + B) { half(x, y, w, h, m.v, 0, 1, 0, px); half(x, y, w, h, m.v, 1, 1, 0, px); return; }
      if (tau < 0) { half(x, y, w, h, m.p, 0, 1, 0, px); half(x, y, w, h, m.p, 1, 1, 0, px); return; }
      half(x, y, w, h, m.v, 0, 1, 0, px);                   // за падающим лепестком — уже новая верхушка
      if (tau < F) {
        const phi = Math.PI * (tau / F) ** 1.5;              // падает с ускорением
        half(x, y, w, h, m.p, 1, 1, 0.35 * Math.sin(phi), px);
        if (phi < Math.PI / 2) half(x, y, w, h, m.p, 0, Math.cos(phi), 0.65 * Math.sin(phi), px);
        else half(x, y, w, h, m.v, 1, -Math.cos(phi), 0.6 * Math.sin(phi), px);
      } else {
        const k = (tau - F) / B, s = 1 - 0.16 * Math.abs(Math.sin(k * TAU * 0.75)) * (1 - k);
        half(x, y, w, h, "", 1, 1, 0.7, px, true);
        half(x, y, w, h, m.v, 1, s, 0, px);
      }
    };
    const s = P2(d.getHours()) + P2(d.getMinutes()), X = [7, 62, 128, 183];
    for (let i = 0; i < 4; i++) card("c" + i, s[i], X[i], 38, 50, 84, 66, 380, 260, (3 - i) * 110);
    c.fillStyle = P.ink;
    for (const y of [68, 92]) { c.beginPath(); c.arc(120, y, 3.5, 0, TAU); c.fill(); }
    text(c, dateLong(d), 120, 154, 16, P.ink, { maxW: 220 });
    const ss = P2(d.getSeconds());
    card("s0", ss[0], 94, 174, 25, 40, 28, 240, 160, 70);
    card("s1", ss[1], 122, 174, 25, 40, 28, 240, 160, 0);
  },
});

// ---- Газоразрядные (бывш. Nixie) ----
SCENES.push({
  id: "nixie2", group: G1, name: "Газоразрядные лампы", fps: 30,
  desc: "Лампы ИН-14: проволочные цифры «Нить» со свечением, за ними — стопка погашенных катодов и сетка анода. При смене лампа прокручивает катоды (как настоящие часы от отравления катодов) и мерцает; между парами пульсируют неоновые точки. Покой — точки (~2%), смена — лампа на 0,5 с.",
  draw(c, t, S, mem) {
    const NEON = "#ff6a00", CORE = "#ffd9b0", WIRE = "#ff9a3d";
    const GLASS = mix(BG, NEON, 0.3), MESH = mix(BG, NEON, 0.13), DEAD = mix(BG, NEON, 0.22);
    const d = S.now, ms = d.getMilliseconds();
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const s = P2(d.getHours()) + P2(d.getMinutes()), X = [7, 61, 129, 183], ty = 36, tw = 50, th = 138;
    const gh = 84, sx = 0.78, gy = ty + 30;
    for (let i = 0; i < 4; i++) {
      const x = X[i], gx = x + (tw - gh * GW * sx) / 2;
      // стекло, блик, сетка анода
      c.save();
      c.beginPath(); c.roundRect(x, ty, tw, th, [25, 25, 7, 7]);
      c.strokeStyle = GLASS; c.lineWidth = 1.2; c.stroke();
      c.clip();
      c.strokeStyle = MESH; c.lineWidth = 1;
      for (let k = -th; k < tw + th; k += 6) {
        c.beginPath(); c.moveTo(x + k, ty + 14); c.lineTo(x + k + th * 0.58, ty + th - 10); c.stroke();
        c.beginPath(); c.moveTo(x + k, ty + th - 10); c.lineTo(x + k + th * 0.58, ty + 14); c.stroke();
      }
      c.restore();
      c.strokeStyle = mix(BG, WIRE, 0.4); c.lineWidth = 1.5; c.lineCap = "round";
      c.beginPath(); c.arc(x + 25, ty + 25, 19, Math.PI * 1.08, Math.PI * 1.38); c.stroke();
      // ножки
      c.fillStyle = GLASS;
      for (let p = 0; p < 4; p++) c.fillRect(x + 12 + p * 9, ty + th + 2, 2, 7);
      // какой катод горит: при смене — прокрутка
      const m = track(mem, "n" + i, s[i], t), tau = t - m.t0 - (3 - i) * 120;
      let dig = m.v, b = 1;
      if (m.p !== m.v && tau < 0) dig = m.p;
      else if (m.p !== m.v && tau < 520) { const n = Math.floor(tau / 45); dig = String(Math.floor(hash(n * 31 + i * 7 + m.t0) * 10)); b = 0.55 + 0.45 * hash(n * 13 + i); }
      for (let k = 0; k <= 9; k++) if (String(k) !== dig) strokeGlyph(c, GLYPH[k], gx, gy, gh, 1, DEAD, sx);
      c.save();
      c.shadowColor = NEON; c.shadowBlur = 16 * b;
      strokeGlyph(c, GLYPH[dig], gx, gy, gh, 6, rgba(NEON, 0.5 * b), sx);
      c.shadowBlur = 6 * b;
      strokeGlyph(c, GLYPH[dig], gx, gy, gh, 2.8, b < 1 ? mix(BG, WIRE, b) : WIRE, sx);
      c.shadowBlur = 0;
      strokeGlyph(c, GLYPH[dig], gx, gy, gh, 1.2, CORE, sx);
      c.restore();
    }
    // неоновые точки ИН-3: вспышка на каждой секунде
    const pb = 0.3 + 0.7 * Math.exp(-ms / 380);
    for (const y of [86, 126]) {
      c.strokeStyle = GLASS; c.lineWidth = 1; c.beginPath(); c.arc(120, y, 5.5, 0, TAU); c.stroke();
      c.save(); c.shadowColor = NEON; c.shadowBlur = 10 * pb;
      c.fillStyle = mix(BG, WIRE, pb); c.beginPath(); c.arc(120, y, 2.6, 0, TAU); c.fill(); c.restore();
    }
    text(c, dateLong(d), 120, 214, 15, WIRE, { w: 500, maxW: 220 });
  },
});

// ---- Пересыпание (бывш. «Точечная матрица») ----
SCENES.push({
  id: "pour", group: G1, name: "Пересыпание", fps: 30,
  desc: "Матрица 5×7, часы над минутами: при смене горящие точки сами перелетают в новые места дугой, лишние осыпаются вниз, недостающие падают сверху с отскоком; секунды и число — мелкой матрицей. Покой 0, каждую секунду ~6%, смена минуты ~40% на 0,8 с.",
  draw(c, t, S, mem) {
    const d = S.now, P = chrono(+d);
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const group = (key, str, cols, rows, ox, oy, p, rad, col, dur, cells) => {
      const g = (mem[key] ??= { str, lit: new Set(cells.map(String)), parts: [], t0: -1e9 });
      const px = (cr) => [ox + cr[0] * p + p / 2, oy + cr[1] * p + p / 2];
      if (g.str !== str) {
        const nu = new Set(cells.map(String)), oldOnly = [...g.lit].filter((k) => !nu.has(k)).map((k) => k.split(",").map(Number));
        const newOnly = cells.filter((cr) => !g.lit.has(String(cr))).sort((a, b) => a[0] - b[0]);
        g.stay = [...g.lit].filter((k) => nu.has(k)).map((k) => k.split(",").map(Number));
        g.parts = [];
        for (const n of newOnly) {
          let bi = -1, bd = 1e9;
          oldOnly.forEach((o, i) => { if (o) { const dd = Math.hypot(o[0] - n[0], (o[1] - n[1]) * 1.3); if (dd < bd) { bd = dd; bi = i; } } });
          if (bi >= 0) { g.parts.push({ type: "move", a: px(oldOnly[bi]), b: px(n), delay: oldOnly[bi][0] * 22 }); oldOnly[bi] = null; }
          else g.parts.push({ type: "drop", b: px(n), h: 40 + 50 * hash(n[0] * 17 + n[1]), delay: n[0] * 22 });
        }
        for (const o of oldOnly) if (o) g.parts.push({ type: "fall", a: px(o), delay: o[0] * 15, vx: (hash(o[0] * 7 + o[1]) - 0.5) * 0.05 });
        g.lit = nu; g.str = str; g.t0 = t;
      }
      // погашенные — однопиксельные точки того же цвета
      c.fillStyle = col;
      for (let i = 0; i < cols; i++) for (let j = 0; j < rows; j++) { const [x, y] = px([i, j]); c.fillRect(Math.round(x), Math.round(y), 1, 1); }
      const dot = (x, y) => { c.beginPath(); c.arc(x, y, rad, 0, TAU); c.fill(); };
      const tau = t - g.t0;
      if (tau > dur + 900) { for (const k of g.lit) dot(...px(k.split(",").map(Number))); return; }
      for (const cr of g.stay) dot(...px(cr));
      for (const q of g.parts) {
        const k = clamp((tau - q.delay) / dur);
        if (q.type === "move") { const e = E.inOut(k), lift = Math.min(28, Math.hypot(q.b[0] - q.a[0], q.b[1] - q.a[1]) * 0.45); dot(lerp(q.a[0], q.b[0], e), lerp(q.a[1], q.b[1], e) - Math.sin(Math.PI * k) * lift); }
        else if (q.type === "drop") { if (k > 0) dot(q.b[0], q.b[1] - q.h * (1 - E.bounce(k))); }
        else { const tt = Math.max(0, tau - q.delay); const y = q.a[1] + 0.0009 * tt * tt; if (y < H + 10) dot(q.a[0] + q.vx * tt, y); }
      }
    };
    const hh = P2(d.getHours()), mm = P2(d.getMinutes());
    group("main", hh + mm, 11, 16, 14, 16, 13, 5.3, P.acc, 650, [...dotCells(hh, 0, 0), ...dotCells(mm, 0, 9)]);
    const dd = P2(d.getDate()), ss = P2(d.getSeconds());
    group("date", dd, 11, 7, 175, 16, 5, 2.1, P.acc2, 380, dotCells(dd));
    group("sec", ss, 11, 7, 175, 189, 5, 2.1, P.ink, 380, dotCells(ss));
    text(c, MON3[d.getMonth()], 202, 72, 15, P.acc2, { w: 600 });
    text(c, WD2[d.getDay()], 202, 176, 15, P.ink, { w: 600 });
  },
});

// ---- Небосвод (бывш. «Солнце») ----
SCENES.push({
  id: "sky", group: G1, name: "Небосвод", fps: 12,
  desc: "Настоящее небо над силуэтом города: цвет по высоте солнца, солнце идёт по зимней или летней дуге, ночью — луна в фазе, мерцающие звёзды, падающие звёзды и окна, которые зажигаются и гаснут. Время, восход и закат — на земле. День ~1%, ночь ~6% экрана при 12 fps.",
  draw(c, t, S, mem) {
    const KEYS = [ // высота, зенит, горизонт
      [-1, "#000000", "#04031a"], [-0.25, "#000000", "#0d0838"], [-0.08, "#05052a", "#6a1a6a"],
      [0, "#0d1660", "#ff5a2a"], [0.12, "#1438a0", "#ff9a3a"], [0.35, "#0a46c8", "#3aa8ff"], [1, "#0646d4", "#5cc0ff"],
    ];
    const WIN = "#ffc23a", HZ = 146;
    const d = S.now, now = +d, P = chrono(now), sol = solar(now), e = sol.e;
    let i = 0;
    while (i < KEYS.length - 2 && e > KEYS[i + 1][0]) i++;
    const k = clamp((e - KEYS[i][0]) / (KEYS[i + 1][0] - KEYS[i][0])), top = mix(KEYS[i][1], KEYS[i + 1][1], k), hor = mix(KEYS[i][2], KEYS[i + 1][2], k);
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const g = c.createLinearGradient(0, 0, 0, HZ);
    g.addColorStop(0, top); g.addColorStop(0.6, mix(top, hor, 0.35)); g.addColorStop(1, hor);
    c.fillStyle = g; c.fillRect(0, 0, W, HZ);
    // звёзды
    const star = clamp(-e / 0.15);
    if (star > 0) {
      for (let n = 0; n < 48; n++) {
        const x = Math.floor(hash(n) * W), y = Math.floor(hash(n + 99) * (HZ - 30)), big = hash(n + 7) > 0.85;
        const tw = n % 3 === 0 ? 0.55 + 0.45 * Math.sin(t * 0.0025 * (1 + hash(n + 3)) + n) : 1, a = star * tw;
        if (a < 0.15) continue;
        c.fillStyle = rgba(n % 5 === 0 ? "#ffe9b0" : "#d8e4ff", a);
        if (big) { c.fillRect(x - 1, y, 3, 1); c.fillRect(x, y - 1, 1, 3); } else c.fillRect(x, y, 1, 1);
      }
      // падающая звезда раз в ~15 с
      const sl = Math.floor(t / 15000), st = t - sl * 15000;
      if (st < 700 && star > 0.6) {
        const sx = 30 + hash(sl) * 140, sy = 10 + hash(sl + 5) * 50, q = st / 700;
        const hx = sx + q * 70, hy = sy + q * 28, gr = c.createLinearGradient(hx - 26, hy - 10, hx, hy);
        gr.addColorStop(0, "rgba(255,255,255,0)"); gr.addColorStop(1, `rgba(255,255,255,${1 - q})`);
        c.strokeStyle = gr; c.lineWidth = 1.2; c.beginPath(); c.moveTo(hx - 26, hy - 10); c.lineTo(hx, hy); c.stroke();
      }
    }
    // солнце по дуге: высота в полдень — по сезону
    if (sol.f != null) {
      const elev = sol.s.noonElev * Math.sin(Math.PI * sol.f), x = 16 + sol.f * 208, y = HZ - 15 * Math.sqrt(Math.max(0, elev)) - 2;
      const low = clamp(elev / 12), core = mix("#ff7a2a", "#fff6d8", low);
      const hg = c.createRadialGradient(x, y, 4, x, y, 40);
      hg.addColorStop(0, rgba(core, 0.5)); hg.addColorStop(1, rgba(core, 0));
      c.fillStyle = hg; c.fillRect(x - 40, y - 40, 80, 80);
      c.fillStyle = core; c.beginPath(); c.arc(x, y, 9, 0, TAU); c.fill();
    }
    if (e < 0.08) drawMoon(c, 196, 34, 11, moonPhase(now), "#fff0c8");
    // город: силуэты на горизонте, окна ночью
    let x = -4, b = 0;
    while (x < W) {
      const bw = 7 + Math.floor(hash(b * 3 + 1) * 13), bh = 5 + Math.floor(hash(b * 3 + 2) ** 1.6 * 30);
      c.fillStyle = BG; c.fillRect(x, HZ - bh, bw, bh + 1);
      if (hash(b + 300) > 0.82) c.fillRect(x + Math.floor(bw / 2), HZ - bh - 7, 1, 7);
      if (e < 0.05) {
        c.fillStyle = WIN;
        for (let wy = HZ - bh + 3; wy < HZ - 2; wy += 4) for (let wx = x + 2; wx < x + bw - 2; wx += 3) {
          const id = b * 997 + wx * 13 + wy, per = 6000 + hash(id) * 20000, ph = Math.floor((t + hash(id + 1) * per) / per);
          if (hash(id * 3 + ph) < 0.22 * clamp(-e / 0.05 + 0.3)) c.fillRect(wx, wy, 1, 1);
        }
      }
      x += bw + (hash(b + 50) > 0.7 ? 2 : 0); b++;
    }
    c.fillStyle = P.acc; c.fillRect(0, HZ, W, 1);
    // земля: время и солнце
    c.font = `300 64px ${SANS}`; c.fillStyle = P.ink; c.textAlign = "center";
    c.fillText(`${P2(d.getHours())}:${P2(d.getMinutes())}`, 120, 208);
    if (sol.s.rise) {
      text(c, `↑ ${hm(sol.s.rise)}`, 14, 232, 15, P.acc, { align: "left" });
      text(c, `${hm(sol.s.set)} ↓`, 226, 232, 15, P.acc, { align: "right" });
      const dl = Math.round((sol.s.set - sol.s.rise) / 60000);
      text(c, `${Math.floor(dl / 60)} ч ${P2(dl % 60)}`, 120, 232, 13, P.acc2, { w: 500 });
    }
  },
});

// ================= новые =================

// ---- Ртуть ----
SCENES.push({
  id: "mercury", group: G2, name: "Ртуть", fps: 30,
  desc: "Цифры-трубки «Нить» с бликом: при смене одна цифра перетекает в другую точка в точку, с упругим перелётом и вздутием, как капля ртути. Часы над минутами во всю высоту, секунды перетекают в колонке справа. Покой ~4% экрана раз в секунду, смена минуты ~20% на 0,9 с.",
  draw(c, t, S, mem) {
    const d = S.now, P = chrono(+d);
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const HI = vmix(P.acc, "#ffffff", 0.7);
    const tube = (key, ch, x, y, h, lw, dur) => {
      const m = track(mem, key, ch, t), k = prog(m, t, dur);
      const pts = k >= 1 ? GLYPH[m.v] : morph(GLYPH[m.p], GLYPH[m.v], E.spring(k)), sw = 1 + 0.35 * Math.sin(Math.PI * Math.min(1, k * 1.4)) * (k < 1);
      strokeGlyph(c, pts, x, y, h, lw * sw, P.acc);
      strokeGlyph(c, pts, x - lw * 0.12, y - lw * 0.16, h, lw * 0.3 * sw, HI);
    };
    const s = P2(d.getHours()) + P2(d.getMinutes()), h = 94, X = [20, 96];
    for (let i = 0; i < 4; i++) tube("m" + i, s[i], X[i % 2], i < 2 ? 21 : 126, h, 13, 950);
    const ss = P2(d.getSeconds());
    tube("s0", ss[0], 176, 102, 38, 5.5, 520);
    tube("s1", ss[1], 205, 102, 38, 5.5, 520);
    text(c, String(d.getDate()), 203, 48, 28, P.acc2, { w: 700 });
    text(c, MON3[d.getMonth()], 203, 68, 15, P.ink, { w: 500 });
    text(c, WD2[d.getDay()], 203, 214, 15, P.ink, { w: 500 });
  },
});

// ---- Орбиты ----
SCENES.push({
  id: "orbits", group: G2, name: "Орбиты", fps: 30,
  desc: "Часовая система: окольцованная планета-час, планета-минута со своим спутником и комета-секунда с хвостом из гаснущих точек; на смене минуты от планеты расходится волна. Орбиты — пунктиром, время цифрами в центре. Комета и спутник ~5% экрана каждый кадр, 30 fps.",
  draw(c, t, S, mem) {
    const d = S.now, P = chrono(+d), cx = 120, cy = 120;
    const sec = d.getSeconds() + d.getMilliseconds() / 1000, min = d.getMinutes() + sec / 60, hr = (d.getHours() % 12) + min / 60;
    const ang = (turn) => turn * TAU - Math.PI / 2, at = (a, r) => [cx + Math.cos(a) * r, cy + Math.sin(a) * r];
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    // далёкие звёзды в углах
    c.fillStyle = P.ink;
    for (let n = 0; n < 40; n++) { const x = hash(n + 500) * W, y = hash(n + 600) * H; if (Math.hypot(x - cx, y - cy) > 116) c.fillRect(Math.floor(x), Math.floor(y), 1, 1); }
    const orbit = (r, col, step) => { c.fillStyle = col; for (let a = 0; a < 360; a += step) { const [x, y] = at(a * RAD, r); c.fillRect(Math.round(x), Math.round(y), 1, 1); } c.fillRect(cx - 0.5, cy - r - 3, 1, 6); };
    orbit(56, P.acc2, 6); orbit(82, P.ink, 4); orbit(108, P.acc, 3);
    // часовая планета с кольцом
    const [hx, hy] = at(ang(hr / 12), 56);
    c.strokeStyle = P.acc2; c.lineWidth = 1.5;
    c.beginPath(); c.ellipse(hx, hy, 13, 3.8, -0.35, Math.PI, TAU); c.stroke();
    c.fillStyle = P.acc2; c.beginPath(); c.arc(hx, hy, 7, 0, TAU); c.fill();
    c.beginPath(); c.ellipse(hx, hy, 13, 3.8, -0.35, 0, Math.PI); c.stroke();
    // минутная планета и спутник
    const [mx, my] = at(ang(min / 60), 82);
    const mm = track(mem, "min", d.getMinutes(), t), rk = prog(mm, t, 900);
    if (rk < 1) { c.strokeStyle = rgba(P.ink, 1 - rk); c.lineWidth = 2 * (1 - rk) + 0.5; c.beginPath(); c.arc(mx, my, 7 + 34 * E.out(rk), 0, TAU); c.stroke(); }
    c.fillStyle = P.ink; c.beginPath(); c.arc(mx, my, 6, 0, TAU); c.fill();
    const ma = t * 0.0021;
    c.fillStyle = P.acc; c.beginPath(); c.arc(mx + Math.cos(ma) * 12, my + Math.sin(ma) * 12, 2, 0, TAU); c.fill();
    // комета-секунда
    for (let n = 22; n >= 0; n--) {
      const [x, y] = at(ang(sec / 60) - n * 1.5 * RAD, 108);
      c.fillStyle = P.acc; c.beginPath(); c.arc(x, y, n ? 2.6 * (1 - n / 24) + 0.4 : 4, 0, TAU); c.fill();
    }
    // волна на новом часе — из центра
    const hh = track(mem, "hour", d.getHours(), t), hk = prog(hh, t, 1400);
    if (hk < 1) { c.strokeStyle = rgba(P.acc2, 1 - hk); c.lineWidth = 2; c.beginPath(); c.arc(cx, cy, 30 + 90 * E.out(hk), 0, TAU); c.stroke(); }
    c.font = `700 31px ${SANS}`; c.textAlign = "center"; c.fillStyle = P.ink;
    c.fillText(`${P2(d.getHours())}:${P2(d.getMinutes())}`, cx, cy + 9);
    text(c, `${d.getDate()} ${MON3[d.getMonth()]}`, cx, cy + 29, 13, P.acc, { w: 600 });
    text(c, WD2[d.getDay()], cx, cy - 22, 13, P.acc2, { w: 600 });
  },
});

// ---- Словами ----
SCENES.push({
  id: "words", group: G2, name: "Словами", fps: 30,
  desc: "Время, как его говорят: «без четверти десять», «двадцать минут шестого», «полночь». Типографика Georgia, час — курсивом в цвет неба; при смене старые буквы улетают вверх по одной, новые поднимаются следом, неизменные строки стоят. Покой 0, смена минуты ~50% на 0,8 с.",
  draw(c, t, S, mem) {
    const NOM = ["", "час", "два", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять", "десять", "одиннадцать", "двенадцать"];
    const GEN = ["", "первого", "второго", "третьего", "четвёртого", "пятого", "шестого", "седьмого", "восьмого", "девятого", "десятого", "одиннадцатого", "двенадцатого"];
    const N = ["", "одна", "две", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять", "десять", "одиннадцать", "двенадцать", "тринадцать", "четырнадцать", "пятнадцать", "шестнадцать", "семнадцать", "восемнадцать", "девятнадцать"];
    const BEZ = ["", "минуты", "двух", "трёх", "четырёх", "пяти", "шести", "семи", "восьми", "девяти", "десяти", "одиннадцати", "двенадцати", "тринадцати", "четырнадцати", "пятнадцати", "шестнадцати", "семнадцати", "восемнадцати", "девятнадцати", "двадцати"];
    const d = S.now, P = chrono(+d), h = d.getHours(), m = d.getMinutes();
    const phrase = () => {
      if (m === 0 && h === 0) return [["полночь", "h"]];
      if (m === 0 && h === 12) return [["полдень", "h"]];
      const h12 = h % 12 || 12, nx = (h12 % 12) + 1;
      if (m === 0) return [["ровно", "s"], [NOM[h12], "h"]];
      if (m === 15) return [["четверть", "m"], [GEN[nx], "h"]];
      if (m === 30) return [["половина", "m"], [GEN[nx], "h"]];
      if (m === 45) return [["без четверти", "m"], [NOM[nx], "h"]];
      if (m > 40) return [["без " + BEZ[60 - m], "m"], [NOM[nx], "h"]];
      const num = m < 20 ? N[m] : (m < 30 ? "двадцать" : "тридцать") + (m % 10 ? " " + N[m % 10] : "");
      const a = m % 10, noun = m > 10 && m < 15 ? "минут" : a === 1 ? "минута" : a >= 2 && a <= 4 ? "минуты" : "минут";
      return [[num, "m"], [noun, "s"], [GEN[nx], "h"]];
    };
    const key = `${h}:${m}`;
    if (mem.key !== key) {
      const ROLE = { h: { max: 60, fam: SERIF, italic: true, col: "acc" }, m: { max: 38, fam: SERIF, italic: false, col: "ink" }, s: { max: 26, fam: SERIF, italic: true, col: "ink" } };
      const lines = phrase().map(([s, r]) => {
        const R = ROLE[r], f = (px) => `${R.italic ? "italic " : ""}400 ${px}px ${R.fam}`;
        c.font = f(100);
        const px = Math.min(R.max, Math.floor((100 * 212) / c.measureText(s).width));
        c.font = f(px);
        const xs = [];
        for (let i = 0; i <= s.length; i++) xs.push(c.measureText(s.slice(0, i)).width);
        return { s, r, px, font: f(px), col: R.col, xs };
      });
      let y = 0;
      lines.forEach((L) => { const lh = ROLE[L.r].max; L.y = y + lh * 0.8; y += lh * 1.08; });
      const off = 108 - y / 2;
      lines.forEach((L) => { L.y = Math.round(L.y + off); });
      mem.old = mem.lines || [];
      mem.lines = lines; mem.key = key; mem.t0 = mem.lines && mem.old.length ? t : -1e9;
    }
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    const tau = t - mem.t0, same = (a, b) => a && b && a.s === b.s && a.y === b.y && a.px === b.px;
    c.textAlign = "left"; c.textBaseline = "alphabetic";
    mem.old.forEach((L, i) => {
      if (same(L, mem.lines[i])) return;
      c.font = L.font; c.fillStyle = P[L.col];
      [...L.s].forEach((ch, j) => {
        const k = clamp((tau - j * 14) / 260);
        if (k >= 1) return;
        c.globalAlpha = 1 - k; c.fillText(ch, 14 + L.xs[j], L.y - 14 * E.out(k));
      });
    });
    c.globalAlpha = 1;
    mem.lines.forEach((L, i) => {
      c.font = L.font; c.fillStyle = P[L.col];
      if (same(L, mem.old[i]) || tau > 2000) { c.fillText(L.s, 14, L.y); return; }
      [...L.s].forEach((ch, j) => {
        const k = clamp((tau - 140 - j * 22) / 420);
        if (k <= 0) return;
        c.globalAlpha = Math.min(1, k * 1.6); c.fillText(ch, 14 + L.xs[j], L.y + 16 * (1 - E.out(k)));
      });
      c.globalAlpha = 1;
    });
    text(c, dateLong(d), 14, 30, 15, P.acc2, { align: "left", fam: SERIF, italic: true, w: 400 });
    const part = h < 5 ? "ночи" : h < 12 ? "утра" : h < 17 ? "дня" : "вечера";
    if (!(m === 0 && (h === 0 || h === 12))) text(c, part, 14, 226, 17, P.acc2, { align: "left", fam: SERIF, italic: true, w: 400 });
    text(c, `${P2(h)}:${P2(m)}`, 226, 226, 15, P.ink, { align: "right", w: 600 });
  },
});

// ---- Прилив ----
SCENES.push({
  id: "tide", group: G2, name: "Прилив", fps: 24,
  desc: "Вода поднимается весь час и к :59 доходит до верха; на новом часе стекает. Час — цифрами «Нить»: над водой трубкой-контуром, под водой вырезан из неё; минуты плывут по волне и качаются, со дна поднимаются пузыри. Волна и пузыри ~15% экрана при 24 fps, слив — полный кадр 1,8 с.",
  draw(c, t, S, mem) {
    const d = S.now, P = chrono(+d), WATER = P.acc, CUT = "#000000";
    const L0 = (d.getMinutes() + d.getSeconds() / 60 + d.getMilliseconds() / 60000) / 60;
    const hm_ = track(mem, "h", d.getHours(), t), dk = prog(hm_, t, 1800), L = dk < 1 ? lerp(1, L0, E.inOut(dk)) : L0;
    const base = 230 - L * 210;
    const surf = (x, ph = 0, a = 1) => base + a * (3.2 * Math.sin(x * 0.045 + t * 0.0021 + ph) + 1.8 * Math.sin(x * 0.11 - t * 0.0034 + ph * 1.7));
    const water = new Path2D(), above = new Path2D();
    water.moveTo(0, surf(0)); above.moveTo(0, 0); above.lineTo(W, 0);
    for (let x = 0; x <= W; x += 4) water.lineTo(x, surf(x));
    for (let x = W; x >= 0; x -= 4) above.lineTo(x, surf(x));
    water.lineTo(W, H); water.lineTo(0, H); water.closePath(); above.closePath();
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    c.strokeStyle = P.acc2; c.lineWidth = 1.5; c.beginPath();
    for (let x = 0; x <= W; x += 4) { const y = surf(x, 2.1, 1.3) - 6; x ? c.lineTo(x, y) : c.moveTo(x, y); }
    c.stroke();
    c.fillStyle = WATER; c.fill(water);
    // «двойная» отрисовка: над водой — светлым, под водой — вырезом
    const dual = (fn) => { c.save(); c.clip(above); fn(P.ink, false); c.restore(); c.save(); c.clip(water); fn(CUT, true); c.restore(); };
    // час — «Нитью»: над водой трубка-контур, под водой та же линия вырезана из воды
    const hs = P2(d.getHours()), gh = 126, gx = [20, 20 + gh * GW + 14], gy = 58;
    dual((col, under) => {
      for (let i = 0; i < 2; i++) {
        strokeGlyph(c, GLYPH[hs[i]], gx[i], gy, gh, 15, col);
        if (!under) strokeGlyph(c, GLYPH[hs[i]], gx[i], gy, gh, 10, BG);
      }
    });
    // пузыри
    c.strokeStyle = CUT; c.lineWidth = 1.3;
    for (let n = 0; n < 8; n++) {
      const sp = 0.025 + hash(n) * 0.03, depth = H - base, y = H - ((t * sp + hash(n + 9) * 400) % Math.max(20, depth + 10)), x = 16 + hash(n + 20) * 208 + 3 * Math.sin(t * 0.004 + n);
      if (y > surf(x) + 5) { c.beginPath(); c.arc(x, y, 1.6 + hash(n + 40) * 2.2, 0, TAU); c.stroke(); }
    }
    // минуты на волне
    const fx = 211, fy = Math.max(30, surf(fx) - 7), slope = Math.atan2(surf(fx + 6) - surf(fx - 6), 12);
    dual((col) => {
      c.save(); c.translate(fx, fy); c.rotate(slope);
      c.font = `700 26px ${SANS}`; c.textAlign = "center"; c.fillStyle = col; c.fillText(P2(d.getMinutes()), 0, 0);
      c.restore();
    });
    dual((col) => text(c, `${WD2[d.getDay()]} ${d.getDate()} ${MON3[d.getMonth()]}`, 14, 26, 15, col, { align: "left" }));
  },
});

// ---- Радар ----
SCENES.push({
  id: "radar", group: G2, name: "Радар", fps: 30,
  desc: "Экран с люминофором P7: луч обходит круг за 5 с, цифры времени — отметки, которые вспыхивают голубым под лучом и остывают в жёлто-зелёный, уменьшаясь (но не пропадая). Секунды — цель на внешнем кольце, луч оставляет за ней след из засечек. Каждый кадр меняется ~30% экрана в разных местах — по сути видео: JPEG полным кадром 24–30 fps.",
  draw(c, t, S, mem) {
    const FLASH = "#8fdcff", GLOW = "#b8ff3a", cx = 120, cy = 120, PER = 5000;
    const d = S.now, sec = d.getSeconds() + d.getMilliseconds() / 1000;
    const th = ((t / PER) * TAU) % TAU, norm = (a) => ((a % TAU) + TAU) % TAU;
    const age = (x, y) => (norm(th - Math.atan2(y - cy, x - cx)) / TAU) * PER;
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    // кольца и перекрестие — точками
    c.fillStyle = GLOW;
    for (const r of [38, 74, 110]) for (let a = 0; a < 360; a += r > 100 ? 2 : 4) c.fillRect(Math.round(cx + Math.cos(a * RAD) * r), Math.round(cy + Math.sin(a * RAD) * r), 1, 1);
    for (let k = -110; k <= 110; k += 4) { c.fillRect(cx + k, cy, 1, 1); c.fillRect(cx, cy + k, 1, 1); }
    // риски-секунды по ободу, текущая — длиннее и вспыхивает
    for (let i = 0; i < 60; i++) {
      const a = (i / 60) * TAU - Math.PI / 2, cur = i === Math.floor(sec), r0 = cur ? 99 : i % 5 ? 106 : 102;
      c.strokeStyle = cur ? FLASH : GLOW; c.lineWidth = cur ? 2 : 1;
      c.beginPath(); c.moveTo(cx + Math.cos(a) * r0, cy + Math.sin(a) * r0); c.lineTo(cx + Math.cos(a) * 110, cy + Math.sin(a) * 110); c.stroke();
    }
    // луч
    const span = 75 * RAD, g = c.createConicGradient(th - span, cx, cy);
    g.addColorStop(0, rgba(GLOW, 0)); g.addColorStop(span / TAU, rgba(GLOW, 0.3)); g.addColorStop(span / TAU + 0.001, rgba(GLOW, 0)); g.addColorStop(1, rgba(GLOW, 0));
    c.fillStyle = g; c.beginPath(); c.moveTo(cx, cy); c.arc(cx, cy, 110, th - span, th); c.closePath(); c.fill();
    c.strokeStyle = FLASH; c.lineWidth = 1.5; c.beginPath(); c.moveTo(cx, cy); c.lineTo(cx + Math.cos(th) * 110, cy + Math.sin(th) * 110); c.stroke();
    // отметки-цифры
    const blip = (x, y, big = 1) => {
      const a = age(x, y), b = Math.exp(-a / 1700);
      c.fillStyle = a < 140 ? FLASH : b > 0.5 ? GLOW : GLOW;
      c.beginPath(); c.arc(x, y, (1.05 + 1.75 * b) * big, 0, TAU); c.fill();
    };
    const s = P2(d.getHours()) + P2(d.getMinutes()), gh = 58, X = [34, 77, 128, 171], gy = 91;
    for (let i = 0; i < 4; i++) { const pts = GLYPH[s[i]]; for (let j = 0; j < GN; j += 2) blip(X[i] + pts[j][0] * gh, gy + pts[j][1] * gh); }
    blip(120, 106, 1.3); blip(120, 136, 1.3);
    // цель-секунда и её засечки
    const ca = (sec / 60) * TAU - Math.PI / 2, tx = cx + Math.cos(ca) * 90, ty = cy + Math.sin(ca) * 90;
    mem.echo ??= [];
    const prev = mem.th ?? th, swept = norm(th - prev), rel = norm(ca - prev);
    if (rel <= swept && swept < Math.PI) { mem.echo.push({ x: tx, y: ty, t }); if (mem.echo.length > 7) mem.echo.shift(); }
    mem.th = th;
    for (const e of mem.echo) {
      const b = Math.exp(-(t - e.t) / 2600), r = 1.5 + 2.5 * b;
      c.fillStyle = t - e.t < 140 ? FLASH : GLOW;
      c.beginPath(); c.moveTo(e.x, e.y - r); c.lineTo(e.x + r, e.y); c.lineTo(e.x, e.y + r); c.lineTo(e.x - r, e.y); c.closePath(); c.fill();
    }
    const last = mem.echo[mem.echo.length - 1];
    if (last) { c.strokeStyle = GLOW; c.lineWidth = 1; c.beginPath(); c.arc(last.x, last.y, 7, 0, TAU); c.stroke(); }
    text(c, `${WD2[d.getDay()]} ${P2(d.getDate())}.${P2(d.getMonth() + 1)}`, 120, 186, 15, GLOW, { w: 600 });
  },
});

// ---- Рой ----
SCENES.push({
  id: "swarm", group: G2, name: "Рой", fps: 30,
  desc: "Цифры собраны из 600 частиц на пружинах: на смене цифры её частицы взрываются вихрем и собираются в новую, остальные стоят. Раз в секунду по рою пробегает светлая волна. При запуске рой слетается из хаоса. Покой — волна ~5% экрана, смена минуты ~35% на 1,5 с.",
  draw(c, t, S, mem) {
    const d = S.now, P = chrono(+d);
    const s = P2(d.getHours()) + P2(d.getMinutes()), gh = 76, X = [8, 64, 131, 187], gy = 82;
    const tgt = [];
    // по две частицы на точку «Нити» с постоянным разбросом — штрих толще и «искрится»
    for (let i = 0; i < 4; i++) GLYPH[s[i]].forEach(([x, y], j) => { for (let n = 0; n < 2; n++) { const id = i * 1000 + j * 2 + n; tgt.push([X[i] + x * gh + (hash(id) - 0.5) * 5, gy + y * gh + (hash(id + 77) - 0.5) * 5, i]); } });
    for (const yy of [104, 136]) for (let k = 0; k < 10; k++) tgt.push([120 + Math.cos((k / 10) * TAU) * (k % 2 ? 4 : 1.5), yy + Math.sin((k / 10) * TAU) * (k % 2 ? 4 : 1.5), -1]);
    if (!mem.ps) mem.ps = tgt.map((q, i) => ({ x: hash(i) * W, y: hash(i + 1000) * H, vx: 0, vy: 0, tone: hash(i + 5) < 0.18, r: 1.1 + hash(i + 9) * 1.1 }));
    for (let i = 0; i < 4; i++) {
      const m = track(mem, "d" + i, s[i], t);
      if (m.t0 === t) {  // смена цифры: вихрь из её частиц
        const ccx = X[i] + gh * GW / 2, ccy = gy + gh / 2;
        mem.ps.forEach((p, j) => {
          if (tgt[j][2] !== i) return;
          const dx = p.x - ccx, dy = p.y - ccy;
          p.vx += -dy * 0.22 + dx * 0.12 + (hash(j + t) - 0.5) * 7; p.vy += dx * 0.22 + dy * 0.12 - 3 - hash(j * 3 + t) * 4;
        });
      }
    }
    const sm = track(mem, "sec", d.getSeconds(), t), wx = (t - sm.t0) * 0.36 - 20;
    c.fillStyle = BG; c.fillRect(0, 0, W, H);
    mem.ps.forEach((p, j) => {
      const [tx, ty] = tgt[j];
      p.vx = (p.vx + (tx - p.x) * 0.05) * 0.86; p.vy = (p.vy + (ty - p.y) * 0.05) * 0.86;
      p.x += p.vx; p.y += p.vy;
      if (Math.abs(tx - p.x) < 0.2 && Math.abs(ty - p.y) < 0.2 && Math.abs(p.vx) + Math.abs(p.vy) < 0.05) { p.x = tx; p.y = ty; p.vx = p.vy = 0; }
      const w = Math.exp(-(((p.x - wx) / 11) ** 2));
      c.fillStyle = w > 0.35 ? P.ink : p.tone ? P.acc2 : P.acc;
      c.beginPath(); c.arc(p.x, p.y, p.r + w * 0.8, 0, TAU); c.fill();
    });
    text(c, dateLong(d), 120, 210, 15, P.acc2, { maxW: 220 });
  },
});
})();
