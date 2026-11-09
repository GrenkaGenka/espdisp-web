// Сцены: страница сама рисует картинку (часы и др.) и шлёт на плату только изменившиеся области.
// Источник даёт состояние, скин его рисует. Тема — общие цвета всех скинов, параметры скина — по схеме params:
// по ней страница строит форму настроек. Устройство и план — docs/scenes.md.
// Модуль без DOM: рисует в переданный 2D-контекст, сравнение и RGB565 — над массивами (тесты — web/tests/scenes.test.mjs).
// Живые данные (музыка, уведомления) приходят со страницы через Scene.feed; обработка обложки и фильтр уведомлений — чистые функции.

const SANS = 'system-ui, "Segoe UI", -apple-system, sans-serif';
const MONO = 'ui-monospace, Consolas, "Cascadia Mono", "Courier New", monospace';

// Тёмный фон — основа: у TN-панели ILI9486 узкие углы обзора, на светлых заливках видна засветка («Бумага» — для любителей).
// dim — погашенные элементы и дорожки, card — подложки (карточки flip, колбы nixie).
export const THEMES = {
  night: { name: "Ночь", bg: "#000000", fg: "#ffffff", muted: "#a7aeb8", dim: "#1e2228", card: "#16191e", accent: "#ffb000", accent2: "#4cc2ff", font: SANS },
  amber: { name: "Янтарь", bg: "#000000", fg: "#ffb000", muted: "#a86f00", dim: "#2b1c00", card: "#1a1200", accent: "#ffd27a", accent2: "#ff6a00", font: SANS },
  term: { name: "Терминал", bg: "#000000", fg: "#3dff6e", muted: "#1f9e40", dim: "#06260f", card: "#04170a", accent: "#b8ffcc", accent2: "#33ccff", font: MONO },
  contrast: { name: "Контраст", bg: "#000000", fg: "#ffffff", muted: "#ffff00", dim: "#333333", card: "#202020", accent: "#ffff00", accent2: "#00ffff", font: SANS },
  paper: { name: "Бумага", bg: "#f2efe6", fg: "#111111", muted: "#6b6760", dim: "#d9d4c7", card: "#e4dfd2", accent: "#c0392b", accent2: "#1f5fa8", font: SANS },
};

// ---------- рисование ----------

const P2 = (n) => String(n).padStart(2, "0");
const hour = (H, h24) => (h24 ? H : (H + 11) % 12 + 1);
const font = (c, px, th, weight = 500, fam = th.font) => { c.font = `${weight} ${Math.max(6, Math.round(px))}px ${fam}`; };
const dateRu = (d) => d.toLocaleDateString("ru-RU", { weekday: "long", day: "numeric", month: "long" });

function rgb(hex) { const n = parseInt(hex.slice(1), 16); return [n >> 16, (n >> 8) & 255, n & 255]; }
const rgba = (hex, a) => `rgba(${rgb(hex).join(",")},${a})`;
/** Цвет между a и b (t = 0 — a, 1 — b): плоские оттенки вместо прозрачности и градиентов (в RGB565 они дают полосы). */
function mix(a, b, t) {
  const x = rgb(a), y = rgb(b);
  return `#${x.map((v, i) => Math.round(v + (y[i] - v) * t).toString(16).padStart(2, "0")).join("")}`;
}

/** Ширина знакоместа цифры текущим шрифтом: цифры одной ширины — время не «прыгает». */
function cell(c) { let w = 0; for (const ch of "0123456789") w = Math.max(w, c.measureText(ch).width); return w; }
const narrow = (ch) => ch === ":" || ch === "." || ch === " ";
const narrowW = (c) => c.measureText(":").width * 1.4;

function digitsWidth(c, text) {
  const cw = cell(c), nw = narrowW(c);
  let w = 0;
  for (const ch of text) w += narrow(ch) ? nw : cw;
  return w;
}

/** Цифры от левого края x0 по базовой линии y, color(i, ch) — цвет знака. Возвращает ширину. */
function drawDigits(c, text, x0, y, color) {
  const cw = cell(c), nw = narrowW(c);
  let x = x0;
  c.textAlign = "center";
  [...text].forEach((ch, i) => {
    const w = narrow(ch) ? nw : cw;
    c.fillStyle = color(i, ch);
    c.fillText(ch, Math.round(x + w / 2), y);
    x += w;
  });
  return x - x0;
}

/** Базовая линия, при которой цифры текущего шрифта стоят по центру cy. */
function baseFor(c, cy) {
  const m = c.measureText("0");
  return Math.round(cy + (m.actualBoundingBoxAscent - m.actualBoundingBoxDescent) / 2);
}

/** Кегль, при котором text (цифры — digits) не шире maxW и не больше maxPx. */
function fitPx(c, text, maxW, maxPx, th, weight = 500, digits = false) {
  font(c, 100, th, weight);
  const w = digits ? digitsWidth(c, text) : c.measureText(text).width;
  return Math.max(6, Math.min(maxPx, Math.floor(100 * maxW / Math.max(1, w))));
}

/** Слова по строкам шириной не больше maxW (текущим шрифтом). */
function wrap(c, text, maxW) {
  const lines = [];
  let line = "";
  for (const word of text.split(" ")) {
    const t = line ? `${line} ${word}` : word;
    if (line && c.measureText(t).width > maxW) { lines.push(line); line = word; } else line = t;
  }
  if (line) lines.push(line);
  return lines;
}

function roundRect(c, x, y, w, h, r) {
  c.beginPath();
  c.roundRect(Math.round(x), Math.round(y), Math.round(w), Math.round(h), r);
}

// ---------- текст: чистка, многоточие, перенос по строкам ----------
// Данные приходят снаружи (названия треков, уведомления): любые длины, переводы строк, эмодзи.

/** Одна строка без переводов строк и лишних пробелов, не длиннее max знаков (длинный текст не тормозит измерение). */
export function clean(s, max = 400) { return [...String(s ?? "").replace(/\s+/g, " ").trim()].slice(0, max).join(""); }

/** Наибольшее n, при котором chars[0..n) + tail не шире maxW (текущий шрифт c). */
function fitCount(c, chars, maxW, tail = "") {
  let lo = 0, hi = chars.length;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (c.measureText(chars.slice(0, mid).join("") + tail).width <= maxW) lo = mid; else hi = mid - 1;
  }
  return lo;
}

/** Текст одной строкой не шире maxW; лишнее — «…». */
export function ellipsize(c, text, maxW) {
  const s = clean(text);
  if (c.measureText(s).width <= maxW) return s;
  const chars = [...s];
  return chars.slice(0, fitCount(c, chars, maxW, "…")).join("").trimEnd() + "…";
}

/** Текст по строкам шириной не больше maxW, не больше maxLines строк (в последней — «…»). Слово шире строки режется по знакам. */
export function wrapText(c, text, maxW, maxLines = 99) {
  const fits = (s) => c.measureText(s).width <= maxW;
  const out = [];
  let line = "";
  for (let word of clean(text).split(" ")) {
    if (!word) continue;
    const t = line ? `${line} ${word}` : word;
    if (fits(t)) { line = t; continue; }
    if (line) { out.push(line); line = ""; }
    while (!fits(word)) {
      const chars = [...word], n = Math.max(1, fitCount(c, chars, maxW));
      out.push(chars.slice(0, n).join(""));
      word = chars.slice(n).join("");
      if (!word) break;
    }
    line = word;
  }
  if (line) out.push(line);
  maxLines = Math.max(1, maxLines);
  if (out.length > maxLines) out.push(ellipsize(c, out.splice(maxLines - 1).join(" "), maxW));
  return out;
}

/** Блоки текста [{text, px, weight, color, max}] -> строки по ширине w. Пустые блоки пропускаются. */
function layoutText(c, th, w, specs) {
  return specs.filter((s) => s.text).map((s) => {
    font(c, s.px, th, s.weight);
    return { ...s, lines: wrapText(c, s.text, w, s.max), lh: Math.round(s.px * 1.2) };
  });
}
const blockH = (bl, gap) => bl.reduce((h, b, i) => h + b.lines.length * b.lh + (i ? gap : 0), 0);

/** Блоки текста, которые вместе не выше availH: кегль уменьшается, пока не поместятся (до половины). */
function fitBlocks(c, th, w, availH, specs, gap) {
  let bl;
  for (let k = 1; k >= 0.5; k -= 0.05) {
    bl = layoutText(c, th, w, specs.map((s) => ({ ...s, px: Math.max(12, s.px * k) })));
    if (blockH(bl, gap) <= availH) break;
  }
  return bl;
}

/** Нарисовать блоки сверху вниз от y; x — левый край (align left), центр (center) или правый край (right). Возвращает низ. */
function drawBlocks(c, th, bl, x, y, gap, align = "left") {
  c.textAlign = align;
  bl.forEach((b, i) => {
    if (i) y += gap;
    font(c, b.px, th, b.weight);
    c.fillStyle = b.color;
    for (const l of b.lines) { c.fillText(l, Math.round(x), Math.round(y + b.lh / 2 + b.px * 0.32)); y += b.lh; }
  });
  return y;
}

/** 3:07 или 1:02:03. */
export function fmtTime(s) {
  s = Math.max(0, Math.floor(+s || 0));
  const h = Math.floor(s / 3600), m = Math.floor(s % 3600 / 60), x = s % 60;
  return h ? `${h}:${P2(m)}:${P2(x)}` : `${m}:${P2(x)}`;
}

/** «только что», «5 мин назад», «3 ч назад», «вчера», «4 дн. назад» по прошедшим миллисекундам. */
export function agoRu(ms) {
  const m = Math.floor(Math.max(0, ms || 0) / 60000);
  if (m < 1) return "только что";
  if (m < 60) return `${m} мин назад`;
  const h = Math.floor(m / 60);
  if (h < 24) return `${h} ч назад`;
  const d = Math.floor(h / 24);
  return d === 1 ? "вчера" : `${d} дн. назад`;
}

// ---------- часы словами ----------

const H_NOM = ["двенадцать", "час", "два", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять", "десять", "одиннадцать"];
const H_GEN = ["двенадцатого", "первого", "второго", "третьего", "четвёртого", "пятого", "шестого", "седьмого", "восьмого",
  "девятого", "десятого", "одиннадцатого"];
const MIN_NOM = { 5: "пять минут", 10: "десять минут", 20: "двадцать минут", 25: "двадцать пять минут" };
const MIN_GEN = { 5: "пяти", 10: "десяти", 20: "двадцати", 25: "двадцати пяти" };
const partOfDay = (h) => (h < 4 ? "ночи" : h < 12 ? "утра" : h < 17 ? "дня" : "вечера");

/** «без четверти шесть вечера»: время H:M словами с точностью step минут (5 или 15); part — добавить «утра/дня…». */
export function phrase(H, M, step = 5, part = false) {
  let m = Math.round(M / step) * step, h = H;
  if (m === 60) { m = 0; h = (h + 1) % 24; }
  const next = (h + 1) % 24;
  const special = (hh) => (hh === 0 ? "полночь" : hh === 12 ? "полдень" : null);
  const tail = (hh) => (part && !special(hh) ? ` ${partOfDay(hh)}` : "");
  if (m === 0) return special(h) ?? `ровно ${H_NOM[h % 12]}${tail(h)}`;
  if (m === 15) return `четверть ${H_GEN[next % 12]}${tail(next)}`;
  if (m === 30) return `половина ${H_GEN[next % 12]}${tail(next)}`;
  if (m < 30) return `${MIN_NOM[m]} ${H_GEN[next % 12]}${tail(next)}`;
  const word = m === 45 ? "четверти" : MIN_GEN[60 - m];
  return `без ${word} ${special(next) ?? H_NOM[next % 12]}${tail(next)}`;
}

// ---------- семисегментные цифры ----------

const SEG = ["abcdef", "bc", "abdeg", "abcdg", "bcfg", "acdfg", "acdefg", "abc", "abcdefg", "abcdfg"];

/** Цифра d в прямоугольнике (x, y, w, h), толщина сегмента t; off — цвет погашенных (null — не рисовать). */
function segDigit(c, d, x, y, w, h, t, on, off) {
  const g = t * 0.12, x0 = x + t / 2, x1 = x + w - t / 2, y0 = y + t / 2, ym = y + h / 2, y1 = y + h - t / 2, k = t / 2;
  const hor = (xa, yy, xb) => [[xa, yy], [xa + k, yy - k], [xb - k, yy - k], [xb, yy], [xb - k, yy + k], [xa + k, yy + k]];
  const ver = (xx, ya, yb) => [[xx, ya], [xx + k, ya + k], [xx + k, yb - k], [xx, yb], [xx - k, yb - k], [xx - k, ya + k]];
  const segs = {
    a: hor(x0 + g, y0, x1 - g), g: hor(x0 + g, ym, x1 - g), d: hor(x0 + g, y1, x1 - g),
    f: ver(x0, y0 + g, ym - g), b: ver(x1, y0 + g, ym - g), e: ver(x0, ym + g, y1 - g), c: ver(x1, ym + g, y1 - g),
  };
  for (const [name, pts] of Object.entries(segs)) {
    const lit = SEG[d].includes(name);
    if (!lit && !off) continue;
    c.fillStyle = lit ? on : off;
    c.beginPath();
    pts.forEach(([px, py], i) => (i ? c.lineTo(px, py) : c.moveTo(px, py)));
    c.closePath();
    c.fill();
  }
}

// ---------- скины часов ----------
// draw(c, t, p, th, W, H, mem): t — состояние источника, p — параметры (цвета уже из темы, если свои не заданы),
// mem — память скина между кадрами (анимация flip). Вернуть число — перерисовать через столько мс (анимация).
// period(p) — как часто меняется картинка без анимации: 1000 — с секундами, 60000 — без.

const H24 = { key: "h24", type: "bool", label: "24 часа", def: true };

const CLOCK_SKINS = [
  {
    id: "big", name: "Крупные цифры",
    params: [
      H24,
      { key: "seconds", type: "select", label: "Секунды", options: [["bar", "полоса"], ["digits", "цифры"], ["no", "нет"]], def: "bar" },
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "blink", type: "bool", label: "Мигать двоеточием", def: true },
      { key: "size", type: "range", label: "Размер цифр, %", min: 60, max: 100, def: 100 },
      { key: "color", type: "color", label: "Цвет цифр", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет даты и секунд", theme: "accent" },
    ],
    period: (p) => (p.seconds !== "no" || p.blink ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      const hm = `${P2(hour(t.H, p.h24))}:${P2(t.M)}`, secs = p.seconds === "digits";
      const cy = p.date ? H * 0.42 : H * 0.48;
      let px = fitPx(c, hm, W * 0.92 * (secs ? 0.8 : 1), H * 0.5, th, 600, true) * p.size / 100;
      font(c, px, th, 600);
      const wMain = digitsWidth(c, hm);
      let wSec = 0;
      if (secs) { font(c, px * 0.38, th, 600); wSec = digitsWidth(c, "00") + px * 0.08; font(c, px, th, 600); }
      const x0 = Math.round((W - wMain - wSec) / 2), y = baseFor(c, cy);
      const colon = p.blink && t.S % 2 ? th.dim : p.color;
      drawDigits(c, hm, x0, y, (i, ch) => (ch === ":" ? colon : p.color));
      if (secs) {
        font(c, px * 0.38, th, 600);
        drawDigits(c, P2(t.S), x0 + wMain + px * 0.08, y, () => p.accent);
      }
      if (p.date) {
        const s = dateRu(t.d);
        font(c, fitPx(c, s, W * 0.9, H * 0.085, th), th);
        c.fillStyle = p.accent;
        c.textAlign = "center";
        c.fillText(s, Math.round(W / 2), Math.round(H * 0.8));
      }
      if (p.seconds === "bar") {
        const bw = Math.round(W * 0.84), bh = Math.max(3, Math.round(H * 0.015)), bx = Math.round((W - bw) / 2), by = H - bh - Math.round(H * 0.05);
        c.fillStyle = th.dim; c.fillRect(bx, by, bw, bh);
        c.fillStyle = p.accent; c.fillRect(bx, by, Math.round(bw * t.S / 59), bh);
      }
    },
  },
  {
    id: "seg", name: "7-сегмент",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Секунды", def: false },
      { key: "off", type: "bool", label: "Погашенные сегменты", def: true },
      { key: "slant", type: "bool", label: "Наклон", def: true },
      { key: "color", type: "color", label: "Цвет сегментов", theme: "accent" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      // ширина в долях высоты цифры: 4 цифры по 0.5, промежутки 0.12, двоеточие 0.26; секунды — вдвое меньше
      const unit = 4 * 0.5 + 2 * 0.12 + 0.26 + (p.seconds ? 0.1 + 2 * 0.25 + 0.06 : 0);
      const dh = Math.min(H * 0.62, (W * 0.9) / unit), dw = dh * 0.5, gap = dh * 0.12, t2 = dh * 0.13;
      const off = p.off ? mix(th.bg, p.color, 0.1) : null;
      let x = (W - unit * dh) / 2;
      const y = (H - dh) / 2;
      c.save();
      if (p.slant) c.transform(1, 0, -0.07, 1, 0.07 * H / 2, 0);
      const hh = P2(hour(t.H, p.h24)), mm = P2(t.M);
      for (const [i, ch] of [...hh + mm].entries()) {
        if (i === 2) {
          const cx = x + dh * 0.13 - t2 / 2;
          c.fillStyle = p.color;
          c.fillRect(Math.round(cx), Math.round(y + dh * 0.3 - t2 / 2), Math.round(t2), Math.round(t2));
          c.fillRect(Math.round(cx), Math.round(y + dh * 0.7 - t2 / 2), Math.round(t2), Math.round(t2));
          x += dh * 0.26;
        }
        segDigit(c, +ch, x, y, dw, dh, t2, p.color, off);
        x += dw + (i === 1 ? 0 : gap);
      }
      if (p.seconds) {
        x += dh * 0.1 - gap;
        const sh = dh * 0.5;
        for (const ch of P2(t.S)) { segDigit(c, +ch, x, y + dh - sh, sh * 0.5, sh, t2 * 0.6, p.color, off); x += sh * 0.5 + dh * 0.06; }
      }
      c.restore();
    },
  },
  {
    id: "analog", name: "Аналог",
    params: [
      { key: "seconds", type: "bool", label: "Секундная стрелка", def: true },
      { key: "numbers", type: "select", label: "Цифры", options: [["4", "12, 3, 6, 9"], ["12", "все"], ["no", "нет"]], def: "4" },
      { key: "minutes", type: "bool", label: "Минутные метки", def: true },
      { key: "date", type: "bool", label: "Число", def: true },
      { key: "color", type: "color", label: "Цвет стрелок", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет секундной", theme: "accent" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      const cx = W / 2, cy = H / 2, r = Math.min(W, H) * 0.46;
      const at = (a, rr) => [cx + Math.sin(a) * rr, cy - Math.cos(a) * rr];
      c.lineCap = "round";
      for (let i = 0; i < 60; i++) {
        const big = i % 5 === 0;
        if (!big && !p.minutes) continue;
        const a = (i * Math.PI) / 30, l = big ? r * 0.12 : r * 0.04;
        c.strokeStyle = big ? p.color : th.muted;
        c.lineWidth = big ? Math.max(2, r * 0.035) : Math.max(1, r * 0.012);
        c.beginPath(); c.moveTo(...at(a, r - l)); c.lineTo(...at(a, r)); c.stroke();
      }
      if (p.numbers !== "no") {
        font(c, r * 0.17, th, 500);
        c.fillStyle = th.muted; c.textAlign = "center";
        for (let n = 1; n <= 12; n++) {
          if (p.numbers === "4" && n % 3) continue;
          const [x, y] = at((n * Math.PI) / 6, r * 0.72);
          c.fillText(String(n), Math.round(x), baseFor(c, y));
        }
      }
      if (p.date) {
        font(c, r * 0.12, th, 500);
        const s = String(t.d.getDate());
        c.fillStyle = th.accent2; c.textAlign = "center";
        c.fillText(s, Math.round(cx + r * 0.42), baseFor(c, cy));
      }
      const hand = (a, len, w, color, tail = 0) => {
        c.strokeStyle = color; c.lineWidth = w;
        c.beginPath(); c.moveTo(...at(a + Math.PI, tail)); c.lineTo(...at(a, len)); c.stroke();
      };
      hand(((t.H % 12) + t.M / 60) * (Math.PI / 6), r * 0.5, Math.max(4, r * 0.075), p.color);
      hand((t.M + (p.seconds ? t.S / 60 : 0)) * (Math.PI / 30), r * 0.8, Math.max(3, r * 0.05), p.color);
      if (p.seconds) hand(t.S * (Math.PI / 30), r * 0.88, Math.max(1.5, r * 0.018), p.accent, r * 0.15);
      c.fillStyle = p.seconds ? p.accent : p.color;
      c.beginPath(); c.arc(cx, cy, Math.max(3, r * 0.045), 0, Math.PI * 2); c.fill();
    },
  },
  {
    id: "words", name: "Словами",
    params: [
      { key: "step", type: "select", label: "Точность", options: [[5, "5 минут"], [15, "15 минут"]], def: 5 },
      { key: "part", type: "bool", label: "Утра / дня / вечера", def: true },
      { key: "digits", type: "bool", label: "Цифры внизу", def: true },
      { key: "color", type: "color", label: "Цвет текста", theme: "fg" },
    ],
    period: () => 60000,
    draw(c, t, p, th, W, H) {
      const text = phrase(t.H, t.M, p.step, p.part);
      const boxW = W * 0.88, boxH = H * (p.digits ? 0.58 : 0.7), cy = H * (p.digits ? 0.44 : 0.5);
      let px = Math.min(H * 0.22, W * 0.2), lines;
      for (; ; px -= 2) {  // крупнейший кегль, при котором фраза помещается в рамку
        font(c, px, th, 600);
        lines = wrap(c, text, boxW);
        if ((lines.length * px * 1.15 <= boxH && lines.every((l) => c.measureText(l).width <= boxW)) || px <= 12) break;
      }
      c.fillStyle = p.color; c.textAlign = "center";
      const lh = px * 1.15, y0 = cy - (lines.length - 1) * lh / 2;
      lines.forEach((l, i) => c.fillText(l, Math.round(W / 2), baseFor(c, y0 + i * lh)));
      if (p.digits) {
        font(c, H * 0.08, th, 500);
        c.fillStyle = th.muted;
        const s = `${P2(t.H)}:${P2(t.M)}`;
        drawDigits(c, s, Math.round((W - digitsWidth(c, s)) / 2), baseFor(c, H * 0.86), () => th.muted);
      }
    },
  },
  {
    id: "rings", name: "Кольца",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Кольцо секунд", def: true },
      { key: "width", type: "range", label: "Толщина колец", min: 6, max: 24, def: 14 },
      { key: "time", type: "bool", label: "Время в центре", def: true },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      const cx = W / 2, cy = H / 2, R = Math.min(W, H) * 0.45 - p.width / 2, step = p.width * 1.6;
      const rings = [[((t.H % 12) + t.M / 60) / 12, th.accent], [t.M / 60, th.accent2]];
      if (p.seconds) rings.push([t.S / 60, th.fg]);
      c.lineWidth = p.width; c.lineCap = "round";
      rings.forEach(([f, color], i) => {
        const rr = R - i * step;
        c.strokeStyle = th.dim;
        c.beginPath(); c.arc(cx, cy, rr, 0, Math.PI * 2); c.stroke();
        if (f <= 0) return;
        c.strokeStyle = color;
        c.beginPath(); c.arc(cx, cy, rr, -Math.PI / 2, -Math.PI / 2 + f * Math.PI * 2); c.stroke();
      });
      if (p.time) {
        const inner = R - rings.length * step;
        const s = `${P2(hour(t.H, p.h24))}:${P2(t.M)}`;
        font(c, fitPx(c, s, inner * 1.5, inner * 0.7, th, 600, true), th, 600);
        drawDigits(c, s, Math.round(cx - digitsWidth(c, s) / 2), baseFor(c, cy), () => th.fg);
      }
    },
  },
  {
    id: "flip", name: "Flip",
    params: [
      H24,
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "anim", type: "bool", label: "Переворот (3 кадра)", def: true },
      { key: "card", type: "color", label: "Цвет карточек", theme: "card" },
      { key: "color", type: "color", label: "Цвет цифр", theme: "fg" },
    ],
    period: () => 60000,
    draw(c, t, p, th, W, H, mem) {
      const vals = [P2(hour(t.H, p.h24)), P2(t.M)];
      const gap = W * 0.04, cw = Math.min(W * 0.42, (H * 0.68) / 1.05), ch = Math.min(H * (p.date ? 0.62 : 0.72), cw * 1.05);
      const x0 = (W - 2 * cw - gap) / 2, y0 = (H - ch) / 2 - (p.date ? H * 0.06 : 0);
      const DUR = 360;
      let again = 0;
      mem.cards ??= [];
      vals.forEach((v, i) => {
        const m = (mem.cards[i] ??= { v, old: v, t0: 0 });
        if (m.v !== v) { m.old = m.v; m.v = v; m.t0 = t.now; }
        const k = p.anim ? Math.min(1, (t.now - m.t0) / DUR) : 1;
        if (k < 1) again = 120;  // ~3 кадра на переворот: плавная анимация на плате всё равно не выйдет
        flipCard(c, x0 + i * (cw + gap), y0, cw, ch, m.v, m.old, k, th, p);
      });
      if (p.date) {
        const s = dateRu(t.d);
        font(c, fitPx(c, s, W * 0.9, H * 0.08, th), th);
        c.fillStyle = th.muted; c.textAlign = "center";
        c.fillText(s, Math.round(W / 2), Math.round(y0 + ch + H * 0.11));
      }
      return again;
    },
  },
  {
    id: "nixie", name: "Nixie",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Секунды", def: true },
      { key: "stack", type: "bool", label: "Видны погашенные цифры", def: true },
      { key: "color", type: "color", label: "Цвет свечения", theme: "accent" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      const ds = P2(hour(t.H, p.h24)) + P2(t.M) + (p.seconds ? P2(t.S) : "");
      const n = ds.length, pairs = n / 2, dot = W * 0.035;
      const tw = Math.min((W * 0.94 - (pairs - 1) * dot) / n * 0.92, H * 0.42), tg = tw * 0.08, th2 = Math.min(H * 0.72, tw * 2.1);
      const total = n * tw + (n - pairs) * tg + (pairs - 1) * dot;
      let x = (W - total) / 2;
      const y = (H - th2) / 2, glass = mix(th.bg, p.color, 0.05), edge = mix(th.bg, p.color, 0.22);
      const px = th2 * 0.62, base = y + th2 * 0.5;
      [...ds].forEach((d, i) => {
        roundRect(c, x, y, tw, th2, tw * 0.4);
        c.fillStyle = glass; c.fill();
        c.strokeStyle = edge; c.lineWidth = 1.5; c.stroke();
        c.strokeStyle = mix(th.bg, p.color, 0.08); c.lineWidth = 1;  // сетка-анод
        for (let gx = x + 5; gx < x + tw - 3; gx += 6) { c.beginPath(); c.moveTo(Math.round(gx) + 0.5, y + th2 * 0.12); c.lineTo(Math.round(gx) + 0.5, y + th2 * 0.88); c.stroke(); }
        font(c, px, th, 300, SANS);
        c.textAlign = "center";
        const bx = Math.round(x + tw / 2), by = baseFor(c, base);
        if (p.stack) {
          c.strokeStyle = mix(th.bg, p.color, 0.13); c.lineWidth = 1;
          for (const o of "0123456789") if (o !== d) c.strokeText(o, bx, by);
        }
        c.lineJoin = "round";
        c.strokeStyle = mix(th.bg, p.color, 0.3); c.lineWidth = Math.max(3, px * 0.12); c.strokeText(d, bx, by);
        c.strokeStyle = mix(th.bg, p.color, 0.6); c.lineWidth = Math.max(2, px * 0.06); c.strokeText(d, bx, by);
        c.fillStyle = mix(p.color, "#ffffff", 0.35); c.fillText(d, bx, by);
        x += tw;
        if (i % 2 === 1 && i < n - 1) {
          c.fillStyle = p.color;
          for (const fy of [0.38, 0.62]) { c.beginPath(); c.arc(x + dot / 2, y + th2 * fy, Math.max(2, dot * 0.16), 0, Math.PI * 2); c.fill(); }
          x += dot;
        } else x += tg;
      });
    },
  },
  {
    id: "world", name: "Мировое время",
    params: [
      H24,
      { key: "zones", type: "text", label: "Города (Имя=Зона; …)", def: "Лондон=Europe/London; Нью-Йорк=America/New_York; Токио=Asia/Tokyo" },
      { key: "color", type: "color", label: "Цвет местного времени", theme: "fg" },
    ],
    period: () => 60000,
    draw(c, t, p, th, W, H) {
      const local = `${P2(hour(t.H, p.h24))}:${P2(t.M)}`;
      font(c, fitPx(c, local, W * 0.6, H * 0.34, th, 600, true), th, 600);
      drawDigits(c, local, Math.round((W - digitsWidth(c, local)) / 2), baseFor(c, H * 0.24), () => p.color);
      const ds = dateRu(t.d);
      font(c, fitPx(c, ds, W * 0.9, H * 0.065, th), th);
      c.fillStyle = th.muted; c.textAlign = "center";
      c.fillText(ds, Math.round(W / 2), Math.round(H * 0.45));
      const zones = parseZones(p.zones).slice(0, 3);
      if (!zones.length) return;
      const colW = W / zones.length, dayOf = (d, tz) => new Intl.DateTimeFormat("en-CA", { timeZone: tz, year: "numeric", month: "2-digit", day: "2-digit" }).format(d);
      const today = dayOf(t.d, undefined);
      zones.forEach(({ name, tz }, i) => {
        const cx = colW * i + colW / 2;
        let s = "--:--", day = "";
        try {
          const parts = new Intl.DateTimeFormat("ru-RU", { timeZone: tz, hour: "2-digit", minute: "2-digit", hourCycle: p.h24 ? "h23" : "h12" }).formatToParts(t.d);
          s = `${parts.find((x) => x.type === "hour").value.padStart(2, "0")}:${parts.find((x) => x.type === "minute").value}`;
          const other = dayOf(t.d, tz);
          day = other > today ? "+1 день" : other < today ? "−1 день" : "";
        } catch { day = "нет зоны"; }
        c.fillStyle = th.dim;
        c.fillRect(Math.round(colW * i + colW * 0.08), Math.round(H * 0.53), Math.round(colW * 0.84), 2);
        font(c, fitPx(c, name, colW * 0.86, H * 0.07, th), th);
        c.fillStyle = th.muted; c.textAlign = "center";
        c.fillText(name, Math.round(cx), Math.round(H * 0.63));
        font(c, fitPx(c, s, colW * 0.8, H * 0.16, th, 600, true), th, 600);
        drawDigits(c, s, Math.round(cx - digitsWidth(c, s) / 2), Math.round(H * 0.82), () => th.fg);
        if (day) {
          font(c, H * 0.055, th);
          c.fillStyle = th.accent; c.textAlign = "center";
          c.fillText(day, Math.round(cx), Math.round(H * 0.93));
        }
      });
    },
  },
];

/** «Лондон=Europe/London; Токио=Asia/Tokyo» -> [{name, tz}]. */
export function parseZones(s) {
  return String(s || "").split(/[;\n]/).map((x) => x.trim()).filter(Boolean).map((x) => {
    const [name, tz] = x.includes("=") ? x.split("=").map((y) => y.trim()) : [x.split("/").pop().replace(/_/g, " "), x];
    return { name, tz };
  });
}

/** Карточка flip: k — фаза переворота 0..1 (1 — покой). До середины падает верхняя половина старой цифры,
 *  после — опускается нижняя половина новой. */
function flipCard(c, x, y, w, h, cur, old, k, th, p) {
  const mid = Math.round(y + h / 2), r = Math.max(4, w * 0.06);
  font(c, h * 0.78, th, 600);
  const base = baseFor(c, y + h / 2);
  const half = (text, top, sy = 1) => {
    c.save();
    c.beginPath();
    top ? c.rect(x, y, w, mid - y) : c.rect(x, mid, w, y + h - mid);
    c.clip();
    c.translate(0, mid); c.scale(1, sy); c.translate(0, -mid);
    roundRect(c, x, y, w, h, r);
    c.fillStyle = p.card; c.fill();
    c.fillStyle = p.color; c.textAlign = "center";
    const dw = digitsWidth(c, text);
    drawDigits(c, text, Math.round(x + (w - dw) / 2), base, () => p.color);
    c.restore();
  };
  half(cur, true);
  half(k < 1 ? old : cur, false);
  if (k < 0.5) half(old, true, Math.max(0.05, 1 - 2 * k));
  else if (k < 1) half(cur, false, Math.max(0.05, 2 * k - 1));
  c.fillStyle = th.bg;
  c.fillRect(Math.round(x), mid - 1, Math.round(w), Math.max(2, Math.round(h * 0.012)));
}

// ---------- обложка: постер и дизеринг ----------
// Функции над ImageData-подобным {data, width, height} (RGBA), меняют data на месте и возвращают тот же объект.

const BAYER4 = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5];

/** Постеризация: levels уровней на канал (4 — 64 цвета). */
export function posterize(img, levels = 4) {
  const d = img.data, k = levels - 1;
  for (let i = 0; i < d.length; i += 4) for (let j = 0; j < 3; j++) d[i + j] = Math.round(Math.round(d[i + j] * k / 255) * 255 / k);
  return img;
}

/** Упорядоченный дизеринг (матрица Байера 4×4) до уровней RGB565 [R, G, B]: значения такие, что плата (отбрасывающая
 *  младшие биты) получает ровно выбранный уровень, а плавные переходы вместо полос дают мелкий узор. */
export function dither(img, levels = [32, 64, 32]) {
  const { data: d, width: w, height: h } = img;
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const t = (BAYER4[(y & 3) * 4 + (x & 3)] + 0.5) / 16, i = (y * w + x) * 4;
    for (let j = 0; j < 3; j++) {
      const n = levels[j] - 1;
      d[i + j] = Math.round(Math.min(n, Math.floor(d[i + j] * n / 255 + t)) * 255 / n);
    }
  }
  return img;
}

/** Обложка для области w×h: вписана с обрезкой по центру и обработана; результат кэшируется в mem (по обложке, режиму и размеру).
 *  Возвращает {img, sx, sy, sw, sh} для drawImage. Без OffscreenCanvas (тесты) — исходник без обработки. */
function coverSource(mem, st, mode, w, h) {
  const bmp = st.cover, key = `${st.coverId}|${mode}|${w}x${h}`;
  if (mem.cv?.key === key) return mem.cv.src;
  const k = Math.max(w / bmp.width, h / bmp.height), sw = w / k, sh = h / k, sx = (bmp.width - sw) / 2, sy = (bmp.height - sh) / 2;
  let src = { img: bmp, sx, sy, sw, sh };
  if (typeof OffscreenCanvas !== "undefined") {
    const oc = new OffscreenCanvas(w, h), x = oc.getContext("2d", { willReadFrequently: true });
    x.imageSmoothingQuality = "high";
    x.drawImage(bmp, sx, sy, sw, sh, 0, 0, w, h);
    if (mode !== "raw") {
      const id = x.getImageData(0, 0, w, h);
      (mode === "poster" ? posterize : dither)(id);
      x.putImageData(id, 0, 0);
    }
    src = { img: oc, sx: 0, sy: 0, sw: w, sh: h };
  }
  mem.cv = { key, src };
  return src;
}

/** Обложка в прямоугольник (x, y, w, h); без обложки — заглушка с нотой (по центру видимой части высотой vis). radius > 0 — скруглённые углы. */
function drawCover(c, mem, st, th, mode, x, y, w, h, radius = 0, vis = h) {
  [x, y, w, h] = [x, y, w, h].map(Math.round);
  c.save();
  if (radius) { roundRect(c, x, y, w, h, radius); c.clip(); }
  if (st.cover) {
    const r = coverSource(mem, st, mode, w, h);
    c.drawImage(r.img, r.sx, r.sy, r.sw, r.sh, x, y, w, h);
  } else {
    c.fillStyle = th.card;
    c.fillRect(x, y, w, h);
    font(c, Math.min(w, vis) * 0.5, th, 400);
    c.fillStyle = mix(th.card, th.muted, 0.5);
    c.textAlign = "center";
    c.fillText("♪", x + Math.round(w / 2), baseFor(c, y + vis / 2));
  }
  c.restore();
}

// ---------- «Сейчас играет» ----------

/** Позиция трека (с) на момент now: играет — досчитывается от замера (m.at), не дальше длительности. */
export function mediaPos(m, now) {
  if (!m) return 0;
  let p = (+m.position || 0) + (m.playing ? (now - (+m.at || now)) / 1000 : 0);
  if (m.duration > 0) p = Math.min(p, m.duration);
  return Math.max(0, p);
}

const clockPart = (now) => { const d = new Date(now); return { now, d, H: d.getHours(), M: d.getMinutes(), S: d.getSeconds() }; };

/** data: {status: {available, reason, hint}, media: {...событие media}, cover: ImageBitmap|null, coverId}.
 *  mode: wait — данных ещё нет, off — источник недоступен, idle — ничего не играет, play — трек (играет или пауза). */
function mediaState(now, data) {
  const base = clockPart(now), m = data?.media, status = data?.status;
  if (status?.available === false || m?.available === false) return { ...base, mode: "off", reason: clean(status?.reason, 120) };
  if (!m) return { ...base, mode: "wait" };
  const title = clean(m.title, 200);
  if (!title) return { ...base, mode: "idle" };
  return { ...base, mode: "play", title, artist: clean(m.artist, 200), album: clean(m.album, 200), app: clean(m.app, 40),
    playing: !!m.playing, pos: mediaPos(m, now), dur: m.duration > 0 ? +m.duration : 0, cover: data.cover ?? null, coverId: data.coverId ?? null };
}

/** Заглушка вместо скина: заголовок и пояснение; clock — крупные часы, а заголовок с пояснением под ними.
 *  Для «нет данных», «недоступен», «пусто». Цвета яркие: приглушённое на TN-панели издали сливается с фоном. */
function placeholder(c, st, th, W, H, title, sub = "", color = th.fg, clock = false) {
  const u = Math.min(W, H), cx = Math.round(W / 2), subColor = mix(th.muted, th.fg, 0.5);
  c.textAlign = "center";
  let ty = H * 0.4, tp;
  if (clock) {
    const s = `${P2(st.H)}:${P2(st.M)}`;
    font(c, fitPx(c, s, W * 0.82, u * 0.4, th, 700, true), th, 700);
    drawDigits(c, s, Math.round((W - digitsWidth(c, s)) / 2), baseFor(c, H * 0.4), () => th.fg);
    ty = H * 0.74;
    tp = fitPx(c, title, W * 0.88, u * 0.085, th, 600);
  } else tp = fitPx(c, title, W * 0.88, u * 0.11, th, 600);
  font(c, tp, th, 600);
  c.fillStyle = color;
  c.fillText(title, cx, baseFor(c, ty));
  if (sub) {
    const px = u * 0.058;
    font(c, px, th, 500);
    c.fillStyle = subColor;
    wrapText(c, sub, W * 0.86, clock ? 1 : 3).forEach((l, i) => c.fillText(l, cx, baseFor(c, ty + tp * 0.9 + px * (0.9 + i * 1.35))));
  }
}

function mediaIdle(c, st, th, W, H) {
  if (st.mode === "off") placeholder(c, st, th, W, H, "Источник недоступен", st.reason, th.accent);
  else if (st.mode === "wait") placeholder(c, st, th, W, H, "Подключение…", "", th.fg);
  else placeholder(c, st, th, W, H, "Ничего не играет", "", th.accent, true);
}

/** Размеры зоны прогресса внизу (полоса и время) — нужны заранее, чтобы отвести под неё место. */
function progressBox(st, p, W, H) {
  const u = Math.min(W, H), bar = p.progress && st.dur > 0, tpx = Math.round(u * 0.058), bh = Math.max(6, Math.round(u * 0.022));
  const h = (p.times ? Math.round(tpx * 1.25) : 0) + (bar ? bh + (p.times ? 4 : 0) : 0);
  return { bar, tpx, bh, h };
}

/** Полоса прогресса и время в самом низу; возвращает верх занятой зоны. Пауза — полоса не цветная, а приглушённая. */
function drawProgress(c, st, p, th, W, H, m) {
  const b = progressBox(st, p, W, H);
  let y = H - m;
  if (p.times) {
    font(c, b.tpx, th, 500);
    c.fillStyle = th.muted;
    const base = y - Math.round(b.tpx * 0.22);
    c.textAlign = "left";
    c.fillText(fmtTime(st.pos), m, base);
    if (st.dur > 0) { c.textAlign = "right"; c.fillText(fmtTime(st.dur), W - m, base); }
    y -= Math.round(b.tpx * 1.25) + (b.bar ? 4 : 0);
  }
  if (b.bar) {
    y -= b.bh;
    c.fillStyle = th.dim;
    c.fillRect(m, y, W - 2 * m, b.bh);
    c.fillStyle = st.playing ? p.accent : th.muted;
    c.fillRect(m, y, Math.round((W - 2 * m) * Math.min(1, st.pos / st.dur)), b.bh);
  }
  return y;
}

const MEDIA_FLAGS = [
  { key: "album", type: "bool", label: "Альбом", def: true },
  { key: "progress", type: "bool", label: "Полоса прогресса", def: true },
  { key: "times", type: "bool", label: "Время", def: true },
];
const COVER_PROC = { key: "proc", type: "select", label: "Обработка обложки",
  options: [["raw", "как есть"], ["poster", "постер"], ["dither", "дизеринг"]], def: "raw" };
const mediaPeriod = (p, st) => (st?.mode === "play" && st.playing ? 1000 : 60000);

const MEDIA_SKINS = [
  {
    id: "cover", name: "Обложка и текст",
    params: [...MEDIA_FLAGS, COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет исполнителя и полосы", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), land = W >= H, zone = drawProgress(c, st, p, th, W, H, m);
      const bottom = zone < H - m ? zone - m : H - m, areaH = bottom - m;
      const specs = [{ text: st.title, px: u * 0.088, weight: 700, color: p.color, max: 2 },
        { text: st.artist, px: u * 0.065, weight: 500, color: p.accent, max: 2 },
        { text: p.album ? st.album : "", px: u * 0.055, weight: 500, color: th.muted, max: 1 }];
      const gap = Math.round(u * 0.025);
      if (land) {
        const S = Math.min(areaH, Math.round(W * 0.42)), x = m + S + m;
        drawCover(c, mem, st, th, p.proc, m, m + (areaH - S) / 2, S, S, u * 0.03);
        const bl = fitBlocks(c, th, W - m - x, areaH, specs, gap);
        drawBlocks(c, th, bl, x, m + (areaH - blockH(bl, gap)) / 2, gap);
      } else {
        const S = Math.min(W - 2 * m, Math.round(areaH * 0.56));
        drawCover(c, mem, st, th, p.proc, (W - S) / 2, m, S, S, u * 0.03);
        const y = m + S + m, bl = fitBlocks(c, th, W - 2 * m, bottom - y, specs, gap);
        drawBlocks(c, th, bl, m, y, gap);
      }
    },
  },
  {
    id: "big", name: "Крупный текст",
    params: [...MEDIA_FLAGS,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет исполнителя и полосы", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H) {
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), zone = drawProgress(c, st, p, th, W, H, m);
      const bottom = zone < H - m ? zone - m : H - m, areaH = bottom - m, gap = Math.round(u * 0.04);
      let bl, px = Math.min(H * 0.2, W * 0.16);
      for (; ; px -= 2) {  // крупнейший кегль названия, при котором весь текст помещается
        bl = layoutText(c, th, W - 2 * m, [{ text: st.title, px, weight: 700, color: p.color, max: 3 },
          { text: st.artist, px: Math.max(15, px * 0.55), weight: 500, color: p.accent, max: 2 },
          { text: p.album ? st.album : "", px: Math.max(14, px * 0.4), weight: 500, color: th.muted, max: 1 }]);
        if (blockH(bl, gap) <= areaH || px <= 20) break;
      }
      drawBlocks(c, th, bl, W / 2, m + Math.max(0, (areaH - blockH(bl, gap)) / 2), gap, "center");
    },
  },
  {
    id: "full", name: "Обложка на весь экран",
    params: [...MEDIA_FLAGS, COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет исполнителя и полосы", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), w = W - 2 * m, gap = Math.round(u * 0.015), zh = progressBox(st, p, W, H).h;
      const bl = fitBlocks(c, th, w, H * 0.5 - zh, [{ text: st.title, px: u * 0.082, weight: 700, color: p.color, max: 2 },
        { text: st.artist, px: u * 0.062, weight: 500, color: p.accent, max: 1 },
        { text: p.album ? st.album : "", px: u * 0.05, weight: 500, color: th.muted, max: 1 }], gap);
      const top = Math.round(H - m - zh - (zh ? Math.round(m * 0.7) : 0) - blockH(bl, gap) - m);
      drawCover(c, mem, st, th, p.proc, 0, 0, W, top);  // по центру видимой части: середина обложки не уходит под плашку
      c.fillStyle = th.bg;  // плашка сплошная: текст на обложке не читался бы, а прозрачность в RGB565 даёт грязные полосы
      c.fillRect(0, top, W, H - top);
      c.fillStyle = p.accent;
      c.fillRect(0, top, W, Math.max(2, Math.round(u * 0.008)));
      drawBlocks(c, th, bl, m, top + m, gap);
      drawProgress(c, st, p, th, W, H, m);
    },
  },
];

// ---------- «Уведомления» ----------

/** Ключ приложения в белом списке: идентификатор, а если его нет — имя. */
export const noteKey = (n) => n.appId || n.app || "?";

/** Известные приложения: их можно разрешить ещё до первого уведомления. Совпадение — по имени или идентификатору:
 *  у Telegram Desktop он «Telegram.TelegramDesktop», у версии из Microsoft Store — другой. */
export const NOTIFY_PRESETS = [{ key: "preset:telegram", name: "Telegram", re: /telegram/i }];
export const presetOf = (n) => NOTIFY_PRESETS.find((p) => p.re.test(`${n.app || ""} ${n.appId || ""}`));

/** Уведомления только от разрешённых приложений (allow — ключи noteKey и NOTIFY_PRESETS); пустой список — ничего. */
export function allowedNotes(list, allow) {
  const a = new Set(allow);
  return list.filter((n) => a.has(noteKey(n)) || a.has(presetOf(n)?.key));
}

/** Добавить уведомление в конец списка (самые старые отбрасываются, максимум max); тот же id повторно — не добавлять. */
export function mergeNote(list, n, max = 50) {
  return list.some((x) => x.id === n.id) ? list : [...list, n].slice(-max);
}

/** data: {status, items: [уведомления от старых к новым, уже отфильтрованные по белому списку], allowed: сколько приложений разрешено}.
 *  recv у уведомления — когда оно пришло на страницу (0 — было в центре уведомлений ещё до подключения: «новым» не считается). */
function notifyState(now, data) {
  const base = clockPart(now), status = data?.status;
  if (status?.available === false) return { ...base, mode: "off", reason: clean(status.reason, 120) };
  if (!data?.items) return { ...base, mode: "wait" };
  const items = data.items.slice(-50).reverse().map((n) => {
    const title = clean(n.title, 200), body = clean(n.body, 400);
    return { app: clean(n.app || n.appId, 60), title: title || body, body: title ? body : "", time: +n.time || +n.recv || now, recv: +n.recv || 0 };
  });
  const day = new Date(now).toDateString();
  return { ...base, mode: "ok", items, allowed: data.allowed ?? 0, today: items.filter((n) => new Date(n.time).toDateString() === day).length };
}

function notifyIdle(c, st, th, W, H, text = "Нет новых уведомлений") {
  if (st.mode === "off") return placeholder(c, st, th, W, H, "Источник недоступен", st.reason, th.accent);
  if (st.mode === "wait") return placeholder(c, st, th, W, H, "Подключение…", "", th.fg);
  if (!st.allowed) return placeholder(c, st, th, W, H, "Приложения не выбраны", "Отметьте их на странице, в блоке «Сцена»", th.accent);
  placeholder(c, st, th, W, H, text, `Сегодня: ${st.today}`, th.accent, true);
}

const HOLD = { key: "hold", type: "range", label: "Держать на экране, с", min: 5, max: 300, def: 30 };
const SHOW_BODY = { key: "body", type: "bool", label: "Показывать текст", def: true };

const NOTIFY_SKINS = [
  {
    id: "card", name: "Карточка",
    params: [HOLD, SHOW_BODY,
      { key: "lines", type: "select", label: "Строк текста", options: [[1, "1"], [2, "2"], [3, "3"]], def: 3 },
      { key: "color", type: "color", label: "Цвет заголовка", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет приложения", theme: "accent" }],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      const n = st.items?.[0];
      if (st.mode !== "ok" || !n || !n.recv || st.now - n.recv >= p.hold * 1000) return notifyIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), pad = Math.round(u * 0.05), x = m + pad, w = W - 2 * (m + pad), gap = Math.round(u * 0.03);
      roundRect(c, m, m, W - 2 * m, H - 2 * m, u * 0.04);
      c.fillStyle = th.card;
      c.fill();
      const hp = Math.round(u * 0.058), hh = Math.round(hp * 1.4);
      font(c, u * 0.05, th, 500);
      const ago = agoRu(st.now - n.time), agoW = c.measureText(ago).width;
      c.textAlign = "right";
      c.fillStyle = th.muted;
      c.fillText(ago, x + w, m + pad + Math.round(hp * 0.95));
      font(c, hp, th, 700);
      c.textAlign = "left";
      c.fillStyle = p.accent;
      c.fillText(ellipsize(c, n.app || "Уведомление", Math.max(40, w - agoW - gap)), x, m + pad + Math.round(hp * 0.95));
      const top = m + pad + hh + gap, hasBody = p.body && n.body;
      const bl = fitBlocks(c, th, w, H - m - pad - top, [{ text: n.title, px: u * 0.1, weight: 700, color: p.color, max: hasBody ? 2 : 4 },
        { text: hasBody ? n.body : "", px: u * 0.064, weight: 500, color: th.muted, max: p.lines }], gap);
      drawBlocks(c, th, bl, x, top, gap);
    },
  },
  {
    id: "feed", name: "Лента",
    params: [SHOW_BODY,
      { key: "rows", type: "select", label: "Записей", options: [[3, "3"], [4, "4"]], def: 4 },
      { key: "color", type: "color", label: "Цвет заголовков", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет приложений", theme: "accent" }],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      if (st.mode !== "ok" || !st.items.length) return notifyIdle(c, st, th, W, H, "Нет уведомлений");
      const u = Math.min(W, H), m = Math.round(u * 0.05), w = W - 2 * m, rowH = (H - 2 * m) / p.rows;
      st.items.slice(0, p.rows).forEach((n, i) => {
        const y = m + i * rowH;
        if (i) { c.fillStyle = th.dim; c.fillRect(m, Math.round(y), w, 1); }
        const ap = u * 0.05, tp = u * 0.07, bp = u * 0.055, body = p.body && n.body;
        const k = Math.min(1, (rowH - 8) / ((ap + tp + (body ? bp : 0)) * 1.25));
        const lh = (px) => px * k * 1.25;
        let ty = y + (rowH - (lh(ap) + lh(tp) + (body ? lh(bp) : 0))) / 2;
        const ago = agoRu(st.now - n.time);
        font(c, ap * k, th, 600);
        const agoW = c.measureText(ago).width;
        c.textAlign = "right"; c.fillStyle = th.muted;
        c.fillText(ago, m + w, Math.round(ty + lh(ap) / 2 + ap * k * 0.32));
        c.textAlign = "left"; c.fillStyle = p.accent;
        c.fillText(ellipsize(c, n.app || "Уведомление", Math.max(40, w - agoW - 10)), m, Math.round(ty + lh(ap) / 2 + ap * k * 0.32));
        ty += lh(ap);
        font(c, tp * k, th, 600);
        c.fillStyle = p.color;
        c.fillText(ellipsize(c, n.title, w), m, Math.round(ty + lh(tp) / 2 + tp * k * 0.32));
        ty += lh(tp);
        if (body) {
          font(c, bp * k, th, 500);
          c.fillStyle = th.muted;
          c.fillText(ellipsize(c, n.body, w), m, Math.round(ty + lh(bp) / 2 + bp * k * 0.32));
        }
      });
    },
  },
  {
    id: "counts", name: "Счётчики",
    params: [{ key: "apps", type: "select", label: "Приложений", options: [[2, "2"], [4, "4"], [6, "6"]], def: 4 },
      { key: "today", type: "bool", label: "Только за сегодня", def: true },
      { key: "color", type: "color", label: "Цвет цифр", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет приложений", theme: "accent" }],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      const day = new Date(st.now).toDateString(), by = new Map();
      for (const n of st.items ?? []) {
        if (p.today && new Date(n.time).toDateString() !== day) continue;
        by.set(n.app, (by.get(n.app) || 0) + 1);
      }
      if (st.mode !== "ok" || !by.size) return notifyIdle(c, st, th, W, H, p.today ? "Сегодня уведомлений нет" : "Нет уведомлений");
      const top = [...by].sort((a, b) => b[1] - a[1]).slice(0, p.apps);
      const u = Math.min(W, H), m = Math.round(u * 0.05), g = Math.round(m * 0.6), cols = p.apps <= 2 && H > W ? 1 : 2, rows = Math.ceil(p.apps / cols);
      const cw = (W - 2 * m - g * (cols - 1)) / cols, ch = (H - 2 * m - g * (rows - 1)) / rows;
      top.forEach(([app, count], i) => {
        const x = m + (i % cols) * (cw + g), y = m + Math.floor(i / cols) * (ch + g), s = count > 999 ? "999+" : String(count);
        roundRect(c, x, y, cw, ch, u * 0.04);
        c.fillStyle = th.card;
        c.fill();
        const np = fitPx(c, s, cw * 0.8, ch * 0.5, th, 700, true);
        font(c, np, th, 700);
        drawDigits(c, s, Math.round(x + (cw - digitsWidth(c, s)) / 2), baseFor(c, y + ch * 0.42), () => p.color);
        const ap = Math.min(u * 0.055, ch * 0.16);
        font(c, ap, th, 600);
        c.fillStyle = p.accent;
        c.textAlign = "center";
        c.fillText(ellipsize(c, app || "Уведомление", cw - 2 * g), Math.round(x + cw / 2), baseFor(c, y + ch * 0.83));
      });
    },
  },
];

// ---------- цвет и тон экрана ----------
// Настройки под TN-панель — свои у каждого экрана (источника): «screen» (трансляция экрана), «clock», «media», «notify».
// Применяются к кадру перед отправкой на плату. Хранятся в store: espd.tone.<источник>.

/** Тоновая кривая под панель: 0 остаётся чёрным, остальное — от lift до 255 по степени curve/100 (меньше 100 — светлее
 *  тёмные и средние). На TN тёмная половина диапазона сливается и зависит от угла — её поднимают над «мёртвой
 *  зоной». 0 и 255 не меняются, поэтому чистые цвета (каналы 0 или 255) остаются как есть. Таблица на 256 значений. */
export function toneLut(lift = 0, curve = 100) {
  const lut = new Uint8Array(256), g = Math.max(0.1, curve / 100);
  for (let v = 1; v < 256; v++) lut[v] = Math.round(lift + (255 - lift) * (v / 255) ** g);
  return lut;
}

/** Параметры: схема для формы на странице и проверки значений. Умолчания ничего не меняют. */
export const TONE_PARAMS = [
  { key: "lift", label: "Подъём тёмных", min: 0, max: 192, step: 1, def: 0, unit: "", title: "Тёмные тона поднимаются над зоной, где TN-панель их не различает; чёрный остаётся чёрным" },
  { key: "curve", label: "Кривая", min: 30, max: 200, step: 5, def: 100, unit: "%", title: "100 — как есть; меньше — светлее тёмные и средние тона, больше — темнее" },
  { key: "contrast", label: "Контраст", min: 50, max: 200, step: 5, def: 100, unit: "%", title: "Растяжение вокруг середины; больше 100 — темнее тени и светлее светлое" },
  { key: "sat", label: "Насыщенность", min: 0, max: 250, step: 5, def: 100, unit: "%", title: "0 — чёрно-белое, больше 100 — ярче цвета (TN-панель их приглушает)" },
  { key: "r", label: "Красный", min: 50, max: 100, step: 1, def: 100, unit: "%", title: "Уровень канала: баланс белого, если панель отдаёт в цвет" },
  { key: "g", label: "Зелёный", min: 50, max: 100, step: 1, def: 100, unit: "%", title: "Уровень канала: баланс белого" },
  { key: "b", label: "Синий", min: 50, max: 100, step: 1, def: 100, unit: "%", title: "Уровень канала: баланс белого (TN-панели часто отдают в синеву)" },
];
const TONE_DEF = { on: true, ...Object.fromEntries(TONE_PARAMS.map((d) => [d.key, d.def])) };
export const toneKey = (src) => `espd.tone.${src}`;

/** Настройки {on, lift, curve, contrast, sat, r, g, b}: допустимые значения из o, остальное — из base. */
export function normTone(o, base = TONE_DEF) {
  o = o && typeof o === "object" ? o : {};
  const t = { on: typeof o.on === "boolean" ? o.on : base.on ?? true };
  for (const d of TONE_PARAMS) t[d.key] = Number.isFinite(o[d.key]) ? Math.min(d.max, Math.max(d.min, Math.round(o[d.key]))) : base[d.key] ?? d.def;
  return t;
}

/** Настройки экрана src из store; нет или испорчены — умолчания (без обработки). */
export function readTone(store, src) {
  try { return normTone(JSON.parse(store.get(toneKey(src)) || "null")); } catch { return normTone(null); }
}

/** Сохранить настройки экрана src (только допустимые значения). */
export function writeTone(store, src, t) { const v = normTone(t); store.set(toneKey(src), JSON.stringify(v)); return v; }

/** Готовая обработка для настроек t: {lut: [R, G, B] по 256 значений, sat} или null — выключено или ничего не меняет.
 *  Порядок: тоновая кривая (подъём, кривая) → контраст вокруг 128 → уровень канала; насыщенность — после, по яркости пикселя. */
export function toneOf(t) {
  if (!t.on || TONE_PARAMS.every((d) => t[d.key] === d.def)) return null;
  const base = toneLut(t.lift, t.curve), k = t.contrast / 100;
  const lut = [t.r, t.g, t.b].map((gain) => {
    const out = new Uint8Array(256);
    for (let v = 0; v < 256; v++) out[v] = Math.max(0, Math.min(255, Math.round(((base[v] - 128) * k + 128) * gain / 100)));
    return out;
  });
  return { lut, sat: t.sat / 100 };
}

/** Применить обработку f (toneOf) к кадру RGBA на месте; альфа не меняется. */
export function applyTone(px, f) {
  const [R, G, B] = f.lut, s = f.sat;
  for (let i = 0; i < px.length; i += 4) {
    let r = R[px[i]], g = G[px[i + 1]], b = B[px[i + 2]];
    if (s !== 1) {
      const y = 0.299 * r + 0.587 * g + 0.114 * b;
      r = y + (r - y) * s; g = y + (g - y) * s; b = y + (b - y) * s;
    }
    px[i] = r; px[i + 1] = g; px[i + 2] = b;  // Uint8ClampedArray: округление и границы 0…255 — сам
  }
  return px;
}

const back = (now, ms) => now - ms;
/** Образцы данных для миниатюр скинов в окне «Сцена» (на живых данных миниатюры были бы одинаковыми заглушками). */
const SAMPLES = {
  media: (now) => ({ ...clockPart(now), mode: "play", title: "Название трека", artist: "Исполнитель", album: "Альбом", app: "", playing: true,
    pos: 83, dur: 215, cover: null, coverId: null }),
  notify: (now) => ({ ...clockPart(now), mode: "ok", allowed: 3, today: 4, items: [
    { app: "Почта", title: "Тема письма", body: "Первые строки письма, которое только что пришло на компьютер", time: back(now, 60000), recv: back(now, 1000) },
    { app: "Мессенджер", title: "Анна", body: "Привет! Ты сегодня будешь дома?", time: back(now, 600000), recv: 0 },
    { app: "Календарь", title: "Встреча через 15 минут", body: "Переговорная 2", time: back(now, 3600000), recv: 0 },
    { app: "Почта", title: "Счёт за интернет", body: "", time: back(now, 7200000), recv: 0 }] }),
};

// ---------- источники ----------
// later — источник появится позже (карточка во вкладке «Источник» неактивна). state(now, data) — состояние для скинов:
// data — то, что страница передала в Scene.feed (у часов данных нет). sample(now) — образец для миниатюр скинов.
// live — данные приходят от start_web.py (/api/events): странице нужен EventSource.

export const SOURCES = [
  { id: "clock", name: "Часы", skins: CLOCK_SKINS, state: (now) => clockPart(now) },
  { id: "notify", name: "Уведомления", skins: NOTIFY_SKINS, state: notifyState, sample: SAMPLES.notify, live: true },
  { id: "sensors", name: "Сенсоры ПК", later: true },
  { id: "media", name: "Сейчас играет", skins: MEDIA_SKINS, state: mediaState, sample: SAMPLES.media, live: true },
  { id: "weather", name: "Погода", later: true },
];

const COLOR_RE = /^#[0-9a-f]{6}$/i;

/** Значение параметра из файла/хранилища, если оно допустимо по схеме d; иначе undefined. */
function validParam(d, v) {
  if (d.type === "bool") return typeof v === "boolean" ? v : undefined;
  if (d.type === "range") return Number.isFinite(v) ? Math.min(d.max, Math.max(d.min, Math.round(v))) : undefined;
  if (d.type === "select") return d.options.some(([o]) => o === v) ? v : undefined;
  if (d.type === "color") return v === "" || (typeof v === "string" && COLOR_RE.test(v)) ? v : undefined;
  if (d.type === "text") return typeof v === "string" ? v.slice(0, 500) : undefined;
  return undefined;
}

// Уведомления поверх изображения (сцены или трансляции экрана): по умолчанию включены, свежее уведомление держится
// secs секунд; style — полоса снизу / сверху (картинку почти не закрывает) или карточка на весь экран
export const OVERLAY_STYLES = [["bottom", "полоса снизу"], ["top", "полоса сверху"], ["full", "карточка на весь экран"]];
const OVERLAY_DEF = { on: true, secs: 8, style: "bottom" }, OVERLAY_MIN = 3, OVERLAY_MAX = 120, OVERLAY_KEY = "espd.scene.overlay";

/** Настройки показа поверх: допустимые значения из o, остальное — из base. */
function normOverlay(o, base = OVERLAY_DEF) {
  o = o && typeof o === "object" ? o : {};
  return {
    on: typeof o.on === "boolean" ? o.on : base.on,
    secs: Number.isFinite(o.secs) ? Math.min(OVERLAY_MAX, Math.max(OVERLAY_MIN, Math.round(o.secs))) : base.secs,
    style: OVERLAY_STYLES.some(([v]) => v === o.style) ? o.style : base.style,
  };
}

/** Настройки показа поверх из store: общие для сцен и трансляции экрана. */
export function readOverlay(store) {
  let o = {};
  try { o = JSON.parse(store.get(OVERLAY_KEY) || "{}"); } catch {}
  return normOverlay(o);
}

/** Уведомление полосой внизу (top — вверху) экрана W×H поверх уже нарисованного: приложение и «N мин назад»,
 *  заголовок, строка текста. Фон сплошной: на видео полупрозрачная плашка в RGB565 и JPEG читалась бы плохо. */
export function drawNoteStrip(c, n, th, W, H, top, now) {
  const u = Math.min(W, H), h = Math.round(Math.max(36, u * 0.32)), y = top ? 0 : H - h, line = Math.max(2, Math.round(h * 0.035));
  const m = Math.round(Math.max(4, u * 0.035)), body = clean(n.body, 300), title = clean(n.title, 300) || body;
  const ap = h * 0.17, tp = h * (body && body !== title ? 0.25 : 0.32), bp = h * 0.19;
  c.save();
  c.textBaseline = "alphabetic";
  c.fillStyle = th.bg;
  c.fillRect(0, y, W, h);
  c.fillStyle = th.accent;
  c.fillRect(0, top ? y + h - line : y, W, line);  // черта со стороны картинки
  let by = y + (top ? 0 : line) + m * 0.6 + ap;
  font(c, ap, th, 500);
  const ago = agoRu(now - (n.time || now)), agoW = c.measureText(ago).width;
  c.fillStyle = th.muted; c.textAlign = "right";
  c.fillText(ago, W - m, Math.round(by));
  font(c, ap, th, 600);
  c.fillStyle = th.accent; c.textAlign = "left";
  c.fillText(ellipsize(c, n.app || "Уведомление", W - 3 * m - agoW), m, Math.round(by));
  by += ap * 0.35 + tp;
  font(c, tp, th, 700);
  c.fillStyle = th.fg;
  c.fillText(ellipsize(c, title, W - 2 * m), m, Math.round(by));
  if (body && body !== title) {
    by += tp * 0.3 + bp;
    font(c, bp, th, 500);
    c.fillStyle = mix(th.muted, th.fg, 0.5);
    c.fillText(ellipsize(c, body, W - 2 * m), m, Math.round(by));
  }
  c.restore();
}

/** Выбранная сцена: источник, скин (свой у каждого источника), тема и параметры. Всё запоминается в store ({get, set}
 *  поверх localStorage): espd.scene = {source, skins: {источник: скин}, theme}; старый вид {source, skin, theme} читается. */
export class Scene {
  /** stream — сцена только для уведомлений поверх трансляции экрана: показывает их при любом выбранном источнике. */
  constructor(store, { stream = false } = {}) {
    this.store = store;
    this.stream = stream;
    let s = {};
    try { s = JSON.parse(store.get("espd.scene") || "{}") ?? {}; } catch {}
    this.sourceId = SOURCES.some((x) => x.id === s.source && !x.later) ? s.source : "clock";
    const saved = s.skins && typeof s.skins === "object" ? s.skins : { [s.source]: s.skin };
    this.skinIds = {};
    for (const src of SOURCES) if (!src.later) this.skinIds[src.id] = src.skins.some((k) => k.id === saved[src.id]) ? saved[src.id] : src.skins[0].id;
    this.themeId = THEMES[s.theme] ? s.theme : "night";
    this.mem = {};
    this.data = {};  // живые данные источников: scene.feed(id, data)
    this.popUntil = 0;  // до какого момента (мс) поверх изображения показано свежее уведомление
    this.popMem = {};
  }

  /** Настройки показа поверх: {on, secs, style}. Читаются из store каждый раз — общие у сцены и трансляции. */
  get overlay() { return readOverlay(this.store); }

  /** Изменить настройки показа поверх (допустимые значения из o; остальное как было). */
  setOverlay(o) {
    const v = normOverlay(o, this.overlay);
    this.store.set(OVERLAY_KEY, JSON.stringify(v));
    if (!v.on) this.popUntil = 0;
  }

  /** Пришло свежее разрешённое уведомление: показать его поверх изображения на overlay.secs. У источника
   *  «Уведомления» — не нужно, он и так его покажет. Следующее уведомление продлевает показ. */
  popup(now = Date.now()) {
    const o = this.overlay;
    if (!o.on || (!this.stream && this.sourceId === "notify")) return;
    if (now >= this.popUntil) this.popMem = {};
    this.popUntil = now + o.secs * 1000;
  }

  /** Сейчас поверх изображения показано уведомление. */
  popping(now = Date.now(), o = this.overlay) { return o.on && (this.stream || this.sourceId !== "notify") && now < this.popUntil; }

  /** Уведомление поверх уже нарисованного W×H (кадр трансляции экрана): полосой или карточкой на весь экран. */
  drawPopup(c, W, H, now = Date.now()) {
    const o = this.overlay;
    if (!this.popping(now, o)) return;
    if (o.style === "full") this._drawCard(c, W, H, now, o);
    else this._drawStrip(c, W, H, now, o);
  }

  /** Карточка поверх — скином и настройками источника «Уведомления»; возвращает, когда перерисовать. */
  _drawCard(c, W, H, now, o) {
    const src = SOURCES.find((x) => x.id === "notify"), skin = src.skins.find((k) => k.id === this.skinIds.notify);
    const p = this.params(skin, "notify");
    if ("hold" in p) p.hold = Math.max(p.hold, o.secs);  // карточка не должна погаснуть раньше показа
    return this._paint(c, W, H, now, src, skin, p, this.popMem, false);
  }

  _drawStrip(c, W, H, now, o) {
    const n = notifyState(now, this.data.notify).items?.[0];
    if (n) drawNoteStrip(c, n, this.theme, W, H, o.style === "top", now);
  }

  get source() { return SOURCES.find((x) => x.id === this.sourceId); }
  get skinId() { return this.skinIds[this.sourceId]; }
  set skinId(id) { this.skinIds[this.sourceId] = id; }
  get skin() { return this.source.skins.find((k) => k.id === this.skinId); }
  get theme() { return THEMES[this.themeId]; }

  _save() { this.store.set("espd.scene", JSON.stringify({ source: this.sourceId, skins: this.skinIds, theme: this.themeId })); }
  _key(skin, src = this.sourceId) { return `espd.scene.${src}.${skin.id}`; }

  /** Сохранённые пользователем значения (только допустимые); цвет "" — из темы. src — источник скина. */
  saved(skin = this.skin, src = this.sourceId) {
    let raw = {};
    try { raw = JSON.parse(this.store.get(this._key(skin, src)) || "{}"); } catch {}
    const out = {};
    for (const d of skin.params) { const v = validParam(d, raw?.[d.key]); if (v !== undefined) out[d.key] = v; }
    return out;
  }

  /** Параметры для отрисовки: умолчания + сохранённое, пустые цвета — из темы. */
  params(skin = this.skin, src = this.sourceId) {
    const s = this.saved(skin, src), th = this.theme, p = {};
    for (const d of skin.params) {
      const v = d.key in s ? s[d.key] : d.def;
      p[d.key] = d.type === "color" ? v || th[d.theme] : v;
    }
    return p;
  }

  setSource(id) {
    const src = SOURCES.find((x) => x.id === id);
    if (!src || src.later || src.id === this.sourceId) return;
    this.sourceId = src.id; this.mem = {}; this._save();
  }
  setSkin(id) { if (this.source.skins.some((k) => k.id === id)) { this.skinId = id; this.mem = {}; this._save(); } }
  setTheme(id) { if (THEMES[id]) { this.themeId = id; this._save(); } }

  /** Новые данные источника (музыка, уведомления); скин увидит их в source.state(now, data) на следующей отрисовке. */
  feed(id, data) { this.data[id] = data; }

  setParam(key, value) {
    const d = this.skin.params.find((x) => x.key === key), v = d && validParam(d, value);
    if (v === undefined) return;
    this.store.set(this._key(this.skin), JSON.stringify({ ...this.saved(), [key]: v }));
  }

  resetParams() { this.store.set(this._key(this.skin), "{}"); }

  /** Настройки сцены файлом: перенести на другой компьютер или сохранить удачный вариант. */
  exportObj() {
    return { espdisp: "scene", version: 1, source: this.sourceId, skin: this.skinId, theme: this.themeId, params: this.saved(),
      overlay: { ...this.overlay } };
  }

  /** Загрузить настройки из файла; источник может смениться. */
  importObj(o) {
    if (o?.espdisp !== "scene") throw new Error("это не файл сцены espdisp");
    const src = SOURCES.find((x) => x.id === o.source && !x.later);
    if (!src) throw new Error(`источник «${o.source}» не поддерживается`);
    const skin = src.skins.find((k) => k.id === o.skin);
    if (!skin) throw new Error(`скин «${o.skin}» не найден`);
    this.sourceId = src.id; this.skinIds[src.id] = skin.id; this.mem = {};
    if (THEMES[o.theme]) this.themeId = o.theme;
    this._save();
    const p = {};
    for (const d of skin.params) { const v = validParam(d, o.params?.[d.key]); if (v !== undefined) p[d.key] = v; }
    this.store.set(this._key(skin), JSON.stringify(p));
    if (o.overlay && typeof o.overlay === "object") this.setOverlay(o.overlay);
  }

  /** Нарисовать сцену W×H на момент now (мс). Возвращает, через сколько мс картинка изменится.
   *  demo — образец данных источника (миниатюры скинов), а не живые данные. Пока показано свежее уведомление (popup),
   *  оно поверх сцены — полосой или карточкой на весь экран (overlay.style). */
  draw(c, W, H, now = Date.now(), skin = this.skin, mem = this.mem, demo = false) {
    const o = this.overlay, pop = !demo && skin === this.skin && this.popping(now, o);
    let next;
    if (pop && o.style === "full") next = this._drawCard(c, W, H, now, o);
    else {
      next = this._paint(c, W, H, now, this.source, skin, this.params(skin), mem, demo);
      if (pop) this._drawStrip(c, W, H, now, o);
    }
    return pop ? Math.min(next, this.popUntil - now + 15) : next;  // вернуться к сцене сразу, как кончится показ
  }

  _paint(c, W, H, now, src, skin, p, mem, demo) {
    const th = this.theme;
    const st = demo && src.sample ? src.sample(now) : src.state(now, this.data[src.id]);
    c.save();
    c.fillStyle = th.bg;
    c.fillRect(0, 0, W, H);
    c.textBaseline = "alphabetic";
    const again = skin.draw(c, st, p, th, W, H, mem);
    c.restore();
    const per = skin.period?.(p, st) ?? 1000;
    const next = per - (now % per) + 15;  // чуть позже границы секунды или минуты
    return again ? Math.min(again, next) : next;
  }
}

// ---------- что слать на плату ----------

/** Изменившиеся области кадра: плитки tile×tile, где cur и prev (RGBA, ширина W) различаются, слитые
 *  не больше чем в maxRects прямоугольников {x, y, w, h}. prev = null — весь экран. Слияние жадное: пары
 *  с наименьшим приростом площади, пока прямоугольников слишком много или прирост мал (≤ merge от площади пары). */
export function dirtyRects(cur, prev, W, H, { tile = 16, maxRects = 6, merge = 0.25 } = {}) {
  if (!prev) return [{ x: 0, y: 0, w: W, h: H }];
  const a = new Uint32Array(cur.buffer, cur.byteOffset, W * H), b = new Uint32Array(prev.buffer, prev.byteOffset, W * H);
  const cols = Math.ceil(W / tile), rows = Math.ceil(H / tile);
  const differs = (tx, ty) => {
    const x0 = tx * tile, x1 = Math.min(W, x0 + tile), y1 = Math.min(H, (ty + 1) * tile);
    for (let y = ty * tile; y < y1; y++) for (let i = y * W + x0, e = y * W + x1; i < e; i++) if (a[i] !== b[i]) return true;
    return false;
  };
  // полосы изменившихся плиток по строкам, одинаковые соседние по вертикали — в одну
  let rs = [];
  for (let ty = 0; ty < rows; ty++) {
    let run = -1;
    for (let tx = 0; tx <= cols; tx++) {
      const d = tx < cols && differs(tx, ty);
      if (d && run < 0) run = tx;
      if (!d && run >= 0) {
        const up = rs.find((r) => r.x0 === run && r.x1 === tx && r.y1 === ty);
        if (up) up.y1 = ty + 1; else rs.push({ x0: run, x1: tx, y0: ty, y1: ty + 1 });
        run = -1;
      }
    }
  }
  const area = (r) => (r.x1 - r.x0) * (r.y1 - r.y0);
  const box = (r, s) => ({ x0: Math.min(r.x0, s.x0), x1: Math.max(r.x1, s.x1), y0: Math.min(r.y0, s.y0), y1: Math.max(r.y1, s.y1) });
  // сменился скин или тема: изменилось почти всё — одна общая рамка (и без перебора пар, он квадратичный)
  if (rs.length > 48 || rs.reduce((s, r) => s + area(r), 0) > 0.5 * cols * rows) rs = rs.length ? [rs.reduce(box)] : [];
  while (rs.length > 1) {
    let best = null;
    for (let i = 0; i < rs.length; i++) for (let j = i + 1; j < rs.length; j++) {
      const m = box(rs[i], rs[j]), extra = area(m) - area(rs[i]) - area(rs[j]);
      if (!best || extra < best.extra) best = { i, j, m, extra, pair: area(rs[i]) + area(rs[j]) };
    }
    if (rs.length <= maxRects && best.extra > merge * best.pair) break;
    rs = rs.filter((_, k) => k !== best.i && k !== best.j);
    rs.push(best.m);
  }
  return rs.map((r) => ({ x: r.x0 * tile, y: r.y0 * tile, w: Math.min(W, r.x1 * tile) - r.x0 * tile, h: Math.min(H, r.y1 * tile) - r.y0 * tile }));
}

/** Область r кадра RGBA (ширина W) в RGB565 big-endian — ESPD_ENC_RAW565. */
export function rgb565(px, W, r) {
  const out = new Uint8Array(r.w * r.h * 2);
  let o = 0;
  for (let y = r.y; y < r.y + r.h; y++) {
    for (let i = (y * W + r.x) * 4, e = i + r.w * 4; i < e; i += 4) {
      const v = ((px[i] & 0xf8) << 8) | ((px[i + 1] & 0xfc) << 3) | (px[i + 2] >> 3);
      out[o++] = v >> 8;
      out[o++] = v & 0xff;
    }
  }
  return out;
}

/** Область r кадра RGBA (ширина W) отдельным массивом RGBA — для JPEG в Worker. */
export function cropRgba(px, W, r) {
  const out = new Uint8ClampedArray(r.w * r.h * 4);
  for (let y = 0; y < r.h; y++) out.set(px.subarray(((r.y + y) * W + r.x) * 4, ((r.y + y) * W + r.x + r.w) * 4), y * r.w * 4);
  return out;
}

/** Скопировать область r из src в dst (оба RGBA ширины W): «на экране платы теперь это». */
export function copyRect(dst, src, W, r) {
  for (let y = r.y; y < r.y + r.h; y++) dst.set(src.subarray((y * W + r.x) * 4, (y * W + r.x + r.w) * 4), (y * W + r.x) * 4);
}
