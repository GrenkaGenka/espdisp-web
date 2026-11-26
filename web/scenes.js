// Сцены: страница сама рисует картинку (часы и др.) и шлёт на плату только изменившиеся области.
// Источник даёт состояние, скин его рисует. Тема — общие цвета всех скинов, параметры скина — по схеме params:
// по ней страница строит форму настроек. Устройство и план — docs/scenes.md.
// Модуль без DOM: рисует в переданный 2D-контекст, сравнение и RGB565 — над массивами (тесты — web/tests/scenes.test.mjs).
// Живые данные (музыка, уведомления) приходят со страницы через Scene.feed; обработка обложки и фильтр уведомлений — чистые функции.

const SANS = 'system-ui, "Segoe UI", -apple-system, sans-serif';
const MONO = 'ui-monospace, Consolas, "Cascadia Mono", "Courier New", monospace';

// Тёмный фон — основа: на светлых заливках видна засветка («Бумага» — для любителей).
// dim — погашенные элементы и дорожки, card — подложки (карточки flip, колбы nixie), danger — важное (значок, рамка «Важные»).
export const THEMES = {
  night: { name: "Ночь", bg: "#000000", fg: "#ffffff", muted: "#a7aeb8", dim: "#1e2228", card: "#16191e", accent: "#ffb000", accent2: "#4cc2ff", danger: "#ff3b3b", font: SANS },
  amber: { name: "Янтарь", bg: "#000000", fg: "#ffb000", muted: "#a86f00", dim: "#2b1c00", card: "#1a1200", accent: "#ffd27a", accent2: "#ff6a00", danger: "#ff3000", font: SANS },
  term: { name: "Терминал", bg: "#000000", fg: "#3dff6e", muted: "#1f9e40", dim: "#06260f", card: "#04170a", accent: "#b8ffcc", accent2: "#33ccff", danger: "#ff4040", font: MONO },
  contrast: { name: "Контраст", bg: "#000000", fg: "#ffffff", muted: "#ffff00", dim: "#333333", card: "#202020", accent: "#ffff00", accent2: "#00ffff", danger: "#ff0000", font: SANS },
  paper: { name: "Бумага", bg: "#f2efe6", fg: "#111111", muted: "#6b6760", dim: "#d9d4c7", card: "#e4dfd2", accent: "#c0392b", accent2: "#1f5fa8", danger: "#d0021b", font: SANS },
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

// ---------- календарь, солнце и луна (всё считается на странице, без сети) ----------

const DAY = 86400000, RAD = Math.PI / 180;
const hhmm = (d, h24 = true) => `${P2(hour(d.getHours(), h24))}:${P2(d.getMinutes())}`;

/** Номер недели по ISO 8601: неделя с понедельника, первая — та, где первый четверг года. */
export function isoWeek(d) {
  const t = new Date(Date.UTC(d.getFullYear(), d.getMonth(), d.getDate()));
  t.setUTCDate(t.getUTCDate() + 4 - (t.getUTCDay() || 7));
  return Math.ceil(((t - Date.UTC(t.getUTCFullYear(), 0, 1)) / DAY + 1) / 7);
}

/** День года: 1 января — 1. */
export function dayOfYear(d) { return Math.round((Date.UTC(d.getFullYear(), d.getMonth(), d.getDate()) - Date.UTC(d.getFullYear(), 0, 1)) / DAY) + 1; }
const daysInYear = (y) => (new Date(y, 1, 29).getDate() === 29 ? 366 : 365);
const daysInMonth = (d) => new Date(d.getFullYear(), d.getMonth() + 1, 0).getDate();

/** Какая доля (0..1) суток, недели (с понедельника), месяца и года прошла к моменту d. */
export function periodsDone(d) {
  const day = (d.getHours() * 3600 + d.getMinutes() * 60 + d.getSeconds()) / 86400;
  return {
    day,
    week: (((d.getDay() + 6) % 7) + day) / 7,
    month: (d.getDate() - 1 + day) / daysInMonth(d),
    year: (dayOfYear(d) - 1 + day) / daysInYear(d.getFullYear()),
  };
}

/** «9 ч 45 мин», «45 мин». */
export function durRu(ms) {
  const m = Math.max(0, Math.round(ms / 60000)), h = Math.floor(m / 60);
  return h ? `${h} ч ${P2(m % 60)} мин` : `${m} мин`;
}

/** «55.75, 37.62» -> {lat, lon}; дробь — через точку. Неверное — null. */
export function parseCoords(s) {
  const n = String(s || "").match(/-?\d+(?:\.\d+)?/g);
  if (!n || n.length < 2) return null;
  const lat = +n[0], lon = +n[1];
  return Math.abs(lat) <= 90 && Math.abs(lon) <= 180 ? { lat, lon } : null;
}

/** Восход, полдень и закат (мс) в календарный день момента ms в точке lat, lon (градусы; север и восток — плюс).
 *  Уравнение восхода (как у NOAA), точность — пара минут. Полярный день или ночь — {polar: "day" | "night", noon}. */
export function sunTimes(ms, lat, lon) {
  const mid = new Date(ms);
  mid.setHours(12, 0, 0, 0);
  const n = Math.round(mid.getTime() / DAY + 2440587.5 - 2451545 + lon / 360), js = n - lon / 360;  // дни от J2000.0
  const M = (357.5291 + 0.98560028 * js) % 360;
  const C = 1.9148 * Math.sin(M * RAD) + 0.02 * Math.sin(2 * M * RAD) + 0.0003 * Math.sin(3 * M * RAD);
  const L = (M + C + 180 + 102.9372) % 360;
  const jt = js + 0.0053 * Math.sin(M * RAD) - 0.0069 * Math.sin(2 * L * RAD);
  const dec = Math.asin(Math.sin(L * RAD) * Math.sin(23.4397 * RAD));
  const cosW = (Math.sin(-0.833 * RAD) - Math.sin(lat * RAD) * Math.sin(dec)) / (Math.cos(lat * RAD) * Math.cos(dec));
  const toMs = (j) => Math.round((j + 2451545 - 2440587.5) * DAY), noon = toMs(jt);
  if (cosW < -1) return { polar: "day", noon };
  if (cosW > 1) return { polar: "night", noon };
  const w = Math.acos(cosW) / RAD / 360;
  return { rise: toMs(jt - w), noon, set: toMs(jt + w) };
}

/** Фаза Луны на момент ms: 0 — новолуние, 0.5 — полнолуние (средний синодический месяц, точность — около суток). */
export function moonPhase(ms) {
  const p = ((ms / DAY + 2440587.5 - 2451550.26) / 29.530588853) % 1;
  return p < 0 ? p + 1 : p;
}
export const moonLit = (p) => (1 - Math.cos(2 * Math.PI * p)) / 2;
export const moonName = (p) => (p < 0.03 || p > 0.97 ? "новолуние" : p < 0.47 ? "растущая" : p <= 0.53 ? "полнолуние" : "убывающая");

/** Луна радиусом r: контур и освещённая часть (растущая — справа). */
function drawMoon(c, x, y, r, p, color) {
  c.strokeStyle = color; c.lineWidth = Math.max(1, r * 0.08);
  c.beginPath(); c.arc(x, y, r, 0, Math.PI * 2); c.stroke();
  if (moonLit(p) < 0.02) return;
  const k = Math.cos(2 * Math.PI * p), right = p < 0.5;
  c.fillStyle = color;
  c.beginPath();
  c.arc(x, y, r, -Math.PI / 2, Math.PI / 2, !right);
  c.ellipse(x, y, Math.max(0.01, r * Math.abs(k)), r, 0, Math.PI / 2, -Math.PI / 2, right ? k > 0 : k <= 0);
  c.fill();
}

// ---------- яркие цвета, аватары, полосы ----------
// Не «плывут» только цвета, у которых хотя бы один канал 255: приглушённое —
// контуром или точками полного цвета, а не серой заливкой.

const VIVID = ["#ffb000", "#4cc2ff", "#ff5a5a", "#3dff6e", "#ff6ad5", "#b18cff", "#ffe14d", "#00e5ff"];
const hashOf = (s) => [...String(s)].reduce((h, ch) => (Math.imul(h, 31) + ch.codePointAt(0)) >>> 0, 7);
const vividOf = (s) => VIVID[hashOf(s) % VIVID.length];

/** Инициалы для аватара: первые буквы двух первых слов («Анна Петрова» — «АП»); без букв — первый знак. */
export function initials(s) {
  const words = clean(s, 80).split(" ").map((w) => w.replace(/^[^\p{L}\p{N}]+/u, "")).filter(Boolean);
  if (!words.length) return [...clean(s, 8)][0] || "?";
  return words.slice(0, 2).map((w) => [...w][0].toUpperCase()).join("");
}

/** Значки приложений для уведомлений: appId -> картинка (ImageBitmap, canvas). Кладёт страница (/api/icon). */
export const appIcons = new Map();

/** Аватар уведомления n по параметру look: "icon" — значок приложения (значка нет — инициалы who), "initials" — круг
 *  цвета color с инициалами who. */
function drawBadge(c, th, cx, cy, r, n, who, color, look) {
  const img = look === "icon" ? appIcons.get(n.appId) : null;
  if (!img) { drawAvatar(c, th, cx, cy, r, who, color); return; }
  const s = Math.round(2 * r * 1.08);  // у значков macOS прозрачные поля — чуть крупнее круга
  c.save();
  c.imageSmoothingEnabled = true; c.imageSmoothingQuality = "high";
  c.drawImage(img, Math.round(cx - s / 2), Math.round(cy - s / 2), s, s);
  c.restore();
}

/** Круг цвета color с инициалами name чёрным. */
function drawAvatar(c, th, cx, cy, r, name, color) {
  c.fillStyle = color;
  c.beginPath(); c.arc(Math.round(cx), Math.round(cy), Math.round(r), 0, Math.PI * 2); c.fill();
  const t = initials(name);
  font(c, fitPx(c, t, r * 1.3, r * 0.95, th, 700), th, 700);
  c.fillStyle = "#000000"; c.textAlign = "center";
  c.fillText(t, Math.round(cx), baseFor(c, cy));
}

/** Полоса w×h: контур цвета color, заполнено на f (0..1) — без серой «дорожки». */
function outlineBar(c, x, y, w, h, f, color) {
  [x, y, w, h] = [x, y, w, h].map(Math.round);
  const lw = Math.max(1, Math.round(h * 0.12));
  c.strokeStyle = color; c.lineWidth = lw;
  c.strokeRect(x + lw / 2, y + lw / 2, w - lw, h - lw);
  c.fillStyle = color;
  c.fillRect(x, y, Math.round(w * Math.min(1, Math.max(0, f))), h);
}

/** Самый заметный насыщенный цвет картинки (RGBA data) — чистым оттенком, один канал 255. Почти серая — null.
 *  Пиксели весят по насыщенности и яркости; побеждает сектор оттенков (12 по 30°), в нём — средний оттенок. */
export function vividColor(data) {
  const bins = new Float64Array(12), hx = new Float64Array(12), hy = new Float64Array(12);
  let total = 0, n = 0;
  for (let i = 0; i < data.length; i += 4) {
    const r = data[i] / 255, g = data[i + 1] / 255, b = data[i + 2] / 255, mx = Math.max(r, g, b), ch = mx - Math.min(r, g, b);
    n++;
    if (ch < 0.15 || mx < 0.2) continue;
    let h = mx === r ? ((g - b) / ch) % 6 : mx === g ? (b - r) / ch + 2 : (r - g) / ch + 4;
    h = (h * 60 + 360) % 360;
    const wt = ch * mx, k = Math.floor(h / 30) % 12;
    bins[k] += wt; hx[k] += Math.cos(h * RAD) * wt; hy[k] += Math.sin(h * RAD) * wt; total += wt;
  }
  if (!n || total / n < 0.02) return null;
  let best = 0;
  for (let k = 1; k < 12; k++) if (bins[k] > bins[best]) best = k;
  const h = (Math.atan2(hy[best], hx[best]) / RAD + 360) % 360;
  const f = (x) => { const k = (x + h / 60) % 6; return Math.round(255 * (1 - Math.max(0, Math.min(k, 4 - k, 1)))); };
  return `#${[f(5), f(3), f(1)].map((v) => v.toString(16).padStart(2, "0")).join("")}`;
}

// ---------- точечная матрица 5×7 ----------

const DOTS = {
  0: "01110 10001 10011 10101 11001 10001 01110", 1: "00100 01100 00100 00100 00100 00100 01110",
  2: "01110 10001 00001 00010 00100 01000 11111", 3: "11111 00010 00100 00010 00001 10001 01110",
  4: "00010 00110 01010 10010 11111 00010 00010", 5: "11111 10000 11110 00001 00001 10001 01110",
  6: "00110 01000 10000 11110 10001 10001 01110", 7: "11111 00001 00010 00100 01000 01000 01000",
  8: "01110 10001 10001 01110 10001 10001 01110", 9: "01110 10001 10001 01111 00001 00010 01100",
  ":": "0 0 1 0 1 0 0",
};
const dotCols = (text) => [...text].reduce((n, ch, i) => n + DOTS[ch].indexOf(" ") + (i ? 1 : 0), 0);

/** Строка text точками с шагом pitch от (x, y); off — рисовать погашенные точки маленькими (цвет тот же). */
function drawDots(c, text, x, y, pitch, color, square, off) {
  const r = pitch * 0.42;
  c.fillStyle = color;
  for (const ch of text) {
    const rows = DOTS[ch].split(" "), w = rows[0].length;
    rows.forEach((row, j) => [...row].forEach((v, i) => {
      if (v === "0" && !off) return;
      const cx = x + (i + 0.5) * pitch, cy = y + (j + 0.5) * pitch, rr = v === "1" ? r : Math.max(1, r * 0.22);
      if (square) c.fillRect(Math.round(cx - rr), Math.round(cy - rr), Math.round(2 * rr), Math.round(2 * rr));
      else { c.beginPath(); c.arc(cx, cy, rr, 0, Math.PI * 2); c.fill(); }
    }));
    x += (w + 1) * pitch;
  }
}

// ---------- скины часов ----------
// draw(c, t, p, th, W, H, mem): t — состояние источника, p — параметры (цвета уже из темы, если свои не заданы),
// mem — память скина между кадрами (анимация flip). Вернуть число — перерисовать через столько мс (анимация).
// period(p) — как часто меняется картинка без анимации: 1000 — с секундами, 60000 — без.

const H24 = { key: "h24", type: "bool", label: "24 часа", def: true };

/** Ячейки «Инфопанели»: всё считается на странице. */
const INFO_SLOTS = [["date", "дата"], ["week", "неделя"], ["doy", "день года"], ["left", "до конца года"], ["zone", "второй пояс"],
  ["sun", "восход и закат"], ["moon", "Луна"], ["day", "прошло суток"], ["none", "пусто"]];

/** [подпись, значение] ячейки kind; «пусто» — null. */
function infoSlot(kind, t, p) {
  const d = t.d;
  switch (kind) {
    case "date": return ["Дата", d.toLocaleDateString("ru-RU", { day: "numeric", month: "long", weekday: "short" })];
    case "week": return ["Неделя", String(isoWeek(d))];
    case "doy": return ["День года", `${dayOfYear(d)} / ${daysInYear(d.getFullYear())}`];
    case "left": return ["До конца года", `${daysInYear(d.getFullYear()) - dayOfYear(d)} дн.`];
    case "day": return ["Прошло суток", `${Math.floor(periodsDone(d).day * 100)}%`];
    case "moon": {
      const ph = moonPhase(t.now), name = moonName(ph);
      return ["Луна", name === "растущая" || name === "убывающая" ? `${name === "растущая" ? "растёт" : "убывает"}, ${Math.round(moonLit(ph) * 100)}%` : name];
    }
    case "zone": {
      const z = parseZones(p.zone)[0];
      if (!z) return ["Второй пояс", "—"];
      try { return [z.name, new Intl.DateTimeFormat("ru-RU", { timeZone: z.tz, hour: "2-digit", minute: "2-digit", hourCycle: p.h24 ? "h23" : "h12" }).format(d)]; }
      catch { return [z.name, "нет зоны"]; }
    }
    case "sun": {
      const co = parseCoords(p.coords), s = co && sunTimes(t.now, co.lat, co.lon);
      if (!s) return ["Солнце", "нет координат"];
      if (s.polar) return ["Солнце", s.polar === "day" ? "полярный день" : "полярная ночь"];
      return ["Восход / закат", `${hhmm(new Date(s.rise), p.h24)} – ${hhmm(new Date(s.set), p.h24)}`];
    }
  }
  return null;
}
const COORDS = { key: "coords", type: "text", label: "Широта, долгота (дробь — через точку)", def: "55.75, 37.62" };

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
        c.fillText(ellipsize(c, name, colW * 0.86), Math.round(cx), Math.round(H * 0.63));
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
  {
    id: "matrix", name: "Точечная матрица",
    params: [
      H24,
      { key: "seconds", type: "select", label: "Секунды", options: [["row", "строка точек"], ["digits", "цифры"], ["no", "нет"]], def: "row" },
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "off", type: "bool", label: "Погашенные точки", def: true },
      { key: "square", type: "bool", label: "Квадратные точки", def: false },
      { key: "color", type: "color", label: "Цвет точек", theme: "accent" },
      { key: "accent", type: "color", label: "Цвет даты и секунд", theme: "fg" },
    ],
    period: (p) => (p.seconds !== "no" ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      // в портрете часы над минутами (и секундами) — точки крупнее
      const hh = P2(hour(t.H, p.h24)), mm = P2(t.M), ss = p.seconds === "digits" ? P2(t.S) : "";
      const parts = H > W * 1.2 ? [hh, mm, ...(ss ? [ss] : [])] : [`${hh}:${mm}${ss ? `:${ss}` : ""}`];
      const cols = Math.max(...parts.map(dotCols)), rowsN = 7 * parts.length + 2 * (parts.length - 1);
      const row = p.seconds === "row", u = Math.min(W, H);
      const dateH = p.date ? Math.round(u * 0.09) : 0, rowP = Math.max(4, Math.floor(W * 0.94 / 60)), rowH = row ? rowP * 2 : 0;
      const pitch = Math.max(2, Math.floor(Math.min(W * 0.94 / cols, (H * 0.9 - dateH * 1.6 - rowH) / rowsN)));
      let y = Math.round((H - rowsN * pitch - dateH * 1.6 - rowH) / 2);
      parts.forEach((s, i) => drawDots(c, s, Math.round((W - dotCols(s) * pitch) / 2), y + i * 9 * pitch, pitch, p.color, p.square, p.off));
      y += rowsN * pitch;
      if (p.date) {
        const ds = dateRu(t.d);
        font(c, fitPx(c, ds, W * 0.9, dateH, th, 600), th, 600);
        c.fillStyle = p.accent; c.textAlign = "center";
        c.fillText(ds, Math.round(W / 2), baseFor(c, y + dateH * 0.8));
        y += Math.round(dateH * 1.6);
      }
      if (row) {  // секунды — строка из 60 точек: прошедшие крупные, остальные мелкие
        const x0 = Math.round((W - 60 * rowP) / 2);
        c.fillStyle = p.accent;
        for (let i = 0; i < 60; i++) {
          c.beginPath(); c.arc(x0 + (i + 0.5) * rowP, y + rowP, i <= t.S ? rowP * 0.38 : Math.max(1, rowP * 0.12), 0, Math.PI * 2); c.fill();
        }
      }
    },
  },
  {
    id: "sun", name: "Солнце",
    params: [
      H24, COORDS,
      { key: "moon", type: "bool", label: "Фаза Луны", def: true },
      { key: "color", type: "color", label: "Цвет времени", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет солнца", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет горизонта и Луны", theme: "accent2" },
    ],
    period: () => 60000,
    draw(c, t, p, th, W, H) {
      const u = Math.min(W, H), m = Math.round(u * 0.05), cx = W / 2, s = hhmm(t.d, p.h24), sp = Math.round(u * 0.06);
      const tp = fitPx(c, s, W * 0.6, H * 0.24, th, 700, true);
      font(c, tp, th, 700);
      drawDigits(c, s, Math.round((W - digitsWidth(c, s)) / 2), baseFor(c, H - m - tp * 0.4), () => p.color);
      const rowY = Math.round(H - m - tp * 0.95 - sp * 0.4), y0 = Math.round(rowY - sp * 1.5);
      c.fillStyle = p.accent2;
      c.fillRect(m, y0, W - 2 * m, 2);  // горизонт
      const co = parseCoords(p.coords), sun = co && sunTimes(t.now, co.lat, co.lon);
      let l = "", r = "", mid = "Укажите координаты", f = null;
      if (sun?.polar) mid = sun.polar === "day" ? "Полярный день" : "Полярная ночь";
      else if (sun) {
        l = `↑ ${hhmm(new Date(sun.rise), p.h24)}`; r = `↓ ${hhmm(new Date(sun.set), p.h24)}`;
        if (t.now < sun.rise) mid = `восход через ${durRu(sun.rise - t.now)}`;
        else if (t.now > sun.set) { const nx = sunTimes(t.now + DAY, co.lat, co.lon); mid = nx.rise ? `восход через ${durRu(nx.rise - t.now)}` : "ночь"; }
        else { f = (t.now - sun.rise) / (sun.set - sun.rise); mid = `день ${durRu(sun.set - sun.rise)}`; }
      }
      font(c, sp, th, 600);
      c.fillStyle = p.color;
      c.textAlign = "left"; c.fillText(l, m, rowY);
      c.textAlign = "right"; c.fillText(r, W - m, rowY);
      const side = Math.max(c.measureText(l).width, c.measureText(r).width);
      font(c, sp * 0.9, th, 500);
      c.textAlign = "center"; c.fillStyle = p.accent2;
      c.fillText(ellipsize(c, mid, Math.max(20, W - 2 * m - 2 * side - 16)), Math.round(cx), rowY);
      // дуга дня: пройденное — линией и солнцем, остальное — точками
      const sr = Math.max(4, u * 0.045), rx = (W - 2 * m) / 2 - sp, ry = Math.max(10, Math.min(y0 - m - sr * 1.2, rx));
      const pt = (a) => [cx - rx * Math.cos(a), y0 - ry * Math.sin(a)];
      c.fillStyle = p.accent;
      for (let i = 0; i <= 36; i++) {
        if (f !== null && i / 36 <= f) continue;
        const [x, y] = pt(Math.PI * i / 36);
        c.beginPath(); c.arc(x, y, Math.max(1.5, u * 0.006), 0, Math.PI * 2); c.fill();
      }
      if (f !== null) {
        c.strokeStyle = p.accent; c.lineWidth = Math.max(2, u * 0.012); c.lineCap = "round";
        c.beginPath();
        for (let i = 0; i <= 48; i++) { const [x, y] = pt(Math.PI * f * i / 48); i ? c.lineTo(x, y) : c.moveTo(x, y); }
        c.stroke();
        const [x, y] = pt(Math.PI * f);
        c.beginPath(); c.arc(x, y, sr, 0, Math.PI * 2); c.fill();
      }
      if (p.moon) {
        const ph = moonPhase(t.now), mr = Math.round(u * 0.05);
        drawMoon(c, W - m - mr, m + mr, mr, ph, p.accent2);
        font(c, sp * 0.8, th, 500);
        c.fillStyle = p.accent2; c.textAlign = "right";
        c.fillText(`${Math.round(moonLit(ph) * 100)}%`, W - m - 2 * mr - 6, baseFor(c, m + mr));
      }
    },
  },
  {
    id: "info", name: "Инфопанель",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Секунды", def: false },
      { key: "s1", type: "select", label: "Ячейка 1", options: INFO_SLOTS, def: "date" },
      { key: "s2", type: "select", label: "Ячейка 2", options: INFO_SLOTS, def: "week" },
      { key: "s3", type: "select", label: "Ячейка 3", options: INFO_SLOTS, def: "sun" },
      { key: "s4", type: "select", label: "Ячейка 4", options: INFO_SLOTS, def: "moon" },
      { key: "zone", type: "text", label: "Второй пояс (Имя=Зона)", def: "Лондон=Europe/London" },
      COORDS,
      { key: "color", type: "color", label: "Цвет времени и значений", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет подписей и рамок", theme: "accent" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      const u = Math.min(W, H), m = Math.round(u * 0.05), g = Math.round(u * 0.03);
      const slots = [p.s1, p.s2, p.s3, p.s4].map((k) => infoSlot(k, t, p)).filter(Boolean);
      const topH = slots.length ? Math.round(H * 0.4) : H - 2 * m;
      const s = `${P2(hour(t.H, p.h24))}:${P2(t.M)}${p.seconds ? `:${P2(t.S)}` : ""}`;
      font(c, fitPx(c, s, W - 2 * m, topH * 0.8, th, 700, true), th, 700);
      drawDigits(c, s, Math.round((W - digitsWidth(c, s)) / 2), baseFor(c, m + topH / 2), () => p.color);
      if (!slots.length) return;
      const cols = slots.length === 1 || W < H ? 1 : 2, rows = Math.ceil(slots.length / cols);
      const cw = (W - 2 * m - g * (cols - 1)) / cols, ch = (H - 2 * m - topH - g * (rows - 1)) / rows;
      slots.forEach(([label, val], i) => {
        const x = m + (i % cols) * (cw + g), y = m + topH + Math.floor(i / cols) * (ch + g), pad = Math.round(Math.min(cw, ch) * 0.12);
        roundRect(c, x + 1, y + 1, cw - 2, ch - 2, u * 0.03);
        c.strokeStyle = p.accent; c.lineWidth = 2; c.stroke();
        const lp = Math.min(u * 0.05, ch * 0.22);
        font(c, lp, th, 600);
        c.fillStyle = p.accent; c.textAlign = "left";
        c.fillText(ellipsize(c, label, cw - 2 * pad), Math.round(x + pad), Math.round(y + pad + lp * 0.8));
        const vp = Math.max(12, Math.min(fitPx(c, val, cw - 2 * pad, ch * 0.4, th, 700), u * 0.1));
        font(c, vp, th, 700);
        c.fillStyle = p.color;
        c.fillText(ellipsize(c, val, cw - 2 * pad), Math.round(x + pad), Math.round(y + ch - pad));
      });
    },
  },
  {
    id: "stack", name: "Столбиком",
    params: [
      H24,
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "seconds", type: "bool", label: "Секунды", def: false },
      { key: "color", type: "color", label: "Цвет часов", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет минут", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет дня недели", theme: "accent2" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H) {
      // часы над минутами во всю высоту; дата и секунды — сбоку (в портрете — снизу)
      const u = Math.min(W, H), m = Math.round(u * 0.06), land = W >= H, side = p.date || p.seconds;
      const colW = land && side ? W * 0.55 : W - 2 * m, lineH = (H - 2 * m - (!land && side ? H * 0.22 : 0)) / 2;
      font(c, fitPx(c, "00", colW, lineH * 1.2, th, 800, true), th, 800);
      const dw = digitsWidth(c, "00"), x = land && side ? m : Math.round((W - dw) / 2);
      drawDigits(c, P2(hour(t.H, p.h24)), x, baseFor(c, m + lineH / 2), () => p.color);
      drawDigits(c, P2(t.M), x, baseFor(c, m + lineH * 1.5), () => p.accent);
      if (!side) return;
      const lines = [];
      if (p.date) lines.push([t.d.toLocaleDateString("ru-RU", { weekday: "long" }), p.accent2], [t.d.toLocaleDateString("ru-RU", { day: "numeric", month: "long" }), p.color]);
      if (p.seconds) lines.push([`:${P2(t.S)}`, p.accent]);
      const bx = land ? x + dw + m : m, bw = land ? W - m - bx : W - 2 * m;
      const bt = land ? m : m + lineH * 2 + m * 0.5, bh = land ? H - 2 * m : H - m - bt, lp = Math.min(u * 0.085, bh / (lines.length * 1.4));
      lines.forEach(([s, col], i) => {
        font(c, lp, th, i === 0 ? 700 : 500);
        c.fillStyle = col; c.textAlign = land ? "left" : "center";
        c.fillText(ellipsize(c, s, bw), Math.round(land ? bx : W / 2), Math.round(bt + (bh - lines.length * lp * 1.4) / 2 + lp * 1.4 * (i + 0.75)));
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
 *  Для «нет данных», «недоступен», «пусто». Цвета яркие: приглушённое издали сливается с фоном. */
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
  {
    id: "vinyl", name: "Пластинка",
    params: [...MEDIA_FLAGS, COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия и диска", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет исполнителя, дорожек и тонарма", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // пластинка без вращения: обложка — «яблоко» в центре; игла к концу трека ближе к центру, на паузе тонарм отведён
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), land = W >= H, zone = drawProgress(c, st, p, th, W, H, m);
      const bottom = zone < H - m ? zone - m : H - m, areaH = bottom - m;
      const R = Math.round(land ? Math.min(areaH / 2, W * 0.22) : Math.min((W - 2 * m) / 2.3, areaH * 0.3));
      const cx = land ? m + R : W / 2 - R * 0.1, cy = land ? m + areaH / 2 : m + R;
      c.strokeStyle = p.color; c.lineWidth = 2;
      c.beginPath(); c.arc(cx, cy, R - 1, 0, Math.PI * 2); c.stroke();
      c.strokeStyle = p.accent; c.lineWidth = 1;
      for (const k of [0.88, 0.77, 0.66]) { c.beginPath(); c.arc(cx, cy, R * k, 0, Math.PI * 2); c.stroke(); }
      const L = Math.round(R * 0.46);
      drawCover(c, mem, st, th, p.proc, cx - L, cy - L, 2 * L, 2 * L, L);
      c.fillStyle = th.bg;
      c.beginPath(); c.arc(cx, cy, Math.max(2, R * 0.04), 0, Math.PI * 2); c.fill();
      const f = st.dur > 0 ? Math.min(1, st.pos / st.dur) : 0.3, px = cx + R * 1.12, py = cy - R * 0.92, rr = R * (0.84 - 0.2 * f);
      const [ex, ey] = st.playing ? [cx + rr * Math.cos(0.15 * Math.PI), cy + rr * Math.sin(0.15 * Math.PI)] : [px, py + R * 1.2];
      c.strokeStyle = p.accent; c.lineWidth = Math.max(3, R * 0.03); c.lineCap = "round";
      c.beginPath(); c.moveTo(px, py); c.lineTo(ex, ey); c.stroke();
      c.fillStyle = p.accent;
      c.beginPath(); c.arc(px, py, Math.max(3, R * 0.06), 0, Math.PI * 2); c.fill();
      c.fillStyle = p.color;
      c.beginPath(); c.arc(ex, ey, Math.max(2, R * 0.035), 0, Math.PI * 2); c.fill();
      const gap = Math.round(u * 0.025), specs = [{ text: st.title, px: u * 0.085, weight: 700, color: p.color, max: 2 },
        { text: st.artist, px: u * 0.065, weight: 500, color: p.accent, max: 2 }, { text: p.album ? st.album : "", px: u * 0.055, weight: 500, color: p.accent, max: 1 }];
      if (land) {
        const x = m + Math.round(R * 2.25) + m, bl = fitBlocks(c, th, W - m - x, areaH, specs, gap);
        drawBlocks(c, th, bl, x, m + (areaH - blockH(bl, gap)) / 2, gap);
      } else {
        const y = m + 2 * R + m, bl = fitBlocks(c, th, W - 2 * m, bottom - y, specs, gap);
        drawBlocks(c, th, bl, W / 2, y + Math.max(0, (bottom - y - blockH(bl, gap)) / 2), gap, "center");
      }
    },
  },
  {
    id: "tape", name: "Кассета",
    params: [...MEDIA_FLAGS,
      { key: "color", type: "color", label: "Цвет корпуса и названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет ленты и исполнителя", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H) {
      // кассета: название на наклейке, лента перематывается с левой катушки на правую по ходу трека
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), zone = drawProgress(c, st, p, th, W, H, m);
      const bottom = zone < H - m ? zone - m : H - m, areaH = bottom - m;
      const bw = Math.round(Math.min(W - 2 * m, areaH * 1.6)), bh = Math.round(Math.min(areaH, bw / 1.6));
      const bx = Math.round((W - bw) / 2), by = Math.round(m + (areaH - bh) / 2), lw = Math.max(2, Math.round(u * 0.008));
      roundRect(c, bx, by, bw, bh, bw * 0.04);
      c.strokeStyle = p.color; c.lineWidth = lw; c.stroke();
      const pad = Math.round(bw * 0.06), lx = bx + pad, ly = by + pad, lW = bw - 2 * pad, lH = Math.round(bh * 0.42), ip = Math.round(lH * 0.08), g = Math.round(ip * 0.3);
      c.strokeStyle = p.accent; c.lineWidth = Math.max(1, lw - 1);
      c.strokeRect(lx, ly, lW, lH);
      const bl = fitBlocks(c, th, lW - 2 * ip, lH - 2 * ip, [{ text: st.title, px: lH * 0.32, weight: 700, color: p.color, max: 1 },
        { text: st.artist, px: lH * 0.24, weight: 500, color: p.accent, max: 1 }, { text: p.album ? st.album : "", px: lH * 0.19, weight: 500, color: p.accent, max: 1 }], g);
      drawBlocks(c, th, bl, lx + ip, ly + ip + Math.max(0, (lH - 2 * ip - blockH(bl, g)) / 2), g);
      const wy0 = ly + lH + pad * 0.5, wy1 = by + bh - pad, cy = (wy0 + wy1) / 2;
      const rMax = Math.min((wy1 - wy0) / 2, bw * 0.19), rh = rMax * 0.38, f = st.dur > 0 ? Math.min(1, st.pos / st.dur) : 0.5;
      [[bx + bw * 0.28, 1 - f], [bx + bw * 0.72, f]].forEach(([x, k]) => {
        c.fillStyle = p.accent;
        c.beginPath(); c.arc(x, cy, rh + (rMax - rh) * k, 0, Math.PI * 2); c.fill();
        c.fillStyle = th.bg;
        c.beginPath(); c.arc(x, cy, rh, 0, Math.PI * 2); c.fill();
        c.strokeStyle = p.color; c.lineWidth = Math.max(2, rh * 0.14);
        c.beginPath(); c.arc(x, cy, rh, 0, Math.PI * 2); c.stroke();
        for (let i = 0; i < 3; i++) {  // спицы поворачиваются раз в секунду
          const a = st.pos * 1.3 + i * Math.PI * 2 / 3;
          c.beginPath(); c.moveTo(x + Math.cos(a) * rh * 0.35, cy + Math.sin(a) * rh * 0.35); c.lineTo(x + Math.cos(a) * rh, cy + Math.sin(a) * rh); c.stroke();
        }
      });
      c.strokeStyle = p.color; c.lineWidth = lw;  // скос внизу корпуса
      c.beginPath();
      c.moveTo(bx + bw * 0.2, by + bh); c.lineTo(bx + bw * 0.25, by + bh - pad * 0.8); c.lineTo(bx + bw * 0.75, by + bh - pad * 0.8); c.lineTo(bx + bw * 0.8, by + bh);
      c.stroke();
    },
  },
  {
    id: "clock", name: "Часы и трек",
    params: [H24,
      { key: "progress", type: "bool", label: "Полоса прогресса", def: true },
      { key: "color", type: "color", label: "Цвет часов и названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет даты, исполнителя и полосы", theme: "accent" }],
    period: (p, st) => (st?.mode === "play" && st.playing && p.progress ? 1000 : 60000),
    draw(c, st, p, th, W, H) {
      // крупные часы, под ними — что играет; ничего не играет — только часы и дата
      const u = Math.min(W, H), m = Math.round(u * 0.05), play = st.mode === "play", clockH = H * (play ? 0.46 : 0.66);
      const s = `${P2(hour(st.H, p.h24))}:${P2(st.M)}`, dp = Math.round(u * 0.06);
      font(c, fitPx(c, s, W - 2 * m, clockH * 0.8, th, 700, true), th, 700);
      drawDigits(c, s, Math.round((W - digitsWidth(c, s)) / 2), baseFor(c, m + clockH / 2), () => p.color);
      const ds = dateRu(st.d);
      font(c, fitPx(c, ds, W - 2 * m, dp, th, 500), th, 500);
      c.fillStyle = p.accent; c.textAlign = "center";
      c.fillText(ds, Math.round(W / 2), Math.round(m + clockH + dp * 0.5));
      if (!play) {
        const msg = st.mode === "off" ? "Источник недоступен" : st.mode === "wait" ? "Подключение…" : "Ничего не играет";
        font(c, dp, th, 500);
        c.fillStyle = p.color;
        c.fillText(ellipsize(c, msg, W - 2 * m), Math.round(W / 2), H - m);
        return;
      }
      const ly = Math.round(m + clockH + dp * 1.2);
      c.fillStyle = p.accent;
      c.fillRect(m, ly, W - 2 * m, 2);
      const bar = p.progress && st.dur > 0, bh = Math.max(6, Math.round(u * 0.025)), bot = H - m - (bar ? bh + m * 0.6 : 0), top = ly + m * 0.6, gap = Math.round(u * 0.015);
      const bl = fitBlocks(c, th, W - 2 * m, bot - top, [{ text: st.title, px: u * 0.075, weight: 700, color: p.color, max: 2 },
        { text: st.artist, px: u * 0.058, weight: 500, color: p.accent, max: 1 }], gap);
      drawBlocks(c, th, bl, W / 2, top + Math.max(0, (bot - top - blockH(bl, gap)) / 2), gap, "center");
      if (bar) outlineBar(c, m, H - m - bh, W - 2 * m, bh, st.pos / st.dur, st.playing ? p.accent : p.color);
    },
  },
  {
    id: "tint", name: "Цвет обложки",
    params: [...MEDIA_FLAGS, COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет, если обложка серая", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // акцент — самый заметный яркий цвет обложки (чистый оттенок)
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const col = coverColor(mem, st) || p.accent, u = Math.min(W, H), m = Math.round(u * 0.05), land = W >= H, band = Math.max(4, Math.round(u * 0.025));
      const zone = drawProgress(c, st, { ...p, accent: col }, th, W, H, m), bottom = zone < H - m ? zone - m : H - m, gap = Math.round(u * 0.025);
      const specs = [{ text: st.artist, px: u * 0.07, weight: 800, color: col, max: 2 }, { text: st.title, px: u * 0.085, weight: 700, color: p.color, max: 3 },
        { text: p.album ? st.album : "", px: u * 0.055, weight: 500, color: col, max: 1 }];
      c.fillStyle = col;
      if (land) {
        const S = Math.min(bottom - m, Math.round(W * 0.42));
        drawCover(c, mem, st, th, p.proc, m, m + (bottom - m - S) / 2, S, S);
        c.fillStyle = col;
        c.fillRect(Math.round(m + S + m * 0.6), m, band, bottom - m);
        const x = Math.round(m + S + m * 1.2 + band), bl = fitBlocks(c, th, W - m - x, bottom - m, specs, gap);
        drawBlocks(c, th, bl, x, m + (bottom - m - blockH(bl, gap)) / 2, gap);
      } else {
        const S = Math.min(W - 2 * m, Math.round((bottom - m) * 0.55));
        drawCover(c, mem, st, th, p.proc, (W - S) / 2, m, S, S);
        c.fillStyle = col;
        c.fillRect(m, Math.round(m + S + m * 0.6), W - 2 * m, band);
        const y = Math.round(m + S + m * 1.2 + band), bl = fitBlocks(c, th, W - 2 * m, bottom - y, specs, gap);
        drawBlocks(c, th, bl, m, y, gap);
      }
    },
  },
  {
    id: "ring", name: "Кольцо",
    params: [
      { key: "album", type: "bool", label: "Альбом", def: true },
      { key: "times", type: "bool", label: "Время", def: true },
      COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет кольца и исполнителя", theme: "accent" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // круглая обложка в кольце прогресса: пройденное — дугой, остаток — точками
      if (st.mode !== "play") return mediaIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), land = W >= H, lw = Math.max(4, Math.round(u * 0.025));
      const R = Math.round(land ? Math.min((H - 2 * m) / 2, W * 0.24) : Math.min((W - 2 * m) / 2, H * 0.27));
      const cx = land ? m + R : W / 2, cy = land ? H / 2 : m + R, S = Math.round(2 * (R - lw * 2.2));
      drawCover(c, mem, st, th, p.proc, cx - S / 2, cy - S / 2, S, S, S / 2);
      const rr = R - lw / 2, f = st.dur > 0 ? Math.min(1, st.pos / st.dur) : 0;
      c.fillStyle = p.accent;
      for (let i = 0; i < 60; i++) {
        if (i / 60 < f) continue;
        const a = -Math.PI / 2 + i * Math.PI / 30;
        c.beginPath(); c.arc(cx + rr * Math.cos(a), cy + rr * Math.sin(a), Math.max(1, lw * 0.22), 0, Math.PI * 2); c.fill();
      }
      if (f > 0) {
        c.strokeStyle = st.playing ? p.accent : p.color; c.lineWidth = lw; c.lineCap = "round";
        c.beginPath(); c.arc(cx, cy, rr, -Math.PI / 2, -Math.PI / 2 + f * Math.PI * 2); c.stroke();
      }
      const gap = Math.round(u * 0.025), time = st.dur > 0 ? `${fmtTime(st.pos)} / ${fmtTime(st.dur)}` : fmtTime(st.pos);
      const specs = [{ text: st.title, px: u * 0.085, weight: 700, color: p.color, max: 3 }, { text: st.artist, px: u * 0.065, weight: 500, color: p.accent, max: 2 },
        { text: p.album ? st.album : "", px: u * 0.055, weight: 500, color: p.accent, max: 1 }, { text: p.times ? time : "", px: u * 0.055, weight: 600, color: p.color, max: 1 }];
      if (land) {
        const x = m + 2 * R + m, bl = fitBlocks(c, th, W - m - x, H - 2 * m, specs, gap);
        drawBlocks(c, th, bl, x, (H - blockH(bl, gap)) / 2, gap);
      } else {
        const y = m + 2 * R + m, bl = fitBlocks(c, th, W - 2 * m, H - m - y, specs, gap);
        drawBlocks(c, th, bl, W / 2, y + Math.max(0, (H - m - y - blockH(bl, gap)) / 2), gap, "center");
      }
    },
  },
];

/** Яркий цвет обложки (vividColor); тёмные оттенки (синий, фиолетовый) высветлены сильнее, чтобы текст читался.
 *  Кэш в mem по обложке. Без обложки или без OffscreenCanvas — null. */
function coverColor(mem, st) {
  if (!st.cover || typeof OffscreenCanvas === "undefined") return null;
  if (mem.vc?.id === st.coverId) return mem.vc.color;
  const oc = new OffscreenCanvas(24, 24), x = oc.getContext("2d", { willReadFrequently: true });
  x.drawImage(st.cover, 0, 0, 24, 24);
  const color = vividColor(x.getImageData(0, 0, 24, 24).data);
  let out = null;
  if (color) { const [r, g, b] = rgb(color); out = mix(color, "#ffffff", 0.1 + 0.3 * (1 - (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255)); }
  mem.vc = { id: st.coverId, color: out };
  return out;
}

// ---------- «Уведомления» ----------

/** Ключ приложения в белом списке: идентификатор, а если его нет — имя. */
export const noteKey = (n) => n.appId || n.app || "?";

/** Известные приложения: их можно разрешить ещё до первого уведомления. Совпадение — по имени или идентификатору:
 *  у Telegram Desktop он «Telegram.TelegramDesktop», у версии из Microsoft Store — другой. */
export const NOTIFY_PRESETS = [{ key: "preset:telegram", name: "Telegram", re: /telegram/i }];
export const presetOf = (n) => NOTIFY_PRESETS.find((p) => p.re.test(`${n.app || ""} ${n.appId || ""}`));

/** Заголовок без лишнего: Telegram Desktop с несколькими аккаунтами дописывает «→ аккаунт» («Анна → Работа» — «Анна»). */
export function tidyTitle(n) {
  const t = String(n.title ?? "");
  return presetOf(n)?.key === "preset:telegram" ? t.replace(/\s+[→➜]\s+[^→➜]*$/u, "") : t;
}

/** Уведомления только от разрешённых приложений (allow — ключи noteKey и NOTIFY_PRESETS); пустой список — ничего. */
export function allowedNotes(list, allow) {
  const a = new Set(allow);
  return list.filter((n) => a.has(noteKey(n)) || a.has(presetOf(n)?.key));
}

/** Добавить уведомление в конец списка (самые старые отбрасываются, максимум max); тот же id повторно — не добавлять. */
export function mergeNote(list, n, max = 50) {
  return list.some((x) => x.id === n.id) ? list : [...list, n].slice(-max);
}

/** «срочно, Звонок» -> ["срочно", "звонок"]. */
export const keywords = (s) => String(s || "").split(/[,;\n]/).map((w) => w.trim().toLowerCase()).filter(Boolean);

/** Уведомление важное: в приложении, заголовке или тексте есть одно из слов (без учёта регистра). */
export function isImportant(n, words) {
  const t = `${n.app || ""} ${n.title || ""} ${n.body || ""}`.toLowerCase();
  return words.some((w) => t.includes(w));
}

/** data: {status, items: [уведомления от старых к новым, уже отфильтрованные по белому списку], allowed: сколько приложений разрешено}.
 *  recv у уведомления — когда оно пришло на страницу (0 — было в центре уведомлений ещё до подключения: «новым» не считается). */
function notifyState(now, data) {
  const base = clockPart(now), status = data?.status;
  if (status?.available === false) return { ...base, mode: "off", reason: clean(status.reason, 120) };
  if (!data?.items) return { ...base, mode: "wait" };
  const items = data.items.slice(-50).reverse().map((n) => {
    const title = clean(tidyTitle(n), 200), body = clean(n.body, 400);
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
  {
    id: "chat", name: "Чат",
    params: [
      { key: "rows", type: "select", label: "Сообщений", options: [[1, "1"], [2, "2"], [3, "3"]], def: 2 },
      { key: "fill", type: "bool", label: "Заливка пузырей", def: false },
      { key: "colors", type: "bool", label: "Разноцветные аватары", def: true },
      { key: "color", type: "color", label: "Цвет текста", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет имени и аватара", theme: "accent" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // как в мессенджере: аватар с инициалами, пузырь с именем и текстом, новое — внизу. Имя — заголовок уведомления
      // (у мессенджеров это отправитель), а если текста нет — приложение
      if (st.mode !== "ok" || !st.items.length) return notifyIdle(c, st, th, W, H, "Нет сообщений");
      const u = Math.min(W, H), m = Math.round(u * 0.04), g = Math.round(u * 0.03), pad = Math.round(u * 0.03);
      const list = st.items.slice(0, p.rows).reverse();
      const rowH = (H - 2 * m - g * (list.length - 1)) / list.length, r = Math.round(Math.min(rowH * 0.3, u * 0.075));
      list.forEach((n, i) => {
        const y = m + i * (rowH + g), who = (n.body ? n.title : n.app) || "Уведомление", text = n.body || n.title;
        const col = p.colors ? vividOf(who) : p.accent, bx = m + 2 * r + g, bw = W - m - bx;
        drawAvatar(c, th, m + r, y + rowH - r, r, who, col);
        roundRect(c, bx, y, bw, rowH, u * 0.035);
        if (p.fill) { c.fillStyle = th.card; c.fill(); }
        c.strokeStyle = col; c.lineWidth = 2; c.stroke();
        const np = Math.min(u * 0.05, rowH * 0.2), ny = Math.round(y + pad + np * 0.8);
        font(c, np, th, 500);
        const ago = agoRu(st.now - n.time), aw = c.measureText(ago).width;
        c.textAlign = "right"; c.fillStyle = p.color;
        c.fillText(ago, bx + bw - pad, ny);
        font(c, np, th, 700);
        c.textAlign = "left"; c.fillStyle = col;
        c.fillText(ellipsize(c, who, Math.max(20, bw - 3 * pad - aw)), bx + pad, ny);
        const top = y + pad + np * 1.3, px = Math.min(u * 0.07, rowH * 0.24), lh = Math.round(px * 1.2);
        const bl = layoutText(c, th, bw - 2 * pad, [{ text, px, weight: 500, color: p.color, max: Math.max(1, Math.floor((y + rowH - pad - top) / lh)) }]);
        drawBlocks(c, th, bl, bx + pad, top, 0);
      });
    },
  },
  {
    id: "people", name: "Аватары",
    params: [SHOW_BODY,
      { key: "rows", type: "select", label: "Записей", options: [[3, "3"], [4, "4"], [5, "5"]], def: 4 },
      { key: "by", type: "select", label: "Аватар по", options: [["app", "приложению"], ["title", "заголовку"]], def: "app" },
      { key: "color", type: "color", label: "Цвет заголовков", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет приложений и текста", theme: "accent" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      if (st.mode !== "ok" || !st.items.length) return notifyIdle(c, st, th, W, H, "Нет уведомлений");
      const u = Math.min(W, H), m = Math.round(u * 0.04), g = Math.round(u * 0.03), rowH = (H - 2 * m) / p.rows, r = Math.round(Math.min(rowH * 0.34, u * 0.08));
      st.items.slice(0, p.rows).forEach((n, i) => {
        const cy = m + i * rowH + rowH / 2, who = (p.by === "title" ? n.title : n.app) || n.app || "?";
        drawAvatar(c, th, m + r, cy, r, who, vividOf(who));
        const x = m + 2 * r + g, w = W - m - x, tp = Math.min(u * 0.065, rowH * 0.3), sp = Math.min(u * 0.05, rowH * 0.24), top = cy - (tp + sp) * 0.6;
        font(c, sp, th, 500);
        const ago = agoRu(st.now - n.time), aw = c.measureText(ago).width;
        c.textAlign = "right"; c.fillStyle = p.accent;
        c.fillText(ago, W - m, Math.round(top + tp));
        font(c, tp, th, 700);
        c.textAlign = "left"; c.fillStyle = p.color;
        c.fillText(ellipsize(c, n.title || n.app || "Уведомление", Math.max(20, w - aw - g)), x, Math.round(top + tp));
        font(c, sp, th, 500);
        c.fillStyle = p.accent;
        const sub = p.body && n.body ? (n.app ? `${n.app}: ${n.body}` : n.body) : n.app;
        c.fillText(ellipsize(c, sub || "", w), x, Math.round(top + tp * 1.2 + sp));
      });
    },
  },
  {
    id: "badge", name: "Значок",
    params: [
      { key: "span", type: "select", label: "Считать", options: [["today", "за сегодня"], ["hour", "за час"], ["all", "все"]], def: "today" },
      { key: "last", type: "bool", label: "Последнее уведомление", def: true },
      { key: "color", type: "color", label: "Цвет текста", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет значка", theme: "danger" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      if (st.mode !== "ok" || !st.allowed) return notifyIdle(c, st, th, W, H);
      const day = new Date(st.now).toDateString();
      const list = st.items.filter((n) => p.span === "all" || (p.span === "hour" ? st.now - n.time < 3600000 : new Date(n.time).toDateString() === day));
      const u = Math.min(W, H), m = Math.round(u * 0.06), gap = Math.round(u * 0.02), n = p.last ? list[0] : null, side = !!n && W >= H;
      // значок слева и текст справа; в портрете и без последнего уведомления — значок сверху, текст под ним
      const R = Math.round(side ? Math.min(W * 0.22, H * 0.38) : Math.min(W * 0.3, H * (n ? 0.2 : 0.3)));
      const cx = side ? m + R : W / 2, cy = side ? H / 2 : m + R + (n ? 0 : H * 0.05), s = list.length > 999 ? "999+" : String(list.length);
      c.beginPath(); c.arc(Math.round(cx), Math.round(cy), R, 0, Math.PI * 2);
      if (list.length) { c.fillStyle = p.accent; c.fill(); } else { c.strokeStyle = p.accent; c.lineWidth = Math.max(2, R * 0.06); c.stroke(); }
      font(c, fitPx(c, s, R * 1.4, R, th, 800, true), th, 800);
      drawDigits(c, s, Math.round(cx - digitsWidth(c, s) / 2), baseFor(c, cy), () => (list.length ? "#000000" : p.accent));
      const what = p.span === "today" ? "уведомлений сегодня" : p.span === "hour" ? "уведомлений за час" : "уведомлений всего";
      const tx = side ? cx + R + m : m, tw = side ? W - m - tx : W - 2 * m, ty = side ? m : cy + R + m * 0.6, availH = H - m - ty;
      const specs = [{ text: what, px: u * 0.06, weight: 600, color: p.accent, max: 2 }];
      if (n) specs.push({ text: n.app, px: u * 0.055, weight: 600, color: p.color, max: 1 }, { text: n.title, px: u * 0.075, weight: 700, color: p.color, max: 3 });
      const bl = fitBlocks(c, th, tw, availH, specs, gap);
      drawBlocks(c, th, bl, side ? tx : W / 2, side ? ty + Math.max(0, (availH - blockH(bl, gap)) / 2) : ty, gap, side ? "left" : "center");
    },
  },
  {
    id: "urgent", name: "Важные",
    params: [HOLD,
      { key: "words", type: "text", label: "Слова (через запятую)", def: "срочно, важно, позвони, звонок, urgent" },
      { key: "blink", type: "bool", label: "Мигать рамкой", def: false },
      SHOW_BODY,
      { key: "color", type: "color", label: "Цвет текста", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет рамки", theme: "danger" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // только уведомления со словами из списка: карточка в толстой рамке; без них — часы и счётчик важных за сегодня
      if (st.mode !== "ok" || !st.allowed) return notifyIdle(c, st, th, W, H);
      const words = keywords(p.words), hot = st.items.filter((x) => isImportant(x, words)), n = hot[0];
      const day = new Date(st.now).toDateString(), today = hot.filter((x) => new Date(x.time).toDateString() === day).length;
      if (!n || !n.recv || st.now - n.recv >= p.hold * 1000) {
        return placeholder(c, st, th, W, H, words.length ? "Важных нет" : "Слова не заданы", `Важных сегодня: ${today}`, p.accent, true);
      }
      const u = Math.min(W, H), lw = Math.round(u * (p.blink && st.S % 2 ? 0.012 : 0.035)), m = Math.round(u * 0.05 + u * 0.035);
      const w = W - 2 * m, hp = Math.round(u * 0.058), gap = Math.round(u * 0.03);
      c.fillStyle = p.accent;
      for (const [x, y, rw, rh] of [[0, 0, W, lw], [0, H - lw, W, lw], [0, 0, lw, H], [W - lw, 0, lw, H]]) c.fillRect(x, y, rw, rh);
      font(c, hp * 0.9, th, 500);
      const ago = agoRu(st.now - n.time), aw = c.measureText(ago).width;
      c.textAlign = "right"; c.fillStyle = p.color;
      c.fillText(ago, W - m, m + hp);
      font(c, hp, th, 800);
      c.textAlign = "left"; c.fillStyle = p.accent;
      c.fillText(ellipsize(c, `ВАЖНО · ${n.app || "уведомление"}`, Math.max(20, w - aw - gap)), m, m + hp);
      const top = m + hp * 1.6, body = p.body && n.body;
      const bl = fitBlocks(c, th, w, H - m - top, [{ text: n.title, px: u * 0.11, weight: 700, color: p.color, max: body ? 2 : 4 },
        { text: body ? n.body : "", px: u * 0.065, weight: 500, color: p.color, max: 3 }], gap);
      drawBlocks(c, th, bl, m, top, gap);
    },
  },
  {
    id: "pile", name: "Стопка",
    params: [SHOW_BODY,
      { key: "lines", type: "select", label: "Строк текста", options: [[1, "1"], [2, "2"], [3, "3"]], def: 2 },
      { key: "color", type: "color", label: "Цвет заголовка и текста", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет приложения и рамок", theme: "accent" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // последнее уведомление всегда на экране; за ним — контуры ещё 1–2 карточек, если есть более старые
      if (st.mode !== "ok" || !st.items.length) return notifyIdle(c, st, th, W, H, "Нет уведомлений");
      const n = st.items[0], more = st.items.length - 1, u = Math.min(W, H), m = Math.round(u * 0.05), o = Math.round(u * 0.03);
      const layers = Math.min(2, more), x = m, y = m + layers * o, w = W - 2 * m - layers * o, h = H - 2 * m - layers * o, r = u * 0.04;
      c.strokeStyle = p.accent; c.lineWidth = 2;
      for (let i = layers; i >= 1; i--) { roundRect(c, x + i * o, y - i * o, w, h, r); c.stroke(); }
      roundRect(c, x, y, w, h, r);
      c.fillStyle = th.bg; c.fill(); c.stroke();
      const pad = Math.round(u * 0.05), ix = x + pad, iw = w - 2 * pad, hp = Math.round(u * 0.058), gap = Math.round(u * 0.025);
      font(c, hp * 0.85, th, 500);
      const ago = agoRu(st.now - n.time), aw = c.measureText(ago).width;
      c.textAlign = "right"; c.fillStyle = p.color;
      c.fillText(ago, ix + iw, y + pad + hp);
      font(c, hp, th, 700);
      c.textAlign = "left"; c.fillStyle = p.accent;
      c.fillText(ellipsize(c, n.app || "Уведомление", Math.max(20, iw - aw - 10)), ix, y + pad + hp);
      const foot = more ? Math.round(hp * 1.5) : 0, top = y + pad + hp * 1.7, body = p.body && n.body;
      const bl = fitBlocks(c, th, iw, y + h - pad - foot - top, [{ text: n.title, px: u * 0.095, weight: 700, color: p.color, max: body ? 2 : 4 },
        { text: body ? n.body : "", px: u * 0.062, weight: 500, color: p.color, max: p.lines }], gap);
      drawBlocks(c, th, bl, ix, top, gap);
      if (more) {
        font(c, hp * 0.85, th, 600);
        c.fillStyle = p.accent; c.textAlign = "right";
        c.fillText(`ещё ${more > 99 ? "99+" : more}`, ix + iw, y + h - pad);
      }
    },
  },
  {
    id: "big", name: "Крупно",
    params: [HOLD, SHOW_BODY,
      { key: "color", type: "color", label: "Цвет заголовка", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет приложения и текста", theme: "accent" }],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // заголовок как можно крупнее — читается через комнату
      const n = st.items?.[0];
      if (st.mode !== "ok" || !n || !n.recv || st.now - n.recv >= p.hold * 1000) return notifyIdle(c, st, th, W, H);
      const u = Math.min(W, H), m = Math.round(u * 0.05), w = W - 2 * m, hp = Math.round(u * 0.06), gap = Math.round(u * 0.035);
      font(c, hp, th, 600);
      c.fillStyle = p.accent; c.textAlign = "center";
      c.fillText(ellipsize(c, `${n.app || "Уведомление"} · ${agoRu(st.now - n.time)}`, w), Math.round(W / 2), m + hp);
      const top = m + hp * 1.6, areaH = H - m - top, body = p.body && n.body;
      let bl;
      for (let px = Math.min(H * 0.22, W * 0.17); ; px -= 2) {
        bl = layoutText(c, th, w, [{ text: n.title, px, weight: 800, color: p.color, max: 3 },
          { text: body ? n.body : "", px: Math.max(14, px * 0.5), weight: 500, color: p.accent, max: 3 }]);
        if (blockH(bl, gap) <= areaH || px <= 18) break;
      }
      drawBlocks(c, th, bl, W / 2, top + Math.max(0, (areaH - blockH(bl, gap)) / 2), gap, "center");
    },
  },
];

// ---------- «Динамические уведомления» ----------
// Не самостоятельный экран, а то, как свежее уведомление на несколько секунд появляется поверх других источников:
// сцен и трансляции экрана. Логика — очередь Popups по правилам POPUP_RULES, вид — скины POPUP_SKINS. Хранится
// в espd.scene.overlay ({...правила, style: скин, theme: тема или "" — как у сцены, bg: фон превью}) и
// espd.scene.popup.<скин> (параметры скина): общее у сцены на плате, трансляции экрана и редактора.

export const POPUP_ID = "popup";

/** Правила показа — общие для всех скинов; схема та же, что у параметров скина: по ней страница строит форму. */
export const POPUP_RULES = [
  { key: "on", type: "bool", label: "Показывать поверх изображения", def: true },
  { key: "scenes", type: "bool", label: "Поверх сцен", def: true },
  { key: "stream", type: "bool", label: "Поверх трансляции экрана", def: true },
  { key: "secs", type: "range", label: "Время показа, с", min: 3, max: 60, def: 8 },
  { key: "order", type: "select", label: "Пришло следующее", options: [["replace", "показать сразу"], ["queue", "в очередь"]], def: "replace" },
  { key: "group", type: "bool", label: "Подряд от одного приложения — одним (×N)", def: true },
  { key: "imp", type: "select", label: "Важные", options: [["boost", "вдвое дольше, цветом «важное»"], ["plain", "как обычные"], ["only", "показывать только их"]], def: "boost" },
  { key: "words", type: "text", label: "Важные — со словами (через запятую)", def: "срочно, важно, позвони, звонок, urgent" },
  { key: "quiet", type: "text", label: "Тихие часы: только важные (23:00-08:00)", def: "" },
  { key: "privacy", type: "select", label: "Что видно", options: [["all", "заголовок и текст"], ["title", "только заголовок"], ["app", "только приложение"]], def: "all" },
  { key: "anim", type: "bool", label: "Выезжает (3 кадра)", def: true },
  { key: "progress", type: "bool", label: "Полоска оставшегося времени", def: true },
];
/** Фон превью в редакторе: на плату не влияет. */
export const POPUP_BGS = [["scene", "сцена на плате"], ["screen", "рабочий стол"]];
/** Что крутить в превью и на миниатюрах скинов: последние уведомления разрешённых приложений (пока их нет — образцы) или образцы. */
export const POPUP_DEMOS = [["real", "последние уведомления"], ["sample", "образцы"]];

/** «23:00-08:00» -> [минута начала, минута конца] (через полночь — начало больше конца); пусто или ошибка — null. */
export function parseQuiet(s) {
  const m = /^\s*(\d{1,2})(?:[:.](\d{2}))?\s*[-–—]\s*(\d{1,2})(?:[:.](\d{2}))?\s*$/.exec(String(s ?? ""));
  if (!m) return null;
  const [h1, m1, h2, m2] = [m[1], m[2] || 0, m[3], m[4] || 0].map(Number);
  if (h1 > 24 || h2 > 24 || m1 > 59 || m2 > 59) return null;
  const a = (h1 * 60 + m1) % 1440, b = (h2 * 60 + m2) % 1440;
  return a === b ? null : [a, b];
}

/** Момент now (мс, местное время) — в тихих часах q (parseQuiet). */
export function inQuiet(now, q) {
  if (!q) return false;
  const d = new Date(now), m = d.getHours() * 60 + d.getMinutes();
  return q[0] < q[1] ? m >= q[0] && m < q[1] : m >= q[0] || m < q[1];
}

/** Уведомление для скина: почищенное и только то, что разрешено «Что видно». title/body — заголовок (без заголовка —
 *  текст) и текст под ним; who/text — поля как есть для строк, которые выбирает пользователь (POP_FIELDS): от кого или
 *  проект (заголовок) и текст; пустые, если «Что видно» их скрывает. appId — для значка приложения. */
function privacyOf(n, mode, now) {
  const app = clean(n.app || n.appId, 60) || "Уведомление", title = clean(tidyTitle(n), 200), body = clean(n.body, 400), time = +n.time || now;
  const appId = String(n.appId || "");
  if (mode === "app") return { appId, app, title: "Новое уведомление", body: "", who: "", text: "", time };
  if (mode === "title") return { appId, app, title: title || "Новое уведомление", body: "", who: title, text: "", time };
  return { appId, app, title: title || body || "Новое уведомление", body: title ? body : "", who: title, text: body, time };
}

const POP_STEPS = [0.45, 0.8, 1], POP_STEP_MS = 110;  // выезд — 3 кадра: доля пути на кадре
const POP_QUEUE = 4, POP_FAST = 3000;                   // очередь не длиннее; пока кто-то ждёт — показ короче (не меньше 3 с)

/** Очередь всплывающих уведомлений. Время — параметр (мс), поэтому логика проверяется без таймеров.
 *  - Свежее уведомление показывается r.secs секунд; важное (слова r.words) при r.imp = "boost" — вдвое дольше.
 *  - r.group: следующее от того же приложения, пока первое на экране или в очереди, не новое окно, а «×N» и новый текст;
 *    время показа начинается заново.
 *  - r.order = "replace": новое сразу вытесняет текущее (но обычное не вытесняет важное — ждёт его).
 *    "queue": по очереди; пока кто-то ждёт, текущее держится вдвое меньше (не меньше 3 с). Важные — вперёд обычных.
 *  - r.imp = "only" — только важные; r.quiet — тихие часы, в них только важные.
 *  test — пример с кнопки: без фильтров, показывается при любых «Где показывать». */
export class Popups {
  constructor() { this.cur = null; this.queue = []; }

  clear() { this.cur = null; this.queue = []; }

  /** Принять свежее уведомление n ({appId, app, title, body, time}) по правилам r на момент now. true — будет показано. */
  push(n, r, now = Date.now(), test = false) {
    const imp = isImportant(n, keywords(r.words));
    if (!test && ((r.imp === "only" && !imp) || (!imp && inQuiet(now, parseQuiet(r.quiet))))) return false;
    this.tick(now);
    const hot = imp && r.imp !== "plain", key = test ? "\u0000test" : noteKey(n), dur = r.secs * 1000 * (hot ? 2 : 1);
    const same = r.group && !test ? [this.cur, ...this.queue].find((x) => x?.key === key) : null;
    if (same) {
      Object.assign(same, { n, count: same.count + 1, hot: same.hot || hot, dur: Math.max(same.dur, dur) });
      if (same === this.cur) same.until = now + same.dur;
      return true;
    }
    const item = { n, key, hot, dur, test, count: 1, shown: 0, until: 0 };
    if (!this.cur || (r.order === "replace" && (hot || !this.cur.hot))) { this._show(item, now); return true; }
    if (r.order === "replace") this.queue = this.queue.filter((x) => x.hot);  // ждать важного — только последнему обычному
    const i = hot ? this.queue.findIndex((x) => !x.hot) : -1;
    if (i < 0) this.queue.push(item); else this.queue.splice(i, 0, item);
    if (this.queue.length > POP_QUEUE) { const j = this.queue.findIndex((x) => !x.hot); this.queue.splice(Math.max(0, j), 1); }
    return true;
  }

  _show(x, now) { x.shown = now; x.until = now + x.dur; this.cur = x; }
  _end(x) { return this.queue.length ? Math.min(x.until, x.shown + Math.max(POP_FAST, x.dur / 2)) : x.until; }

  /** Довести очередь до момента now: отжившее уходит, следующее начинается с конца предыдущего. Текущее или null. */
  tick(now) {
    while (this.cur && now >= this._end(this.cur)) {
      const end = this._end(this.cur), next = this.queue.shift();
      this.cur = null;
      if (next) this._show(next, end);
    }
    return this.cur;
  }

  /** Что рисовать на момент now: {n, count, more (ждут в очереди), hot, test, k (доля выезда 0..1), left (доля
   *  оставшегося времени), progress, now} или null. */
  view(now, r) {
    const x = this.tick(now);
    if (!x) return null;
    const end = this._end(x), t = now - x.shown, step = r.anim ? Math.floor(t / POP_STEP_MS) : POP_STEPS.length;
    return { n: privacyOf(x.n, r.privacy, now), count: x.count, more: this.queue.length, hot: x.hot, test: x.test,
      k: POP_STEPS[Math.max(0, Math.min(step, POP_STEPS.length - 1))], left: Math.min(1, Math.max(0, (end - now) / Math.max(1, end - x.shown))),
      progress: r.progress, now };
  }

  /** Через сколько мс картинка изменится (кадр выезда, шаг полоски, конец показа); null — ничего не показано. */
  next(now, r) {
    const x = this.tick(now);
    if (!x) return null;
    const t = now - x.shown;
    let ms = this._end(x) - now;
    if (r.anim && t < POP_STEP_MS * (POP_STEPS.length - 1)) ms = Math.min(ms, POP_STEP_MS - (t % POP_STEP_MS));
    if (r.progress) ms = Math.min(ms, 1000 - (t % 1000));
    return Math.max(1, Math.ceil(ms));
  }

  /** Когда покажется всё, что есть сейчас, если больше ничего не придёт. */
  idleAt(now) {
    const p = Object.assign(new Popups(), { cur: this.cur && { ...this.cur }, queue: this.queue.map((x) => ({ ...x })) });
    let t = now;
    while (p.tick(t)) t = p._end(p.cur);
    return t;
  }
}

// --- вид: скины всплывающих уведомлений ---
// draw(c, v, p, th, W, H): v — Popups.view (n уже почищено), рисует поверх уже нарисованной картинки. Фон под текстом
// сплошной: полупрозрачная плашка на видео в RGB565 и JPEG читалась бы плохо. cover — скин закрывает весь экран
// (картинку под ним можно не рисовать). Важное (v.hot) — цветом danger темы.

const popAccent = (v, p, th) => (v.hot ? th.danger : p.accent);
const slide = (v, d) => Math.round((1 - v.k) * d);  // сдвиг при выезде: k = 1 — на месте
/** «×3 · ещё 2» или «только что». */
function popMeta(v) {
  const s = [];
  if (v.count > 1) s.push(`×${v.count}`);
  if (v.more) s.push(`ещё ${v.more}`);
  return s.length ? s.join(" · ") : agoRu(v.now - v.n.time);
}
/** Кто «говорит»: у мессенджеров заголовок — отправитель; без текста — приложение. */
const whoOf = (n) => (n.body ? n.title : n.app) || n.app || "?";

const POP_POS = { key: "pos", type: "select", label: "Где", options: [["bottom", "снизу"], ["top", "сверху"]], def: "bottom" };
// compat — прежние значения: аватар был флажком «с инициалами» (был — значок, теперь он по умолчанию; не было — без аватара)
const POP_AVATAR = { key: "avatar", type: "select", label: "Аватар", options: [["icon", "значок приложения"], ["initials", "инициалы"], ["none", "нет"]],
  def: "icon", compat: { true: "icon", false: "none" } };
/** Что может стоять в строке уведомления (конструктор строк): от кого или проект — заголовок уведомления (у мессенджеров
 *  отправитель, у Claude — название чата), текст, приложение. */
export const POP_FIELDS = [["who", "от кого / проект"], ["text", "текст уведомления"], ["app", "приложение"], ["none", "ничего"]];

/** [верхняя, нижняя] строки из полей l1, l2 (POP_FIELDS) уведомления n (privacyOf). Пустое или повтор — строка
 *  сдвигается вниз, сверху тогда приложение; совсем пусто («Что видно» всё скрыло) — приложение и «Новое уведомление». */
export function popLines(n, l1, l2) {
  const val = (k) => (k === "app" ? n.app : k === "who" ? n.who ?? (n.body ? n.title : "") : k === "text" ? n.text ?? n.body : "") || "";
  let [a, b] = [...new Set([val(l1), val(l2)].filter(Boolean))];
  if (!b) { b = a; a = ""; }  // одна строка — она внизу
  if (!b) b = n.title;
  if (!a) [a, b] = b === n.app ? [n.app, n.title] : [n.app, b];
  return [a, b];
}
const POP_COLOR = { key: "color", type: "color", label: "Цвет текста", theme: "fg" };
const POP_ACCENT = { key: "accent", type: "color", label: "Цвет приложения и рамки", theme: "accent" };

export const POPUP_SKINS = [
  {
    id: "strip", name: "Полоса",
    params: [POP_POS, { key: "size", type: "range", label: "Высота, % экрана", min: 20, max: 45, def: 32 }, { ...POP_AVATAR, def: "none" },
      POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // во всю ширину у края; черта со стороны картинки — она же оставшееся время
      const u = Math.min(W, H), h = Math.round(Math.max(36, u * p.size / 100)), top = p.pos === "top", n = v.n, a = popAccent(v, p, th);
      const line = Math.max(2, Math.round(h * 0.035)), m = Math.round(Math.max(4, u * 0.035)), y = top ? 0 : H - h;
      c.translate(0, top ? -slide(v, h) : slide(v, h));
      c.fillStyle = th.bg;
      c.fillRect(0, y, W, h);
      c.fillStyle = a;
      c.fillRect(0, top ? y + h - line : y, v.progress ? Math.round(W * v.left) : W, line);
      let x = m;
      if (p.avatar !== "none") {
        const r = Math.round(h * 0.27);
        drawBadge(c, th, m + r, y + (top ? 0 : line) + (h - line) / 2, r, n, whoOf(n), a, p.avatar);
        x = m + 2 * r + m;
      }
      const tw = W - m - x, body = n.body, ap = h * 0.17, tp = h * (body ? 0.25 : 0.32), bp = h * 0.19;
      let by = y + (top ? 0 : line) + m * 0.6 + ap;
      font(c, ap, th, 500);
      const meta = popMeta(v), metaW = c.measureText(meta).width;
      c.fillStyle = p.color; c.textAlign = "right";
      c.fillText(meta, W - m, Math.round(by));
      font(c, ap, th, 700);
      c.fillStyle = a; c.textAlign = "left";
      c.fillText(ellipsize(c, n.app, Math.max(20, tw - metaW - m)), x, Math.round(by));
      by += ap * 0.35 + tp;
      font(c, tp, th, 700);
      c.fillStyle = p.color;
      c.fillText(ellipsize(c, n.title, tw), x, Math.round(by));
      if (body) {
        by += tp * 0.3 + bp;
        font(c, bp, th, 500);
        c.fillText(ellipsize(c, body, tw), x, Math.round(by));
      }
    },
  },
  {
    id: "toast", name: "Тост",
    params: [{ key: "corner", type: "select", label: "Угол", options: [["tr", "правый верхний"], ["br", "правый нижний"], ["tl", "левый верхний"], ["bl", "левый нижний"]], def: "tr" },
      { key: "width", type: "range", label: "Ширина, % экрана", min: 50, max: 100, def: 72 },
      { key: "lines", type: "select", label: "Строк текста", options: [[0, "без текста"], [1, "1"], [2, "2"], [3, "3"]], def: 2 },
      POP_AVATAR, POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // карточка в углу, выезжает сбоку; высота — по тексту
      const u = Math.min(W, H), m = Math.round(u * 0.035), pad = Math.round(u * 0.035), gap = Math.round(u * 0.015), n = v.n, a = popAccent(v, p, th);
      const w = Math.min(W - 2 * m, Math.round(W * p.width / 100)), r = p.avatar !== "none" ? Math.round(u * 0.065) : 0;
      const tx = pad + (r ? 2 * r + pad : 0), tw = w - tx - pad, hp = Math.round(u * 0.05), head = Math.round(hp * 1.45);
      const bar = v.progress ? Math.max(3, Math.round(u * 0.012)) : 0;
      const bl = fitBlocks(c, th, tw, H - 2 * m - 2 * pad - head - (bar ? bar + gap : 0), [
        { text: n.title, px: u * 0.072, weight: 700, color: p.color, max: 2 },
        { text: p.lines ? n.body : "", px: u * 0.058, weight: 500, color: p.color, max: Math.max(1, p.lines) }], gap);
      const h = Math.round(Math.max(2 * pad + head + blockH(bl, gap) + (bar ? bar + gap : 0), 2 * pad + 2 * r));
      const right = p.corner[1] === "r", x = right ? W - m - w : m, y = p.corner[0] === "t" ? m : H - m - h;
      c.translate(right ? slide(v, w + m) : -slide(v, w + m), 0);
      roundRect(c, x, y, w, h, u * 0.03);
      c.fillStyle = th.bg; c.fill();
      c.strokeStyle = a; c.lineWidth = 2; c.stroke();
      if (r) drawBadge(c, th, x + pad + r, y + pad + r, r, n, whoOf(n), a, p.avatar);
      font(c, hp, th, 500);
      const meta = popMeta(v), metaW = c.measureText(meta).width;
      c.fillStyle = p.color; c.textAlign = "right";
      c.fillText(meta, x + w - pad, y + pad + hp);
      font(c, hp, th, 700);
      c.fillStyle = a; c.textAlign = "left";
      c.fillText(ellipsize(c, n.app, Math.max(20, tw - metaW - gap)), x + tx, y + pad + hp);
      drawBlocks(c, th, bl, x + tx, y + pad + head, gap);
      if (bar) { c.fillStyle = a; c.fillRect(x + pad, y + h - pad + Math.round(gap / 2) - bar, Math.round((w - 2 * pad) * v.left), bar); }
    },
  },
  {
    id: "pill", name: "Капсула",
    params: [{ ...POP_POS, def: "top" }, { key: "size", type: "range", label: "Высота, % экрана", min: 12, max: 24, def: 17 }, POP_AVATAR,
      { key: "l1", type: "select", label: "Верхняя строка (мелко, цветом)", options: POP_FIELDS, def: "who" },
      { key: "l2", type: "select", label: "Нижняя строка (крупно)", options: POP_FIELDS, def: "text" },
      { key: "meta", type: "bool", label: "Время и ×N в верхней строке", def: false },
      POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // компактная капсула по центру у края: две строки из выбранных полей (popLines); ширина — по тексту
      const u = Math.min(W, H), m = Math.round(u * 0.035), h = Math.round(u * p.size / 100), n = v.n, a = popAccent(v, p, th);
      const r = p.avatar !== "none" ? Math.round(h * 0.36) : 0, ap = h * 0.24, tp = h * 0.32, meta = popMeta(v), [hi, lo] = popLines(n, p.l1, p.l2);
      const rest = p.meta ? ` · ${meta}` : "";
      font(c, tp, th, 700);
      const tW = c.measureText(lo).width;
      font(c, ap, th, 500);
      const restW = c.measureText(rest).width;
      font(c, ap, th, 700);
      const aW = c.measureText(hi).width + restW;
      const lead = r ? h / 2 + r + h * 0.18 : h * 0.45, tail = h * 0.45;
      const w = Math.min(W - 2 * m, Math.max(Math.round(W * 0.45), Math.round(lead + Math.max(tW, aW) + tail)));
      const x = Math.round((W - w) / 2), top = p.pos === "top", y = top ? m : H - m - h, tw = w - lead - tail;
      c.translate(0, top ? -slide(v, h + m) : slide(v, h + m));
      roundRect(c, x, y, w, h, h / 2);
      c.fillStyle = th.bg; c.fill();
      c.strokeStyle = a; c.lineWidth = 2; c.stroke();
      if (r) drawBadge(c, th, x + h / 2, y + h / 2, r, n, whoOf(n), a, p.avatar);
      const ay = Math.round(y + h * 0.42);
      font(c, ap, th, 700);
      const head = ellipsize(c, hi, Math.max(20, tw - restW)), headW = c.measureText(head).width;
      c.textAlign = "left"; c.fillStyle = a;
      c.fillText(head, Math.round(x + lead), ay);
      font(c, ap, th, 500);
      c.fillStyle = p.color;
      if (rest && headW + restW <= tw) c.fillText(rest, Math.round(x + lead + headW), ay);  // не влезло — без «×N» и времени
      font(c, tp, th, 700);
      c.fillText(ellipsize(c, lo, tw), Math.round(x + lead), Math.round(y + h * 0.8));
      if (v.progress) {
        const bh = Math.max(2, Math.round(h * 0.05));
        c.fillStyle = a;
        c.fillRect(Math.round(x + h / 2), y + h - 2 - bh - 1, Math.round((w - h) * v.left), bh);
      }
    },
  },
  {
    id: "chat", name: "Сообщение",
    params: [POP_POS, { key: "lines", type: "select", label: "Строк текста", options: [[1, "1"], [2, "2"], [3, "3"]], def: 2 },
      { key: "avatar", type: "select", label: "Аватар", options: [["initials", "инициалы отправителя"], ["icon", "значок приложения"]], def: "initials" },
      { key: "colors", type: "bool", label: "Разноцветные аватары", def: true }, POP_COLOR, { ...POP_ACCENT, label: "Цвет имени и рамки" }],
    draw(c, v, p, th, W, H) {
      // как в мессенджере: аватар отправителя и пузырь с именем и текстом
      const u = Math.min(W, H), m = Math.round(u * 0.035), g = Math.round(u * 0.025), pad = Math.round(u * 0.03), n = v.n;
      const who = whoOf(n), text = n.body || n.title, col = v.hot ? th.danger : p.colors ? vividOf(who) : p.accent;
      const r = Math.round(u * 0.07), bx = m + 2 * r + g, bw = W - m - bx, np = Math.round(u * 0.05), head = Math.round(np * 1.4);
      const bar = v.progress ? Math.max(3, Math.round(u * 0.012)) : 0;
      const bl = layoutText(c, th, bw - 2 * pad, [{ text, px: u * 0.066, weight: 500, color: p.color, max: p.lines }]);
      const h = Math.round(Math.max(2 * r, 2 * pad + head + blockH(bl, 0) + (bar ? bar + g : 0)));
      const top = p.pos === "top", y = top ? m : H - m - h;
      c.translate(0, top ? -slide(v, h + m) : slide(v, h + m));
      drawBadge(c, th, m + r, top ? y + r : y + h - r, r, n, who, col, p.avatar);
      roundRect(c, bx, y, bw, h, u * 0.035);
      c.fillStyle = th.bg; c.fill();
      c.strokeStyle = col; c.lineWidth = 2; c.stroke();
      font(c, np, th, 500);
      const meta = popMeta(v), metaW = c.measureText(meta).width;
      c.textAlign = "right"; c.fillStyle = p.color;
      c.fillText(meta, bx + bw - pad, y + pad + np);
      font(c, np, th, 700);
      c.textAlign = "left"; c.fillStyle = col;
      c.fillText(ellipsize(c, who, Math.max(20, bw - 3 * pad - metaW)), bx + pad, y + pad + np);
      drawBlocks(c, th, bl, bx + pad, y + pad + head, 0);
      if (bar) { c.fillStyle = col; c.fillRect(bx + pad, y + h - pad + Math.round(g / 2) - bar, Math.round((bw - 2 * pad) * v.left), bar); }
    },
  },
  {
    id: "frame", name: "Рамка",
    params: [{ key: "thick", type: "range", label: "Толщина рамки, px", min: 4, max: 24, def: 10 }, { ...POP_POS, label: "Подпись", def: "top" },
      { key: "body", type: "bool", label: "Текст уведомления", def: false }, { ...POP_COLOR, label: "Цвет подписи", theme: "bg" },
      { ...POP_ACCENT, label: "Цвет рамки" }],
    draw(c, v, p, th, W, H) {
      // картинку почти не закрывает: цветная рамка по краю экрана и плашка с подписью в углу
      const u = Math.min(W, H), a = popAccent(v, p, th), n = v.n, lw = Math.max(2, Math.round(p.thick * v.k));
      c.fillStyle = a;
      for (const [x, y, w, h] of [[0, 0, W, lw], [0, H - lw, W, lw], [0, 0, lw, H], [W - lw, 0, lw, H]]) c.fillRect(x, y, w, h);
      const hp = Math.round(u * 0.06), bp = Math.round(u * 0.05), pad = Math.round(u * 0.025), top = p.pos === "top";
      const body = p.body && n.body, bar = v.progress ? Math.max(3, Math.round(u * 0.012)) : 0, maxW = W - 2 * lw;
      const head = `${n.app} · ${n.title}`, meta = popMeta(v);
      font(c, hp, th, 500);
      const metaW = c.measureText(meta).width;
      font(c, hp, th, 700);
      let need = c.measureText(head).width + metaW + 3 * pad;
      if (body) { font(c, bp, th, 500); need = Math.max(need, c.measureText(body).width + 2 * pad); }
      const bw = Math.round(Math.min(maxW, need)), bh = Math.round(pad + hp * 1.25 + (body ? bp * 1.3 : 0) + pad * 0.6 + bar);
      const x = lw, y = top ? lw : H - lw - bh;
      c.fillStyle = a;
      c.fillRect(x, y, bw, bh);
      c.fillStyle = p.color;
      font(c, hp, th, 500);
      c.textAlign = "right";
      c.fillText(meta, x + bw - pad, y + pad + hp);
      font(c, hp, th, 700);
      c.textAlign = "left";
      c.fillText(ellipsize(c, head, Math.max(20, bw - 3 * pad - metaW)), x + pad, y + pad + hp);
      if (body) { font(c, bp, th, 500); c.fillText(ellipsize(c, body, bw - 2 * pad), x + pad, Math.round(y + pad + hp * 1.25 + bp)); }
      if (bar) c.fillRect(x + pad, y + bh - pad * 0.6 - bar + 1, Math.round((bw - 2 * pad) * v.left), bar);
    },
  },
  {
    id: "full", name: "На весь экран", cover: true,
    params: [{ key: "look", type: "select", label: "Вид", options: [["card", "карточка"], ["big", "крупно"], ["pile", "стопка"]], def: "card" },
      { key: "body", type: "bool", label: "Показывать текст", def: true }, { ...POP_COLOR, label: "Цвет заголовка" }, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // карточкой на весь экран — скином источника «Уведомления» на одном уведомлении
      c.fillStyle = th.bg;
      c.fillRect(0, 0, W, H);
      const skin = NOTIFY_SKINS.find((k) => k.id === p.look), a = popAccent(v, p, th);
      const app = v.count > 1 ? `${v.n.app} ×${v.count}` : v.n.app, n = { ...v.n, app, recv: v.now };
      const older = Array.from({ length: Math.min(99, v.more) }, () => ({ app: "", title: "", body: "", time: v.now, recv: 0 }));
      c.save();
      skin.draw(c, { ...clockPart(v.now), mode: "ok", allowed: 1, today: 1, items: [n, ...older] }, { hold: 300, body: p.body, lines: 3, color: p.color, accent: a }, th, W, H);
      c.restore();
      if (v.progress) {
        const bh = Math.max(4, Math.round(Math.min(W, H) * 0.015));
        c.fillStyle = a;
        c.fillRect(0, H - bh, Math.round(W * v.left), bh);
      }
    },
  },
];

/** Фон превью «рабочий стол»: окна на синем — так видно, как уведомление ляжет на трансляцию экрана. */
function drawDesk(c, W, H) {
  const u = Math.min(W, H), bar = Math.round(u * 0.08);
  c.fillStyle = "#003c78";
  c.fillRect(0, 0, W, H);
  const win = (fx, fy, fw, fh, color) => {
    const [x, y, w, h] = [fx * W, fy * (H - bar), fw * W, fh * (H - bar)].map(Math.round);
    c.fillStyle = "#ffffff"; c.fillRect(x, y, w, h);
    c.fillStyle = color; c.fillRect(x, y, w, Math.round(u * 0.06));
    c.fillStyle = "#5a6470";
    for (let i = 0, ly = y + u * 0.1; ly < y + h - u * 0.05; i++, ly += u * 0.055) {
      c.fillRect(x + Math.round(u * 0.03), Math.round(ly), Math.round((w - u * 0.06) * (0.45 + ((i * 37) % 11) / 20)), Math.max(2, Math.round(u * 0.02)));
    }
  };
  win(0.05, 0.06, 0.58, 0.62, "#4cc2ff");
  win(0.38, 0.3, 0.57, 0.62, "#ffb000");
  c.fillStyle = "#000000";
  c.fillRect(0, H - bar, W, bar);
}

/** Образцы для превью и кнопки «Показать пример»: обычное, важное и ещё два от того же отправителя. */
const POP_DEMO = [
  { appId: "demo.chat", app: "Мессенджер", title: "Анна", body: "Перезвони, как освободишься — это про завтрашнюю поездку" },
  { appId: "demo.cal", app: "Календарь", title: "Срочно: созвон через 5 минут", body: "Переговорная 2, ссылка в приглашении" },
  { appId: "demo.chat", app: "Мессенджер", title: "Анна", body: "Ты где?" },
  { appId: "demo.chat", app: "Мессенджер", title: "Анна", body: "Набери, как сможешь" },
];
/** Пример уведомления (кнопка «Показать пример на плате»). */
export const popupSample = (now = Date.now()) => ({ id: `test-${now}`, ...POP_DEMO[0], time: now, recv: now });

/** Превью правил: по кругу обычное уведомление, важное и три подряд от одного отправителя. Очередь настоящая (Popups),
 *  поэтому в превью видно, как работают время показа, очередь, группировка, важные и тихие часы. real — последние
 *  настоящие уведомления (POPUP_DEMOS): тогда по кругу они, по одному. */
function popTimeline(now, r, real) {
  const D = r.secs * 1000, GAP = 1500, t1 = 600 + D + GAP, t2 = t1 + 2 * D + GAP, demo = real ?? POP_DEMO;
  const ev = real ? real.map((_, i) => [600 + i * (D + GAP), i]) : [[600, 0], [t1, 1], [t2, 0], [t2 + 600, 2], [t2 + 1200, 3]];
  const sim = new Popups(), rr = { ...r, quiet: "" };
  for (const [t, i] of ev) sim.push(demo[i], rr, t);
  const L = sim.idleAt(ev[ev.length - 1][0]) + GAP, t = now % L, base = now - t;
  const pops = new Popups();
  for (const [at, i] of ev) if (at <= t) pops.push({ ...demo[i], time: base + at }, r, base + at);
  return { pops, wake: (ev.find(([at]) => at > t)?.[0] ?? L) - t };
}

// ---------- цвет и тон экрана ----------
// Настройки цвета и тона — свои у каждого экрана: «screen» (трансляция экрана) и каждый скин каждой сцены
// («clock.big», «clock.sun», «media.vinyl» …): у скинов разные цвета и заливки, и подобрать их под панель нужно по-разному.
// Применяются к кадру перед отправкой на плату. Хранятся в store: espd.tone.<экран>. У скина, для которого своих
// настроек ещё нет, — настройки всего источника (espd.tone.<источник>: так хранилось до разделения по скинам).

/** Тоновая кривая под панель: 0 остаётся чёрным, остальное — от lift до 255 по степени curve/100 (меньше 100 — светлее
 *  тёмные и средние). Тёмная половина диапазона может сливаться — её поднимают над «мёртвой
 *  зоной». 0 и 255 не меняются, поэтому чистые цвета (каналы 0 или 255) остаются как есть. Таблица на 256 значений. */
export function toneLut(lift = 0, curve = 100) {
  const lut = new Uint8Array(256), g = Math.max(0.1, curve / 100);
  for (let v = 1; v < 256; v++) lut[v] = Math.round(lift + (255 - lift) * (v / 255) ** g);
  return lut;
}

/** Параметры: схема для формы на странице и проверки значений. Умолчания ничего не меняют. */
export const TONE_PARAMS = [
  { key: "lift", label: "Подъём тёмных", min: 0, max: 192, step: 1, def: 0, unit: "", title: "Тёмные тона поднимаются над зоной, где панель их не различает; чёрный остаётся чёрным" },
  { key: "curve", label: "Кривая", min: 30, max: 200, step: 5, def: 100, unit: "%", title: "100 — как есть; меньше — светлее тёмные и средние тона, больше — темнее" },
  { key: "contrast", label: "Контраст", min: 50, max: 200, step: 5, def: 100, unit: "%", title: "Растяжение вокруг середины; больше 100 — темнее тени и светлее светлое" },
  { key: "sat", label: "Насыщенность", min: 0, max: 250, step: 5, def: 100, unit: "%", title: "0 — чёрно-белое, больше 100 — ярче цвета" },
  { key: "r", label: "Красный", min: 50, max: 100, step: 1, def: 100, unit: "%", title: "Уровень канала: баланс белого, если панель отдаёт в цвет" },
  { key: "g", label: "Зелёный", min: 50, max: 100, step: 1, def: 100, unit: "%", title: "Уровень канала: баланс белого" },
  { key: "b", label: "Синий", min: 50, max: 100, step: 1, def: 100, unit: "%", title: "Уровень канала: баланс белого" },
];
const TONE_DEF = { on: true, ...Object.fromEntries(TONE_PARAMS.map((d) => [d.key, d.def])) };
export const toneKey = (id) => `espd.tone.${id}`;
/** Экран для цвета и тона: «screen» или «источник.скин». */
export const toneId = (src, skin) => (src === "screen" || !skin ? src : `${src}.${skin}`);

/** Настройки {on, lift, curve, contrast, sat, r, g, b}: допустимые значения из o, остальное — из base. */
export function normTone(o, base = TONE_DEF) {
  o = o && typeof o === "object" ? o : {};
  const t = { on: typeof o.on === "boolean" ? o.on : base.on ?? true };
  for (const d of TONE_PARAMS) t[d.key] = Number.isFinite(o[d.key]) ? Math.min(d.max, Math.max(d.min, Math.round(o[d.key]))) : base[d.key] ?? d.def;
  return t;
}

/** Настройки экрана id («screen» или «источник.скин») из store; у скина без своих — настройки источника; нет или
 *  испорчены — умолчания (без обработки). */
export function readTone(store, id) {
  const raw = (k) => { try { return JSON.parse(store.get(toneKey(k)) || "null"); } catch { return null; } };
  return normTone(raw(id) ?? (id.includes(".") ? raw(id.split(".")[0]) : null));
}

/** Сохранить настройки экрана id (только допустимые значения). */
export function writeTone(store, id, t) { const v = normTone(t); store.set(toneKey(id), JSON.stringify(v)); return v; }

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
    { app: "Мессенджер", title: "Анна", body: "Срочно перезвони, как освободишься — это про завтрашнюю поездку", time: back(now, 60000), recv: back(now, 1000) },
    { app: "Почта", title: "Тема письма", body: "Первые строки письма, которое пришло на компьютер", time: back(now, 600000), recv: 0 },
    { app: "Календарь", title: "Встреча через 15 минут", body: "Переговорная 2", time: back(now, 3600000), recv: 0 },
    { app: "Почта", title: "Счёт за интернет", body: "", time: back(now, 7200000), recv: 0 }] }),
};

// ---------- источники ----------
// later — источник появится позже (карточка во вкладке «Источник» неактивна). state(now, data) — состояние для скинов:
// data — то, что страница передала в Scene.feed (у часов данных нет). sample(now) — образец для миниатюр скинов.
// live — данные приходят от start_web.py (/api/events): странице нужен EventSource. overlay — не экран, а вид и правила
// уведомлений поверх других источников («Динамические уведомления»): на плату сам не выходит.

export const SOURCES = [
  { id: "clock", name: "Часы", skins: CLOCK_SKINS, state: (now) => clockPart(now) },
  { id: "notify", name: "Уведомления", skins: NOTIFY_SKINS, state: notifyState, sample: SAMPLES.notify, live: true },
  { id: POPUP_ID, name: "Динамические уведомления", skins: POPUP_SKINS, overlay: true },
  { id: "sensors", name: "Сенсоры ПК", later: true },
  { id: "media", name: "Сейчас играет", skins: MEDIA_SKINS, state: mediaState, sample: SAMPLES.media, live: true },
  { id: "weather", name: "Погода", later: true },
];

const COLOR_RE = /^#[0-9a-f]{6}$/i;

/** Значение параметра из файла/хранилища, если оно допустимо по схеме d; иначе undefined. */
function validParam(d, v) {
  if (d.compat && typeof v !== "object" && Object.hasOwn(d.compat, String(v))) v = d.compat[String(v)];  // прежний вид значения
  if (d.type === "bool") return typeof v === "boolean" ? v : undefined;
  if (d.type === "range") return Number.isFinite(v) ? Math.min(d.max, Math.max(d.min, Math.round(v))) : undefined;
  if (d.type === "select") return d.options.some(([o]) => o === v) ? v : undefined;
  if (d.type === "color") return v === "" || (typeof v === "string" && COLOR_RE.test(v)) ? v : undefined;
  if (d.type === "text") return typeof v === "string" ? v.slice(0, 500) : undefined;
  return undefined;
}

// Уведомления поверх изображения (сцены или трансляции экрана) — источник «Динамические уведомления»: правила
// POPUP_RULES, скин style, тема theme ("" — как у сцены), фон превью bg. По умолчанию включены, полосой снизу.
const OVERLAY_DEF = { ...Object.fromEntries(POPUP_RULES.map((d) => [d.key, d.def])), style: "strip", theme: "", bg: "scene", demo: "real" };
export const OVERLAY_KEY = "espd.scene.overlay";
const LEGACY_STYLE = { bottom: "strip", top: "strip", full: "full" };  // было до «Динамических уведомлений»

/** Настройки показа поверх: допустимые значения из o, остальное — из base. */
function normOverlay(o, base = OVERLAY_DEF) {
  o = o && typeof o === "object" ? o : {};
  const out = {};
  for (const d of POPUP_RULES) { const v = validParam(d, o[d.key]); out[d.key] = v !== undefined ? v : base[d.key] ?? d.def; }
  const style = LEGACY_STYLE[o.style] ?? o.style;
  out.style = POPUP_SKINS.some((k) => k.id === style) ? style : base.style ?? OVERLAY_DEF.style;
  out.theme = o.theme === "" || THEMES[o.theme] ? o.theme : base.theme ?? "";
  out.bg = POPUP_BGS.some(([v]) => v === o.bg) ? o.bg : base.bg ?? OVERLAY_DEF.bg;
  out.demo = POPUP_DEMOS.some(([v]) => v === o.demo) ? o.demo : base.demo ?? OVERLAY_DEF.demo;
  return out;
}

/** Старый вид «полоса сверху/снизу» -> скин «Полоса» с параметром pos. force — перезаписать (импорт файла). */
function migrateStyle(store, style, force) {
  if (style !== "top" && style !== "bottom") return;
  const k = `espd.scene.${POPUP_ID}.strip`;
  let p = {};
  try { p = JSON.parse(store.get(k) || "{}") ?? {}; } catch {}
  if (typeof p !== "object") p = {};
  if (force || !("pos" in p)) store.set(k, JSON.stringify({ ...p, pos: style }));
}

/** Настройки показа поверх из store: общие для сцен и трансляции экрана. */
export function readOverlay(store) {
  let o = {};
  try { o = JSON.parse(store.get(OVERLAY_KEY) || "{}") ?? {}; } catch {}
  if (o?.style === "top" || o?.style === "bottom") {
    migrateStyle(store, o.style, false);
    const v = normOverlay(o);
    store.set(OVERLAY_KEY, JSON.stringify(v));
    return v;
  }
  return normOverlay(o);
}

/** Выбранная сцена: источник, скин (свой у каждого источника), тема и параметры. Всё запоминается в store ({get, set}
 *  поверх localStorage): espd.scene = {source, skins: {источник: скин}, theme}; старый вид {source, skin, theme} читается.
 *  Источник «Динамические уведомления» (overlay) выбирается только для правки: на плату он сам не выходит, его скин
 *  и тема — в espd.scene.overlay, а sceneSource остаётся последней настоящей сценой (фон превью). */
export class Scene {
  /** stream — сцена только для уведомлений поверх трансляции экрана: показывает их при любом выбранном источнике. */
  constructor(store, { stream = false } = {}) {
    this.store = store;
    this.stream = stream;
    let s = {};
    try { s = JSON.parse(store.get("espd.scene") || "{}") ?? {}; } catch {}
    this.sourceId = SOURCES.some((x) => x.id === s.source && !x.later && !x.overlay) ? s.source : "clock";
    this.sceneSource = this.sourceId;
    const saved = s.skins && typeof s.skins === "object" ? s.skins : { [s.source]: s.skin };
    this.skinIds = {};
    for (const src of SOURCES) if (!src.later && !src.overlay) this.skinIds[src.id] = src.skins.some((k) => k.id === saved[src.id]) ? saved[src.id] : src.skins[0].id;
    this.themeId = THEMES[s.theme] ? s.theme : "night";
    this.mem = {};
    this.bgMem = {};
    this.data = {};  // живые данные источников: scene.feed(id, data)
    this.pops = new Popups();  // уведомления поверх изображения: очередь и что показано сейчас
  }

  /** Настройки показа поверх (правила, скин, тема). Читаются из store каждый раз — общие у сцены и трансляции. */
  get overlay() { return readOverlay(this.store); }

  /** Изменить настройки показа поверх (допустимые значения из o; остальное как было). */
  setOverlay(o) {
    if (o && typeof o === "object") migrateStyle(this.store, o.style, true);
    const v = normOverlay(o, this.overlay);
    this.store.set(OVERLAY_KEY, JSON.stringify(v));
    if (!v.on) this.pops.clear();
    return v;
  }

  /** Тема всплывающих уведомлений: своя или как у сцены. */
  get popTheme() { return THEMES[this.overlay.theme] ?? this.theme; }
  get popSkin() { return POPUP_SKINS.find((k) => k.id === this.overlay.style); }

  /** Здесь показывать уведомления поверх: включено и разрешено для сцен (кроме источника «Уведомления» — он показывает
   *  их сам) или для трансляции экрана. */
  _popHere(o) { return o.on && (this.stream ? o.stream : o.scenes && this.sourceId !== "notify"); }

  /** Пришло свежее разрешённое уведомление n: в очередь показа поверх изображения. test — пример с кнопки: без правил.
   *  true — будет показано. */
  popup(n, now = Date.now(), test = false) {
    const o = this.overlay;
    if (!test && !this._popHere(o)) return false;
    return this.pops.push(n, o, now, test);
  }

  /** Что сейчас поверх изображения (Popups.view) или null. */
  popping(now = Date.now(), o = this.overlay) {
    const v = this.pops.view(now, o);
    return v && (v.test || this._popHere(o)) ? v : null;
  }

  /** Через сколько мс уведомление поверх изменится (кадр выезда, полоска, конец); null — ничего не показано. */
  popNext(now = Date.now()) {
    const o = this.overlay;
    return this.popping(now, o) ? this.pops.next(now, o) : null;
  }

  /** Уведомление поверх стоит на месте (выезд закончился) и закрывает не весь экран: его области на плату — сразу RAW565.
   *  JPEG на мелком тексте карточки «звенит», а досылка RAW565 после него — только через ~1 с, когда на уведомление уже
   *  смотрят. Кадры выезда — движение, им JPEG можно. */
  popSettled(now = Date.now()) {
    const v = this.popping(now);
    return !!v && v.k >= 1 && !this.popSkin.cover;
  }

  /** Уведомление поверх уже нарисованного W×H (кадр трансляции экрана). Возвращает popNext. */
  drawPopup(c, W, H, now = Date.now()) {
    const o = this.overlay, v = this.popping(now, o);
    if (!v) return null;
    this._drawPop(c, W, H, v, o);
    return this.pops.next(now, o);
  }

  _drawPop(c, W, H, v, o, skin = this.popSkin) {
    c.save();
    c.textBaseline = "alphabetic";
    c.textAlign = "left";
    skin.draw(c, v, this.params(skin, POPUP_ID), this.popTheme, W, H);
    c.restore();
  }

  get source() { return SOURCES.find((x) => x.id === this.sourceId); }
  get skinId() { return this.source.overlay ? this.overlay.style : this.skinIds[this.sourceId]; }
  set skinId(id) { if (this.source.overlay) this.setOverlay({ style: id }); else this.skinIds[this.sourceId] = id; }
  get skin() { return this.source.skins.find((k) => k.id === this.skinId); }
  get theme() { return THEMES[this.themeId]; }
  /** Экран для цвета и тона: выбранный скин (readTone). У «Динамических уведомлений» своего нет — см. sceneToneId. */
  get toneId() { return toneId(this.sourceId, this.skinId); }
  /** Экран для цвета и тона последней настоящей сцены (на плате или фон превью уведомлений). */
  get sceneToneId() { return toneId(this.sceneSource, this.skinIds[this.sceneSource]); }

  _save() { this.store.set("espd.scene", JSON.stringify({ source: this.sceneSource, skins: this.skinIds, theme: this.themeId })); }
  _key(skin, src = this.sourceId) { return `espd.scene.${src}.${skin.id}`; }

  /** Сохранённые пользователем значения (только допустимые); цвет "" — из темы. src — источник скина. */
  saved(skin = this.skin, src = this.sourceId) {
    let raw = {};
    try { raw = JSON.parse(this.store.get(this._key(skin, src)) || "{}"); } catch {}
    const out = {};
    for (const d of skin.params) { const v = validParam(d, raw?.[d.key]); if (v !== undefined) out[d.key] = v; }
    return out;
  }

  /** Параметры для отрисовки: умолчания + сохранённое, пустые цвета — из темы (у уведомлений поверх — из их темы). */
  params(skin = this.skin, src = this.sourceId) {
    const s = this.saved(skin, src), th = src === POPUP_ID ? this.popTheme : this.theme, p = {};
    for (const d of skin.params) {
      const v = d.key in s ? s[d.key] : d.def;
      p[d.key] = d.type === "color" ? v || th[d.theme] : v;
    }
    return p;
  }

  setSource(id) {
    const src = SOURCES.find((x) => x.id === id);
    if (!src || src.later || src.id === this.sourceId) return;
    this.sourceId = src.id; this.mem = {};
    if (!src.overlay) { this.sceneSource = src.id; this._save(); }
  }
  setSkin(id) {
    if (!this.source.skins.some((k) => k.id === id)) return;
    this.skinId = id; this.mem = {};
    if (!this.source.overlay) this._save();
  }
  /** Тема; у «Динамических уведомлений» "" — как у сцены. */
  setTheme(id) {
    if (this.source.overlay) { if (id === "" || THEMES[id]) this.setOverlay({ theme: id }); return; }
    if (THEMES[id]) { this.themeId = id; this._save(); }
  }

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
    const o = this.overlay;
    return { espdisp: "scene", version: 1, source: this.sourceId, skin: this.skinId, theme: this.source.overlay ? o.theme : this.themeId,
      params: this.saved(), overlay: { ...o } };
  }

  /** Загрузить настройки из файла; источник может смениться. */
  importObj(o) {
    if (o?.espdisp !== "scene") throw new Error("это не файл сцены espdisp");
    const src = SOURCES.find((x) => x.id === o.source && !x.later);
    if (!src) throw new Error(`источник «${o.source}» не поддерживается`);
    const skin = src.skins.find((k) => k.id === o.skin);
    if (!skin) throw new Error(`скин «${o.skin}» не найден`);
    if (o.overlay && typeof o.overlay === "object") this.setOverlay(o.overlay);
    this.sourceId = src.id; this.mem = {};
    if (src.overlay) this.setOverlay({ style: skin.id, theme: o.theme ?? "" });
    else {
      this.sceneSource = src.id; this.skinIds[src.id] = skin.id;
      if (THEMES[o.theme]) this.themeId = o.theme;
      this._save();
    }
    const p = {};
    for (const d of skin.params) { const v = validParam(d, o.params?.[d.key]); if (v !== undefined) p[d.key] = v; }
    this.store.set(this._key(skin), JSON.stringify(p));
  }

  /** Нарисовать сцену W×H на момент now (мс). Возвращает, через сколько мс картинка изменится.
   *  demo — образец данных источника (миниатюры скинов), а не живые данные. Пока есть свежее уведомление (popup),
   *  оно поверх сцены скином «Динамических уведомлений». У самих «Динамических уведомлений» — превью: сцена
   *  или рабочий стол и уведомления по кругу (demo — неподвижный образец). */
  draw(c, W, H, now = Date.now(), skin = this.skin, mem = this.mem, demo = false) {
    if (this.source.overlay) return this._popPreview(c, W, H, now, skin, demo);
    const o = this.overlay, v = !demo && skin === this.skin ? this.popping(now, o) : null;
    let next;
    if (v && this.popSkin.cover) { this._drawPop(c, W, H, v, o); next = 60000; }  // под карточкой на весь экран сцену не рисуем
    else {
      next = this._paint(c, W, H, now, this.source, skin, this.params(skin), mem, demo);
      if (v) this._drawPop(c, W, H, v, o);
    }
    return v ? Math.min(next, this.pops.next(now, o)) : next;
  }

  /** Последние настоящие уведомления для превью (POPUP_DEMOS «real»): самое свежее от каждого приложения, не больше трёх,
   *  новые первыми; null — их нет или выбраны образцы. items уже отфильтрованы страницей по белому списку. */
  popReal(o = this.overlay) {
    if (o.demo !== "real") return null;
    const items = this.data.notify?.items ?? [], out = [], seen = new Set();
    for (let i = items.length - 1; i >= 0 && out.length < 3; i--) {
      const k = noteKey(items[i]);
      if (!seen.has(k)) { seen.add(k); out.push(items[i]); }
    }
    return out.length ? out : null;
  }

  _popPreview(c, W, H, now, skin, still) {
    const o = this.overlay, real = this.popReal(o), tl = still ? null : popTimeline(now, o, real);
    const v = still ? { n: privacyOf(real?.[0] ?? POP_DEMO[0], o.privacy, now), count: 1, more: 0, hot: false, test: false, k: 1, left: 0.65, progress: o.progress, now }
      : tl.pops.view(now, o);
    if (!(v && skin.cover)) {
      if (o.bg === "screen") { c.save(); drawDesk(c, W, H); c.restore(); }
      else {
        const src = SOURCES.find((x) => x.id === this.sceneSource), sk = src.skins.find((k) => k.id === this.skinIds[src.id]);
        this._paint(c, W, H, now, src, sk, this.params(sk, src.id), this.bgMem, true);
      }
    }
    if (v) this._drawPop(c, W, H, v, o, skin);
    const next = 1000 - (now % 1000) + 15;  // фон — часы: раз в секунду
    return still ? next : Math.max(15, Math.min(next, tl.wake, tl.pops.next(now, o) ?? Infinity));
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

// Области, ушедшие JPEG, на плате не точные: JPEG «звенит» у краёв, плата отбрасывает младшие биты при переводе
// в RGB565 — в плоских заливках у цифр и рамок пятна. Их плитки помечаются временем отправки и после затишья
// досылаются RAW565. at — по числу на плитку tile×tile (строками, ceil(W / tile) в строке): 0 — на плате точные пиксели.

/** Пометить плитки, которых касается область r, значением t (время отправки JPEG; 0 — точные пиксели). */
export function markTiles(at, W, r, t, tile = 16) {
  const cols = Math.ceil(W / tile), x1 = Math.ceil((r.x + r.w) / tile), y1 = Math.ceil((r.y + r.h) / tile);
  for (let ty = Math.floor(r.y / tile); ty < y1; ty++) for (let tx = Math.floor(r.x / tile); tx < x1; tx++) at[ty * cols + tx] = t;
}

/** Область r (по плиткам tile) — куски не больше maxPx пикселей (одна плитка — всегда): полосы по высоте, слишком
 *  широкая — ещё и по ширине. Для RAW565 областей крупнее одного FRAME. */
export function rawParts(r, maxPx, tile = 16) {
  const maxT = Math.max(1, Math.floor(maxPx / (tile * tile)));
  const cw = Math.min(r.w, Math.min(maxT, Math.ceil(r.w / tile)) * tile);
  const ch = Math.max(tile, Math.floor(maxT / Math.ceil(cw / tile)) * tile);
  const out = [];
  for (let y = r.y; y < r.y + r.h; y += ch) for (let x = r.x; x < r.x + r.w; x += cw)
    out.push({ x, y, w: Math.min(cw, r.x + r.w - x), h: Math.min(ch, r.y + r.h - y) });
  return out;
}

/** Прямоугольники {x, y, w, h} для досылки RAW565: плитки, ушедшие JPEG не позже until; в каждом не больше maxPx
 *  пикселей (одна плитка — всегда). Полоса плиток в строке, вниз — пока следующая строка той же ширины целиком ждёт. */
export function lossyRects(at, W, H, until, maxPx, tile = 16) {
  const cols = Math.ceil(W / tile), rows = Math.ceil(H / tile), maxT = Math.max(1, Math.floor(maxPx / (tile * tile)));
  const taken = new Uint8Array(cols * rows), ready = (tx, ty) => !taken[ty * cols + tx] && at[ty * cols + tx] > 0 && at[ty * cols + tx] <= until;
  const out = [];
  for (let ty = 0; ty < rows; ty++) for (let tx = 0; tx < cols; tx++) {
    if (!ready(tx, ty)) continue;
    let w = 1, h = 1;
    while (tx + w < cols && w < maxT && ready(tx + w, ty)) w++;
    while (ty + h < rows && (h + 1) * w <= maxT) {
      let all = true;
      for (let i = 0; i < w && all; i++) all = ready(tx + i, ty + h);
      if (!all) break;
      h++;
    }
    for (let j = 0; j < h; j++) taken.fill(1, (ty + j) * cols + tx, (ty + j) * cols + tx + w);
    const x = tx * tile, y = ty * tile;
    out.push({ x, y, w: Math.min(W, (tx + w) * tile) - x, h: Math.min(H, (ty + h) * tile) - y });
  }
  return out;
}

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

// Пороги дизеринга: плитка 32×32 шума с синим спектром (void-and-cluster), значение — порог в долях 1/255 шага уровня RGB565.
// Байер 4×4 на панели давал полосы и сетку; G и B читают плитку со сдвигом (13, 7) и (23, 19), чтобы каналы не
// переключались вместе. Та же плитка и сдвиги — в lib/JPEGDEC платы (dither_tables.h), поэтому RAW565 и JPEG сходятся.
const DITHER_T = new Uint8Array([66,199,125,222,49,142,86,236,204,102,170,124,195,136,154,248,120,198,85,134,65,234,113,47,192,1,180,70,186,56,5,235,41,176,10,80,108,25,183,40,125,4,77,254,63,19,75,211,50,26,241,6,176,33,162,131,229,86,119,38,249,127,207,140,223,104,148,187,229,158,216,68,151,187,215,34,159,203,102,175,130,163,109,219,148,92,211,72,28,156,218,168,19,97,75,164,18,74,242,31,62,123,10,101,244,51,137,89,113,230,45,12,236,63,193,79,47,250,9,181,238,104,50,143,231,196,33,118,203,50,127,205,94,251,167,194,82,17,174,240,7,168,140,217,94,31,145,18,184,126,99,139,60,202,9,78,111,58,179,247,97,172,153,5,182,54,37,131,226,108,206,70,126,52,83,180,119,202,242,111,221,65,205,22,169,120,253,181,212,152,3,138,38,220,81,231,110,147,219,22,161,45,142,29,224,190,248,21,71,160,52,87,163,36,151,244,44,90,136,22,41,88,236,68,191,19,119,33,70,200,90,117,65,235,197,94,155,107,39,137,227,2,128,208,15,230,115,76,185,213,62,156,223,125,175,109,159,252,140,175,240,11,165,247,184,2,77,173,17,59,208,164,99,191,254,44,178,96,194,4,146,30,235,106,193,53,14,218,41,61,92,212,48,132,78,42,148,103,133,251,202,120,240,80,32,62,109,147,73,135,58,239,124,93,173,7,77,245,146,83,130,185,1,155,105,191,227,17,198,223,51,32,73,150,13,183,133,223,167,26,236,204,35,155,216,48,200,123,166,34,103,205,243,114,220,73,29,168,115,95,64,124,161,184,98,226,47,110,200,7,85,186,120,13,171,106,81,22,251,66,138,225,178,18,71,36,143,238,203,56,253,152,212,26,244,6,210,127,171,234,58,154,246,51,98,224,67,243,189,160,101,217,11,89,53,155,188,96,174,14,89,134,20,43,173,83,108,144,65,36,86,20,100,216,30,136,209,151,42,132,0,56,142,38,194,240,109,213,8,226,57,117,158,218,77,228,133,191,52,222,199,159,252,195,147,119,71,170,8,82,179,112,202,233,172,116,79,147,40,124,84,136,197,246,40,172,199,100,10,238,31,121,96,12,131,74,41,179,237,93,195,253,29,227,91,71,27,213,183,20,166,255,49,160,24,75,107,4,61,122,166,74,150,179,243,48,187,226,2,211,53,23,117,139,55,157,14,133,249,100,59,234,72,201,180,98,235,128,190,232,144,248,45,209,90,16,68,167,113,90,152,126,105,162,223,72,215,107,193,166,44,152,5,137,115,28,142,6,207,46,153,28,85,177,25,131,186,224,143,212,21,239,64,194,245,37,185,11,172,35,81,206,118,227,188,209,91,230,215,118,70,169,95,204,57,217,110,231,54,107,33,82,129,44,174,17,85,59,130,92,248,144,230,60,21,88,69,39,164,57,84,182,247,16,228,118,138,12,153,73,0,165,249,190,158,216,101,143,203,229,156,198,49,112,3,132,246,173,149,112,250,20,159,31,104,145,66,37,254,192,96,241,199,121,91,58,8,75,255,34,121,7,104,27,78,205,163,187,102,32,221,9,196,128,237,201,47,221,188,159,79,27,169,43,135,23,208,141,228,114,186,162,67,213,178,239,149,225,42,69,214,141,54,180,97,60,148,115,80,129,3,99,210,123,66,219,183,79,239,35,176,52,24,95,234,40,135,59,99,23,126,93,13,242,82,134,231,25,189,11,214,165,243,54,178,237,146,14,110,55,157,98,129,217,146,196,127,81,170,16,197,244,176,154,192,112,164,39,207,74,101,251,64,35,111,140,19,46,91,163,249,193,4,204,68,15,238,57,3,207,250,114,145,72,49,211,30,63,220,2,122,171,30,141,177,92,206,229,83,195,222,128,38,86,122,225,170,87,116,182,102,151,28,88,219,5,121,87,254,149,184,87,241,53,228,116,196,15,153,61,171,113,6,61,175,232,27,141,45,252,156,34,232,63,177,43,161,192,233,139,12,106,46,135,197,158,8,50,80,242,42,132,26,252,145,214,105,150,62,189,105,18,206,78,138,214,122,237,67,103,39,182,76,201,232,24,67,97,210,169,220,123,181,218,96,188,76,32,201,9,245,76,215,130,55,190,10,94,24,200,137,21,168,222,55,157,116,174,246,129,23,144,60,100,1,69,165,46,224,134,89,181,114,162,36,177,233,108,167,247,51,154,84,250,125,95,29,210,15,84,43,189,88,253,32,161,198,245,117,16,157,56,233,25,48,225,93,1,69,150,37,209,106,185,13,208,64,149,241,103,139,221,160,111]);

/** Область r кадра RGBA (ширина W) в RGB565 big-endian — ESPD_ENC_RAW565.
 *  dither (по умолчанию) — дизеринг шумом с синим спектром по абсолютным x, y кадра (стыки кусков и областей совпадают):
 *  плавный градиент не рассыпается на полосы RGB565 (R, B — 32 уровня, G — 64), а даёт мелкое зерно. Чистые цвета (0 и 255
 *  в канале) не меняются. Уровень = floor(v·n/255 + порог): плата получает ровно его, ничего не отбрасывая. */
export function rgb565(px, W, r, dither = true) {
  const out = new Uint8Array(r.w * r.h * 2);
  let o = 0;
  for (let y = r.y; y < r.y + r.h; y++) {
    const rr = (y & 31) << 5, rg = ((y + 7) & 31) << 5, rb = ((y + 19) & 31) << 5;
    for (let i = (y * W + r.x) * 4, e = i + r.w * 4, x = r.x; i < e; i += 4, x++) {
      let v;
      if (dither) {
        const tr = DITHER_T[rr | (x & 31)], tg = DITHER_T[rg | ((x + 13) & 31)], tb = DITHER_T[rb | ((x + 23) & 31)];
        v = ((((px[i] * 31 + tr) / 255) | 0) << 11) | ((((px[i + 1] * 63 + tg) / 255) | 0) << 5) | (((px[i + 2] * 31 + tb) / 255) | 0);
      } else {
        v = ((px[i] & 0xf8) << 8) | ((px[i + 1] & 0xfc) << 3) | (px[i + 2] >> 3);
      }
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
