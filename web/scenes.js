// Сцены: страница сама рисует картинку (часы и др.) и шлёт на плату только изменившиеся области.
// Источник даёт состояние, скин его рисует. Тема — общие цвета всех скинов, параметры скина — по схеме params:
// по ней страница строит форму настроек. Устройство и план — docs/scenes.md.
// Модуль без DOM: рисует в переданный 2D-контекст, сравнение и RGB565 — над массивами (тесты — web/tests/scenes.test.mjs,
// скины часов — web/tests/skins-clock.test.mjs).
// Живые данные (музыка, уведомления) приходят со страницы через Scene.feed; обработка обложки и фильтр уведомлений — чистые функции.

const SANS = 'system-ui, "Segoe UI", -apple-system, sans-serif';
const MONO = 'ui-monospace, Consolas, "Cascadia Mono", "Courier New", monospace';

// Тёмный фон — основа: на светлых заливках видна засветка («Бумага» — для любителей).
// dim — погашенные элементы и дорожки, card — подложки (карточки flip, колбы nixie), danger — важное (значок, рамка «Важные»).
// Все цвета — точные уровни RGB565 (exact565): плоские заливки не дизерятся и на плате ровно такие же.
export const THEMES = {
  night: { name: "Ночь", bg: "#000000", fg: "#ffffff", muted: "#a5aeb5", dim: "#212029", card: "#181821", accent: "#ffae00", accent2: "#4ac3ff", danger: "#ff3c39", font: SANS },
  amber: { name: "Янтарь", bg: "#000000", fg: "#ffae00", muted: "#a56d00", dim: "#291c00", card: "#181000", accent: "#ffd37b", accent2: "#ff6900", danger: "#ff3000", font: SANS },
  term: { name: "Терминал", bg: "#000000", fg: "#39ff6b", muted: "#219e42", dim: "#082410", card: "#001808", accent: "#b5ffce", accent2: "#31cbff", danger: "#ff4142", font: MONO },
  contrast: { name: "Контраст", bg: "#000000", fg: "#ffffff", muted: "#ffff00", dim: "#313431", card: "#212021", accent: "#ffff00", accent2: "#00ffff", danger: "#ff0000", font: SANS },
  paper: { name: "Бумага", bg: "#efefe7", fg: "#101010", muted: "#6b6563", dim: "#d6d3c6", card: "#e7dfce", accent: "#bd3829", accent2: "#215da5", danger: "#ce0018", font: SANS },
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
 *  Уравнение восхода (как у NOAA), точность — пара минут. Полярный день или ночь — {polar: "day" | "night", noon}.
 *  noonElev — высота солнца в полдень, градусы. */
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
  const toMs = (j) => Math.round((j + 2451545 - 2440587.5) * DAY), noon = toMs(jt), noonElev = 90 - Math.abs(lat - dec / RAD);
  if (cosW < -1) return { polar: "day", noon, noonElev };
  if (cosW > 1) return { polar: "night", noon, noonElev };
  const w = Math.acos(cosW) / RAD / 360;
  return { rise: toMs(jt - w), noon, set: toMs(jt + w), noonElev };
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
// draw(c, t, p, th, W, H, mem): t — состояние источника (clockPart: now — мс эпохи, d, H, M, S, ms), p — параметры
// (цвета уже из темы, если свои не заданы), mem — память скина между кадрами. Анимация считается по времени (t.now),
// а не по номеру кадра. Ответ draw — контракт движения (docs/scenes.md, «Движение — событие»):
//   undefined — как раньше, по period(p); число — перерисовать через столько мс;
//   { next, motion: { until, fps, rect, kind }, sharp, key } — срок в покое; идущее движение (до until, мс эпохи;
//   rect — [x, y, w, h] экрана, null — весь экран; kind — "anim" или "transition"); области с мелким текстом (sharp) —
//   им без потерь; key — последний кадр перехода, плата должна получить его точно. Ответ собирает reply().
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

// ---------- живые сцены: общие помощники ----------
// Для любых источников: сглаживания, переходы значений, «хронопалитра», векторные цифры «Нить», сцена 240×240 в любом
// экране, подписи не мельче 18 px и ответ скина по контракту движения. Правила — docs/scenes.md, «Правила оформления».

const TAU = Math.PI * 2;
const SERIF = 'Georgia, "Times New Roman", serif';
const clamp = (v, a = 0, b = 1) => Math.max(a, Math.min(b, v));
const lerp = (a, b, k) => a + (b - a) * k;

// Сглаживания: доля k 0..1 -> 0..1 (за пределами 0..1 — края). Back и spring перелетают за 1 и возвращаются.
const easeOutCubic = (k) => 1 - (1 - clamp(k)) ** 3;
const easeInOutCubic = (k) => { k = clamp(k); return k < 0.5 ? 4 * k ** 3 : 1 - (2 - 2 * k) ** 3 / 2; };
const easeOutBack = (k) => { k = clamp(k) - 1; return 1 + 2.70158 * k ** 3 + 1.70158 * k ** 2; };
/** Затухающая пружина: перелёт ~10 % и пара колебаний; к k = 1 — на месте. */
const spring = (k) => (k <= 0 ? 0 : k >= 1 ? 1 : 1 - Math.exp(-7 * k) * Math.cos(9 * k));
/** Падение с отскоками. */
function easeOutBounce(k) {
  k = clamp(k);
  const n = 7.5625, d = 2.75;
  if (k < 1 / d) return n * k * k;
  if (k < 2 / d) return n * (k -= 1.5 / d) * k + 0.75;
  if (k < 2.5 / d) return n * (k -= 2.25 / d) * k + 0.9375;
  return n * (k -= 2.625 / d) * k + 0.984375;
}

/** Детерминированный «случай» 0..1 от целого: звёзды, окна, частицы не прыгают между кадрами. */
function hash01(n) {
  let x = Math.imul((n | 0) ^ 0x9e3779b9, 0x85ebca6b);
  x ^= x >>> 13; x = Math.imul(x, 0xc2b2ae35); x ^= x >>> 16;
  return (x >>> 0) / 4294967296;
}

/** Переход значения v под ключом key в mem: при смене запоминает прежнее (p) и момент (t0, мс эпохи).
 *  Первый кадр — без перехода (t0 = −∞); часы пошли назад — переход забывается. */
function track(mem, key, v, now) {
  const m = (mem[key] ??= { v, p: v, t0: -Infinity });
  if (m.t0 > now) m.t0 = -Infinity;
  if (m.v !== v) { m.p = m.v; m.v = v; m.t0 = now; }
  return m;
}
/** Доля 0..1 перехода m длительностью dur мс после задержки delay. */
const prog = (m, now, dur, delay = 0) => clamp((now - m.t0 - delay) / dur);
/** Переход m ещё идёт или ждёт задержки — движение для reply ({from, until, rect}), иначе null. */
const moving = (m, now, dur, delay, rect, extra) => (m.t0 + delay + dur > now ? { from: m.t0 + delay, until: m.t0 + delay + dur, rect, ...extra } : null);

// ---------- цвет: свечения, затухания и небо ----------
// На IPS-панели ST7789 приглушённые цвета, свечение и переходы видны как есть; плавные переходы в RGB565
// сглаживает дизеринг при отправке (rgb565). Акценты всё равно лучше насыщенные: на 1,3" издали читается цвет, а не оттенок.

const hex = (a) => `#${a.map((v) => Math.round(clamp(v, 0, 255)).toString(16).padStart(2, "0")).join("")}`;
/** Тот же оттенок на полной яркости: один канал 255. */
const vivid = (h) => { const x = rgb(h), m = Math.max(...x, 1); return hex(x.map((v) => (v * 255) / m)); };
// Плата выводит 555 (CAPS_555 в espd.js): у зелёного тоже 5 бит. Тогда точные цвета, RAW565 и дизер обложек — на сетке
// 555, а RAW565 — без дизера (каждый пиксель — ближайший уровень). Ставит страница по CAPS платы
let board555 = false;
export function setBoard555(on) { board555 = !!on; }
export const isBoard555 = () => board555;

/** Ближайший точный цвет RGB565 (R и B — (l << 3) | (l >> 2), G — (l << 2) | (l >> 4)): плоская заливка таким цветом
 *  не дизерится — на плате ровно она, плитки не «шумят» и не уходят зря. Для заливок; градиенты и свечение — как есть. */
function exact565(h) {
  const [r, g, b] = rgb(h), q = (v, bits) => {
    const l = Math.round((v * ((1 << bits) - 1)) / 255);
    return bits === 5 ? (l << 3) | (l >> 2) : (l << 2) | (l >> 4);
  };
  return hex([q(r, 5), q(g, board555 ? 5 : 6), q(b, 5)]);
}

/** Градиент: kind — "Linear" | "Radial" | "Conic", args — как у createXGradient, stops — [[доля, цвет]].
 *  Контекст без градиентов (заглушки в тестах) получает последний цвет. */
function grad(c, kind, args, stops) {
  const make = c[`create${kind}Gradient`];
  if (typeof make !== "function") return stops[stops.length - 1][1];
  const g = make.apply(c, args);
  for (const [o, col] of stops) g.addColorStop(clamp(o), col);
  return g;
}
const dash = (c, seg) => c.setLineDash?.(seg);

// ---------- «хронопалитра»: акцент следует за небом ----------

const HOME = { lat: 55.75, lon: 37.62 };  // без координат — Москва, как у COORDS по умолчанию

/** Солнце в момент ms в точке co ({lat, lon}; null — Москва): e — «высота» −1..1 (0 — горизонт, 1 — полдень,
 *  −1 — середина ночи), f — доля светового дня (ночью и в полярный день null), s — sunTimes. */
export function solar(ms, co = null) {
  const { lat, lon } = co || HOME, s = sunTimes(ms, lat, lon);
  if (s.polar) return { e: s.polar === "day" ? 0.6 : -0.6, f: null, s };
  if (ms >= s.rise && ms <= s.set) { const f = (ms - s.rise) / (s.set - s.rise); return { e: Math.sin(Math.PI * f), f, s }; }
  const a = ms > s.set ? s.set : sunTimes(ms - DAY, lat, lon).set ?? s.set - DAY;
  const b = ms > s.set ? sunTimes(ms + DAY, lat, lon).rise ?? s.rise + DAY : s.rise;
  return { e: -Math.sin(Math.PI * clamp((ms - a) / (b - a))), f: null, s };
}

const SKY_KEYS = [  // высота солнца, акцент, парный акцент
  [-1, "#5a4bff", "#00d8ff"],    // ночь — индиго
  [-0.3, "#8c4bff", "#00d8ff"],  // поздние сумерки — фиолет
  [-0.1, "#ff3d8e", "#8c5cff"],  // синий час — роза
  [0, "#ff5a1e", "#ff3d8e"],     // восход и закат — киноварь
  [0.22, "#ff9000", "#ff4a4a"],  // золотой час
  [0.5, "#ffb000", "#00ccff"],   // день — золото, парный — небо
  [1, "#ffb000", "#00ccff"],
];
const chronoMemo = new Map();

/** «Хронопалитра»: акцент по высоте солнца — индиго ночью, роза в сумерки, золото днём. co — {lat, lon} или null
 *  (Москва). {acc, acc2, night: 0..1 — насколько темно, e — высота солнца}. Цвета насыщенные (один канал 255);
 *  пересчёт раз в 20 с. Приборные сцены (ВЛИ, лампы, радар) держат свой физический цвет. */
export function chrono(ms, co = null) {
  const key = `${Math.floor(ms / 20000)}|${co ? `${co.lat},${co.lon}` : ""}`;
  let v = chronoMemo.get(key);
  if (v) return v;
  const { e } = solar(ms, co);
  let i = 0;
  while (i < SKY_KEYS.length - 2 && e > SKY_KEYS[i + 1][0]) i++;
  const [e0, a0, b0] = SKY_KEYS[i], [e1, a1, b1] = SKY_KEYS[i + 1], k = clamp((e - e0) / (e1 - e0));
  v = { e, acc: exact565(vivid(mix(a0, a1, k))), acc2: exact565(vivid(mix(b0, b1, k))), night: clamp(-e / 0.3) };
  if (chronoMemo.size > 64) chronoMemo.clear();
  chronoMemo.set(key, v);
  return v;
}

/** Параметр «Цвета»: по небу (хронопалитра) или тема и свои цвета скина. */
const PALETTE = { key: "palette", type: "select", label: "Цвета", options: [["sky", "по небу (хронопалитра)"], ["theme", "тема и свои"]], def: "sky" };

/** Цвета живой сцены: ink — главный (цифры: свой или темы), acc и acc2 — акценты. «По небу» — акценты из хронопалитры
 *  (координаты — p.coords, если есть), иначе — p.accent, p.accent2 и тема. Все — точные цвета RGB565. */
function tones(p, th, now) {
  const ink = exact565(p.color || th.fg);
  if (p.palette === "sky") { const s = chrono(now, parseCoords(p.coords)); return { ink, acc: s.acc, acc2: s.acc2, night: s.night }; }
  return { ink, acc: exact565(p.accent || th.accent), acc2: exact565(p.accent2 || th.accent2), night: 0 };
}
/** Страница под нагрузкой просит меньше движения (p.$motion = "reduced"): без вечного движения, не чаще 15 кадров/с. */
const reduced = (p) => p.$motion === "reduced";

// ---------- сцена, подписи, даты ----------

/** Сцена в квадрате size×size по центру экрана W×H: масштаб, сдвиг и обрезка по квадрату ставятся в контекст, дальше
 *  рисуется в координатах квадрата. box(x, y, w, h) — тот же прямоугольник в пикселях экрана (целые, в пределах экрана): для motion.rect и sharp. */
function stage(c, W, H, size = 240) {
  const s = Math.min(W, H) / size, ox = (W - size * s) / 2, oy = (H - size * s) / 2;
  c.translate(ox, oy);
  c.scale(s, s);
  c.beginPath(); c.rect(0, 0, size, size); c.clip();
  const box = (x, y, w, h) => {
    const x0 = clamp(Math.floor(ox + x * s), 0, W - 1), y0 = clamp(Math.floor(oy + y * s), 0, H - 1);
    const x1 = clamp(Math.ceil(ox + (x + w) * s), x0 + 1, W), y1 = clamp(Math.ceil(oy + (y + h) * s), y0 + 1, H);
    return [x0, y0, x1 - x0, y1 - y0];
  };
  return { s, box };
}

/** Подпись, (x, y) — базовая линия: первый из вариантов texts (от длинного к короткому), что влезает в maxW кеглем px;
 *  не влез ни один — последний, кегль меньше, но не ниже min (на 261 ppi мельче 18 px не читается), дальше — многоточие.
 *  Возвращает ширину. */
function label(c, th, texts, x, y, px, color, { weight = 600, fam = th.font, align = "center", maxW = 220, min = 18, italic = false } = {}) {
  const set = (q) => { c.font = `${italic ? "italic " : ""}${weight} ${Math.max(6, Math.round(q))}px ${fam}`; };
  const list = (Array.isArray(texts) ? texts : [texts]).map((s) => clean(s)).filter(Boolean);
  if (!list.length) return 0;
  set(px);
  let s = list.find((v) => c.measureText(v).width <= maxW);
  if (s === undefined) {
    s = list[list.length - 1];
    set(Math.max(Math.min(min, px), Math.floor(px * maxW / c.measureText(s).width)));
    s = ellipsize(c, s, maxW);
  }
  c.fillStyle = color; c.textAlign = align;
  c.fillText(s, x, y);
  return c.measureText(s).width;
}

const WD = ["воскресенье", "понедельник", "вторник", "среда", "четверг", "пятница", "суббота"];
const WD2 = ["вс", "пн", "вт", "ср", "чт", "пт", "сб"];
const MON = ["января", "февраля", "марта", "апреля", "мая", "июня", "июля", "августа", "сентября", "октября", "ноября", "декабря"];
const MON3 = ["янв", "фев", "мар", "апр", "мая", "июн", "июл", "авг", "сен", "окт", "ноя", "дек"];
/** Дата вариантами от длинного к короткому — для label. */
const dateLines = (d) => [`${WD[d.getDay()]}, ${d.getDate()} ${MON[d.getMonth()]}`, `${WD2[d.getDay()]}, ${d.getDate()} ${MON[d.getMonth()]}`,
  `${d.getDate()} ${MON[d.getMonth()]}`, `${d.getDate()} ${MON3[d.getMonth()]}`];

// ---------- ответ скина: контракт движения ----------
// Движение — событие (смена минуты, переворот цифры: 0,4–1,2 с), в покое не меняется почти ничего. Движущееся — в одной
// компактной рамке на весь переход, мелкий текст — вне её и в sharp. Вечное движение (until = Infinity) — только там,
// где оно и есть смысл скина (Рой, Прилив), и небольшое: до ~25 % экрана, не чаще 30 кадров/с.

const toSec = (now) => 1000 - (now % 1000) + 10;    // чуть позже границы секунды
const toMin = (now) => 60000 - (now % 60000) + 10;  // … и минуты
const unionBox = (a, b) => {
  if (!a || !b) return null;
  const x = Math.min(a[0], b[0]), y = Math.min(a[1], b[1]);
  return [x, y, Math.max(a[0] + a[2], b[0] + b[2]) - x, Math.max(a[1] + a[3], b[1] + b[3]) - y];
};

/** Ответ draw: next — мс до следующей смены в покое; moves — движения {from?, until, rect, fps?, kind?} (мс эпохи,
 *  until = Infinity — без конца; rect — [x, y, w, h] экрана, null — весь экран). Идущие сейчас и те, что начнутся до их
 *  конца (разряды с задержкой), — один переход: одна рамка с первого кадра, до конца перехода она не сжимается.
 *  Ждущие позже — будят раньше (next). Конец перехода — key: true (последний кадр: плате — точно). sharp — области
 *  с мелким текстом: им — без потерь. slow — p.$motion «reduced»: не чаще 15 кадров/с. */
function reply(mem, now, next, moves = [], { sharp = null, slow = false } = {}) {
  const live = moves.filter((m) => m && m.until > now), on = new Set(live.filter((m) => (m.from ?? -Infinity) <= now));
  let until = Math.max(0, ...[...on].map((m) => m.until));
  for (let grew = on.size > 0; grew;) {
    grew = false;
    for (const m of live) if (!on.has(m) && m.from < until) { on.add(m); until = Math.max(until, m.until); grew = true; }
  }
  for (const m of live) if (!on.has(m)) next = Math.min(next, m.from - now);
  const out = {};
  if (on.size) {
    let rect, fps = 0, kind = "anim";
    for (const m of on) {
      rect = rect === undefined ? m.rect ?? null : unionBox(rect, m.rect ?? null);
      fps = Math.max(fps, m.fps ?? 30);
      if (m.kind === "transition") kind = "transition";
    }
    const loop = until === Infinity;
    if (!loop && mem._moving && mem._rect !== undefined) rect = unionBox(mem._rect, rect);  // рамка перехода не сжимается
    if (mem._kind === "transition" && kind !== "transition") out.key = true;  // переход кончился, а фоновое движение идёт
    mem._rect = rect; mem._kind = kind; mem._moving = true;
    out.motion = { until: loop ? Infinity : Math.ceil(until), fps: slow ? Math.min(fps, 15) : fps, rect, kind };
    if (!loop) next = Math.min(next, until - now);
  } else if (mem._moving) { mem._moving = false; mem._rect = undefined; mem._kind = undefined; out.key = true; }
  out.next = Math.max(1, Math.ceil(next));
  const sh = sharp?.filter(Boolean);
  if (sh?.length) out.sharp = sh;
  return out;
}

// ---------- «Нить»: однолинейные векторные цифры ----------
// Цифра — одна линия из NIT_N точек, равномерно по длине: их можно морфить точка в точку, рассыпать на частицы,
// рисовать трубкой, проволокой или точками. Знак — NIT_W × 1 высоты, точки — [x, y] в долях высоты.

const NIT_W = 0.6, NIT_N = 72;
const NIT = (() => {
  const arc = (cx, cy, rx, ry, a0, a1, n = 24) =>
    Array.from({ length: n + 1 }, (_, i) => { const a = (a0 + ((a1 - a0) * i) / n) * RAD; return [cx + rx * Math.cos(a), cy + ry * Math.sin(a)]; });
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
  raw[9] = raw[6].map(([x, y]) => [NIT_W - x, 1 - y]).reverse();
  const resample = (pts) => {
    const L = [0];
    for (let i = 1; i < pts.length; i++) L.push(L[i - 1] + Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]));
    const tot = L[L.length - 1], out = [];
    for (let i = 0, j = 0; i < NIT_N; i++) {
      const s = (tot * i) / (NIT_N - 1);
      while (j < pts.length - 2 && L[j + 1] < s) j++;
      const k = (s - L[j]) / (L[j + 1] - L[j] || 1);
      out.push([lerp(pts[j][0], pts[j + 1][0], k), lerp(pts[j][1], pts[j + 1][1], k)]);
    }
    return out;
  };
  return Object.fromEntries(Object.entries(raw).map(([d, pts]) => [d, resample(pts)]));
})();
/** Цифра между a и b (точки «Нити»), k 0..1 (пружина может выйти за 1). */
const nitMorph = (a, b, k) => a.map((q, i) => [lerp(q[0], b[i][0], k), lerp(q[1], b[i][1], k)]);
/** Путь цифры pts от (x, y) высотой h; sx — сжатие по ширине. */
function nitPath(c, pts, x, y, h, sx = 1) {
  c.beginPath();
  pts.forEach(([px, py], i) => (i ? c.lineTo(x + px * h * sx, y + py * h) : c.moveTo(x + px * h * sx, y + py * h)));
}
/** Цифра линией толщиной lw, концы скруглены. */
function nitStroke(c, pts, x, y, h, lw, color, sx = 1) {
  nitPath(c, pts, x, y, h, sx);
  c.lineWidth = lw; c.strokeStyle = color; c.lineCap = "round"; c.lineJoin = "round"; c.stroke();
}

// ---------- сегменты и точки поштучно ----------

/** Путь одного сегмента s («a»…«g») цифры в (x, y, w, h), толщина t: шестигранники, концы сходятся в углах. */
function segPath(c, s, x, y, w, h, t) {
  const L = x + t / 2, R = x + w - t / 2, T = y + t / 2, M = y + h / 2, B = y + h - t / 2, g = Math.max(0.8, t * 0.14), q = t / 2;
  const hz = (x1, x2, yy) => { c.moveTo(x1, yy); c.lineTo(x1 + q, yy - q); c.lineTo(x2 - q, yy - q); c.lineTo(x2, yy); c.lineTo(x2 - q, yy + q); c.lineTo(x1 + q, yy + q); c.closePath(); };
  const vt = (xx, y1, y2) => { c.moveTo(xx, y1); c.lineTo(xx + q, y1 + q); c.lineTo(xx + q, y2 - q); c.lineTo(xx, y2); c.lineTo(xx - q, y2 - q); c.lineTo(xx - q, y1 + q); c.closePath(); };
  c.beginPath();
  ({ a: () => hz(L + g, R - g, T), g: () => hz(L + g, R - g, M), d: () => hz(L + g, R - g, B), f: () => vt(L, T + g, M - g),
    b: () => vt(R, T + g, M - g), e: () => vt(L, M + g, B - g), c: () => vt(R, M + g, B - g) })[s]();
}

/** Горящие клетки [col, row] строки цифр матрицей 5×7 (DOTS) от (col0, row0); шаг знака — 6 колонок. */
function dotCells(str, col0 = 0, row0 = 0) {
  const out = [];
  [...str].forEach((ch, n) => DOTS[ch].split(" ").forEach((row, j) => [...row].forEach((v, i) => { if (v === "1") out.push([col0 + n * 6 + i, row0 + j]); })));
  return out;
}

/** Время словами, как его говорят: [[текст, роль]] — роль "h" (час), "m" (минуты), "s" (служебное). 12-часовое. */
export function timeWords(h, m) {
  const NOM = ["", "час", "два", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять", "десять", "одиннадцать", "двенадцать"];
  const GEN = ["", "первого", "второго", "третьего", "четвёртого", "пятого", "шестого", "седьмого", "восьмого", "девятого", "десятого", "одиннадцатого", "двенадцатого"];
  const N = ["", "одна", "две", "три", "четыре", "пять", "шесть", "семь", "восемь", "девять", "десять", "одиннадцать", "двенадцать", "тринадцать",
    "четырнадцать", "пятнадцать", "шестнадцать", "семнадцать", "восемнадцать", "девятнадцать"];
  const BEZ = ["", "минуты", "двух", "трёх", "четырёх", "пяти", "шести", "семи", "восьми", "девяти", "десяти", "одиннадцати", "двенадцати", "тринадцати",
    "четырнадцати", "пятнадцати", "шестнадцати", "семнадцати", "восемнадцати", "девятнадцати", "двадцати"];
  if (m === 0 && h === 0) return [["полночь", "h"]];
  if (m === 0 && h === 12) return [["полдень", "h"]];
  const h12 = h % 12 || 12, nx = (h12 % 12) + 1;
  if (m === 0) return [["ровно", "s"], [NOM[h12], "h"]];
  if (m === 15) return [["четверть", "m"], [GEN[nx], "h"]];
  if (m === 30) return [["половина", "m"], [GEN[nx], "h"]];
  if (m === 45) return [["без четверти", "m"], [NOM[nx], "h"]];
  if (m >= 40) return [[`без ${BEZ[60 - m]}`, "m"], [NOM[nx], "h"]];
  const num = m < 20 ? N[m] : (m < 30 ? "двадцать" : "тридцать") + (m % 10 ? ` ${N[m % 10]}` : "");
  const a = m % 10, noun = m > 10 && m < 15 ? "минут" : a === 1 ? "минута" : a >= 2 && a <= 4 ? "минуты" : "минут";
  return [[num, "m"], [noun, "s"], [GEN[nx], "h"]];
}

// Все скины рисуют в квадрате 240×240 (stage): экран платы — ST7789 240×240, ~261 ppi. Кегли: с одного взгляда
// (время) — от 48 px, второстепенное — от 32 px, детали — от 18 px.
const CLOCK_SKINS = [
  {
    // барабан: новая цифра выкатывается снизу с перелётом, перенос разряда бежит справа налево
    id: "big", name: "Барабан",
    params: [
      H24,
      { key: "seconds", type: "select", label: "Секунды", options: [["bar", "шкала из 60 рисок"], ["digits", "цифры"], ["no", "нет"]], def: "bar" },
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "blink", type: "bool", label: "Двоеточие вспыхивает каждую секунду", def: true },
      { key: "anim", type: "bool", label: "Новая цифра выкатывается", def: true },
      { key: "size", type: "range", label: "Размер цифр, %", min: 60, max: 100, def: 100 },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет цифр", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет даты и секунд (тема и свои)", theme: "accent" },
    ],
    period: (p) => (p.seconds !== "no" || p.blink ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, ms = t.ms, P = tones(p, th, now), moves = [], sharp = [];
      if (p.date) { label(c, th, dateLines(t.d), 120, 40, 20, P.acc); sharp.push(box(6, 20, 228, 28)); }
      font(c, 100, th, 800);
      const cw = cell(c) * 0.94, px = Math.min(110, 226 / (cw / 100 * 4 + 0.22)) * p.size / 100;
      font(c, px, th, 800);
      const cellW = cw * px / 100, colon = 0.22 * px, cap = c.measureText("0").actualBoundingBoxAscent;
      const cy = 120 + (p.date ? 6 : 0) - (p.seconds !== "no" ? 8 : 0), base = Math.round(cy + cap / 2), x0 = (240 - cellW * 4 - colon) / 2;
      const xs = [x0, x0 + cellW, x0 + 2 * cellW + colon, x0 + 3 * cellW + colon], s = P2(hour(t.H, p.h24)) + P2(t.M), roll = px * 0.9;
      c.textAlign = "center"; c.fillStyle = P.ink;
      for (let i = 0; i < 4; i++) {
        const m = track(mem, `d${i}`, s[i], now), delay = (3 - i) * 90, k = prog(m, now, 640, delay), cx = xs[i] + cellW / 2;
        if (!p.anim || k >= 1 || m.p === m.v) { c.fillText(m.v, cx, base); continue; }
        moves.push(moving(m, now, 640, delay, box(xs[i] - 3, base - cap - 6, cellW + 6, cap + 12)));
        c.save();
        c.beginPath(); c.rect(xs[i] - 3, base - cap - 3, cellW + 6, cap + 6); c.clip();  // окно барабана — ровно по цифре
        c.fillText(m.p, cx, base - roll * easeInOutCubic(k * 1.25));
        c.fillText(m.v, cx, base + roll * (1 - easeOutBack(k)));
        c.restore();
      }
      // двоеточие: вспышка в начале секунды и затухание за полсекунды
      const flash = p.blink && !reduced(p), f = flash && ms < 500 ? Math.exp(-ms / 240) : 0, ccx = x0 + 2 * cellW + colon / 2, r = px * 0.06 * (1 + 0.15 * f);
      c.fillStyle = f ? mix(P.acc, "#ffffff", f * 0.75) : P.acc;
      for (const fy of [0.28, 0.72]) { c.beginPath(); c.arc(ccx, base - cap * fy, r, 0, TAU); c.fill(); }
      if (flash) moves.push({ from: now - ms, until: now - ms + 500, rect: box(ccx - px * 0.1, base - cap - 4, px * 0.2, cap + 8) });
      if (p.seconds === "bar") {  // прошедшие — риски, будущие — точки, текущая — выше и цветом цифр
        const ty = 216;
        for (let i = 0; i < 60; i++) {
          const x = 30 + i * 3;
          if (i === t.S) { c.fillStyle = P.ink; c.fillRect(x, ty - 16, 2, 16); continue; }
          c.fillStyle = P.acc;
          if (i < t.S) c.fillRect(x, ty - 7, 2, 7);
          else { const hh = i % 5 ? 2 : 4; c.fillRect(x, ty - hh, 2, hh); }
        }
      } else if (p.seconds === "digits") {
        label(c, th, `:${P2(t.S)}`, 120, 222, 32, P.acc, { weight: 700, min: 32 });
        sharp.push(box(76, 194, 88, 34));
      }
      return reply(mem, now, p.seconds !== "no" || p.blink ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // вакуумно-люминесцентный индикатор: сегмент загорается со вспышкой, гаснет с послесвечением люминофора
    id: "seg", name: "ВЛИ",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Секунды", def: true },
      { key: "date", type: "bool", label: "Число, месяц и день недели", def: true },
      { key: "off", type: "bool", label: "Погашенные сегменты пунктиром", def: true },
      { key: "slant", type: "bool", label: "Наклон", def: true },
      { key: "mesh", type: "bool", label: "Сетка катода", def: true },
      { key: "tint", type: "select", label: "Свечение", options: [["vfd", "бирюзовый люминофор"], ["theme", "свой цвет"]], def: "vfd" },
      { key: "color", type: "color", label: "Свой цвет свечения", theme: "accent" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      // прибор светится сам: стекло всегда тёмное, при любой теме
      const { box } = stage(c, W, H), now = t.now, ms = t.ms, moves = [], sharp = [], BG = "#000000";
      c.fillStyle = BG; c.fillRect(0, 0, 240, 240);
      const ON = exact565(p.tint === "theme" ? p.color : "#00ffd0"), FLASH = mix(ON, "#ffffff", 0.85), GLOW = rgba(ON, 0.75);
      const row = p.seconds || p.date, top = row ? 30 : 72;
      const ghost = () => { if (!p.off) return; dash(c, [1, 3]); c.lineWidth = 1; c.strokeStyle = ON; c.stroke(); dash(c, []); };
      const lit = (col, blur) => { c.shadowColor = GLOW; c.shadowBlur = blur; c.fillStyle = col; c.fill(); c.shadowBlur = 0; };
      // цифра посегментно: у каждого сегмента свой момент включения или выключения; движение — пока что-то вспыхивает или гаснет
      const digit = (key, ch, x, y, w, h, thick, blur) => {
        const on = SEG[ch] ?? "", st = (mem[key] ??= {});
        let last = -Infinity;
        for (const sg of "abcdefg") {
          const want = on.includes(sg), o = (st[sg] ??= { on: want, t0: -Infinity });
          if (o.t0 > now) o.t0 = -Infinity;
          if (o.on !== want) { o.on = want; o.t0 = now; }
          last = Math.max(last, o.t0);
          const age = now - o.t0;
          let col = null;
          if (o.on) col = age < 60 ? FLASH : age < 260 ? mix(FLASH, ON, (age - 60) / 200) : ON;
          else if (age < 400) { const v = Math.exp(-age / 140); if (v > 0.07) col = mix(BG, ON, v * 0.85); }
          segPath(c, sg, x, y, w, h, thick);
          if (col) lit(col, blur); else ghost();
        }
        return last + 400 > now ? { from: last, until: last + 400, rect: box(x - 12, y - 6, w + 24, h + 12) } : null;
      };
      c.save();
      if (p.slant) c.transform(1, 0, -0.07, 1, 0.07 * 120, 0);
      const X = [3, 57, 128, 182];
      [...P2(hour(t.H, p.h24)) + P2(t.M)].forEach((ch, i) => moves.push(digit(`m${i}`, ch, X[i], top, 45, 96, 11, 10)));
      // двоеточие: с секундами горит полсекунды и гаснет с послесвечением
      const glow = p.seconds && !reduced(p), cv = !p.seconds || ms < 500 ? 1 : glow ? Math.exp(-(ms - 500) / 140) : 0;
      for (const cy of [top + 30, top + 66]) {
        c.beginPath(); c.moveTo(115, cy - 6); c.lineTo(121, cy); c.lineTo(115, cy + 6); c.lineTo(109, cy); c.closePath();
        if (cv > 0.07) lit(cv >= 1 ? ON : mix(BG, ON, cv), 8); else ghost();
      }
      if (glow) moves.push({ from: now - ms + 500, until: now - ms + 900, rect: box(98, top + 18, 32, 60) });
      // нижний ряд: число.месяц и секунды (одно из двух — по центру)
      if (row) {
        const both = p.seconds && p.date, dx = both ? 14 : 63, sx = both ? 170 : 93;
        if (p.date) {
          const dd = P2(t.d.getDate()), mo = P2(t.d.getMonth() + 1);
          [dd[0], dd[1], mo[0], mo[1]].forEach((ch, i) => moves.push(digit(`d${i}`, ch, dx + [0, 27, 64, 91][i], 148, 22, 42, 5.5, 6)));
          c.fillStyle = ON; c.beginPath(); c.arc(dx + 57, 187, 2.6, 0, TAU); c.fill();
        }
        if (p.seconds) [...P2(t.S)].forEach((ch, i) => moves.push(digit(`s${i}`, ch, sx + i * 30, 148, 24, 42, 5.5, 6)));
      }
      c.restore();
      // сетка катода и нити накала поверх свечения
      if (p.mesh) {
        const y0 = top - 4, y1 = row ? 196 : top + 100;
        c.fillStyle = rgba(BG, 0.34);
        for (let y = y0; y < y1; y += 3) c.fillRect(0, y, 240, 1);
        for (let x = 0; x < 240; x += 3) c.fillRect(x, y0, 1, y1 - y0);
        c.fillStyle = rgba(BG, 0.75);
        for (const y of [top + 25, top + 71, ...(row ? [171] : [])]) c.fillRect(4, y, 232, 1);
      }
      // день недели: сегодняшний горит, остальные — точки
      if (p.date) {
        const today = (t.d.getDay() + 6) % 7;
        ["пн", "вт", "ср", "чт", "пт", "сб", "вс"].forEach((n, i) => {
          const x = 22 + i * 32.6;
          if (i === today) { c.shadowColor = GLOW; c.shadowBlur = 8; label(c, th, n, x, 226, 18, ON, { weight: 700, maxW: 30 }); c.shadowBlur = 0; }
          else { c.fillStyle = ON; c.fillRect(Math.round(x) - 1, 219, 2, 2); }
        });
        sharp.push(box(4, 206, 232, 26));
      }
      return reply(mem, now, p.seconds ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // секундная — шагом (или плавно со шлейфом), риски вспыхивают за ней; 24-часовой подциферблат с дугой дня
    id: "analog", name: "Хронограф",
    params: [
      { key: "seconds", type: "bool", label: "Секундная стрелка", def: true },
      { key: "sweep", type: "bool", label: "Плавный ход со шлейфом (движение без остановки)", def: false },
      { key: "minutes", type: "bool", label: "Минутные метки", def: true },
      { key: "date", type: "bool", label: "Число и день недели", def: true },
      { key: "sub24", type: "bool", label: "24-часовой подциферблат с дугой дня", def: true },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет стрелок и меток", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет секундной (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет светомассы и подциферблата (тема и свои)", theme: "accent2" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, ms = t.ms, P = tones(p, th, now), moves = [], sharp = [], BG = th.bg;
      const cx = 120, cy = 120, ang = (turn) => turn * TAU - Math.PI / 2, at = (a, r) => [cx + Math.cos(a) * r, cy + Math.sin(a) * r];
      const sweep = p.seconds && p.sweep && !reduced(p), sec = !p.seconds ? 0 : sweep ? t.S + ms / 1000 : t.S;
      const secNow = sec, min = t.M + (p.seconds ? secNow / 60 : 0), hr = (t.H % 12) + min / 60;
      if (p.sub24) {  // 24 часа: полночь внизу, день — дуга, сейчас — точка
        const sx = 120, sy = 172, sr = 19, sol = solar(now, parseCoords(p.coords));
        const a24 = (v) => { const q = new Date(v); return ((q.getHours() + q.getMinutes() / 60) / 24) * TAU + Math.PI / 2; };
        c.strokeStyle = P.acc2; c.lineWidth = 2.5; c.lineCap = "round";
        if (sol.s.rise) { c.beginPath(); c.arc(sx, sy, sr, a24(sol.s.rise), a24(sol.s.set)); c.stroke(); }
        else if (sol.s.polar === "day") { c.beginPath(); c.arc(sx, sy, sr, 0, TAU); c.stroke(); }
        c.fillStyle = P.acc2;
        for (let i = 0; i < 24; i++) { const a = (i / 24) * TAU; c.fillRect(Math.round(sx + Math.cos(a) * sr), Math.round(sy + Math.sin(a) * sr), 1, 1); }
        const a = a24(now);
        c.fillStyle = P.ink; c.beginPath(); c.arc(sx + Math.cos(a) * (sr - 6), sy + Math.sin(a) * (sr - 6), 2.5, 0, TAU); c.fill();
      }
      if (p.date) {  // окно числа на 3 часах, день недели на 12
        c.strokeStyle = P.acc2; c.lineWidth = 1.5;
        roundRect(c, 156, 107, 36, 27, 3); c.stroke();
        label(c, th, String(t.d.getDate()), 174, 128, 20, P.ink, { weight: 700, maxW: 32 });
        label(c, th, WD2[t.d.getDay()], 120, 74, 20, P.acc, { maxW: 40 });
        sharp.push(box(154, 105, 40, 31), box(98, 56, 44, 24));
      }
      const sa = ang(sec / 60);
      if (sweep) {  // шлейф секундной
        const span = 70 * RAD;
        c.fillStyle = grad(c, "Conic", [sa - span, cx, cy], [[0, rgba(P.acc, 0)], [span / TAU, rgba(P.acc, 0.32)], [span / TAU + 0.001, rgba(P.acc, 0)], [1, rgba(P.acc, 0)]]);
        c.beginPath(); c.moveTo(cx, cy); c.arc(cx, cy, 104, sa - span, sa); c.closePath(); c.fill();
      }
      for (let i = 0; i < 60; i++) {  // риски вспыхивают за секундной и остывают
        const a = ang(i / 60), behind = (secNow - i + 60) % 60, gl = p.seconds && behind < 8 ? Math.exp(-behind / 1.8) : 0;
        if (i % 5 === 0) {
          c.strokeStyle = gl > 0.05 ? vivid(mix(P.ink, P.acc, gl)) : P.ink; c.lineWidth = i ? 3 : 4; c.lineCap = "butt";
          c.beginPath(); c.moveTo(...at(a, 95)); c.lineTo(...at(a, 111)); c.stroke();
        } else if (p.minutes) {
          c.fillStyle = gl > 0.05 ? mix(P.acc, "#ffffff", gl * 0.6) : P.acc;
          const [x, y] = at(a, 106); c.beginPath(); c.arc(x, y, 1.1 + 1.6 * gl, 0, TAU); c.fill();
        }
      }
      const hand = (a, len, wd) => {  // стрелка-скелет со светомассой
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
      if (p.seconds) {
        c.strokeStyle = P.acc; c.lineWidth = 1.6; c.lineCap = "round";
        c.beginPath(); c.moveTo(...at(sa, -24)); c.lineTo(...at(sa, 102)); c.stroke();
        c.beginPath(); c.arc(...at(sa, -17), 4, 0, TAU); c.stroke();
      }
      c.fillStyle = p.seconds ? P.acc : P.ink; c.beginPath(); c.arc(cx, cy, 4.5, 0, TAU); c.fill();
      c.fillStyle = BG; c.beginPath(); c.arc(cx, cy, 1.6, 0, TAU); c.fill();
      // шаг секундной — обычная перерисовка раз в секунду (тонкая стрелка и пара рисок), плавный ход — движение без конца
      if (sweep) moves.push({ until: Infinity, rect: box(4, 4, 232, 232) });
      return reply(mem, now, p.seconds ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // настоящий перекид: верхний лепесток падает с затенением, нижний ложится и пружинит; разряды — справа налево
    id: "flip", name: "Перекидное табло",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Секунды маленькими карточками", def: true },
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "anim", type: "bool", label: "Переворот", def: true },
      PALETTE, COORDS,
      { key: "card", type: "color", label: "Цвет карточек (тема и свои)", theme: "card" },
      { key: "color", type: "color", label: "Цвет цифр (тема и свои) и даты", theme: "fg" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, moves = [], sharp = [], sky = p.palette === "sky";
      const CARD = sky ? chrono(now, parseCoords(p.coords)).acc : exact565(p.card), INK = exact565(sky ? th.bg : p.color);
      const hDate = p.date ? 34 : 0, hSec = p.seconds ? 56 : 0, y0 = Math.round((240 - 84 - hDate - hSec) / 2);
      const half = (x, y, w, h, ch, bottom, s, shade, px, blank) => {
        const hy = y + h / 2;
        c.save();
        c.beginPath(); c.rect(x - 1, bottom ? hy + 1 : y - 1, w + 2, h / 2); c.clip();
        c.translate(0, hy); c.scale(1, Math.max(0.001, s)); c.translate(0, -hy);
        c.fillStyle = shade ? mix(CARD, "#000000", shade) : CARD;
        roundRect(c, x, y, w, h, Math.max(3, w * 0.1)); c.fill();
        if (!blank) {
          font(c, px, th, 800); c.textAlign = "center";
          c.fillStyle = INK; c.fillText(ch, x + w / 2, hy + c.measureText("0").actualBoundingBoxAscent / 2);
        }
        c.restore();
      };
      const card = (key, ch, x, y, w, h, px, F, B, delay, still = false) => {
        const m = track(mem, key, ch, now), tau = now - m.t0 - delay;
        if (!p.anim || still || m.p === m.v || tau >= F + B) { half(x, y, w, h, m.v, 0, 1, 0, px); half(x, y, w, h, m.v, 1, 1, 0, px); return null; }
        if (tau < 0) { half(x, y, w, h, m.p, 0, 1, 0, px); half(x, y, w, h, m.p, 1, 1, 0, px); }
        else {
          half(x, y, w, h, m.v, 0, 1, 0, px);  // за падающим лепестком — уже новая верхушка
          if (tau < F) {
            const phi = Math.PI * (tau / F) ** 1.5;  // падает с ускорением
            half(x, y, w, h, m.p, 1, 1, 0.35 * Math.sin(phi), px);
            if (phi < Math.PI / 2) half(x, y, w, h, m.p, 0, Math.cos(phi), 0.65 * Math.sin(phi), px);
            else half(x, y, w, h, m.v, 1, -Math.cos(phi), 0.6 * Math.sin(phi), px);
          } else {
            const k = (tau - F) / B, s = 1 - 0.16 * Math.abs(Math.sin(k * TAU * 0.75)) * (1 - k);
            half(x, y, w, h, "", 1, 1, 0.7, px, true);
            half(x, y, w, h, m.v, 1, s, 0, px);
          }
        }
        return { from: m.t0 + delay, until: m.t0 + delay + F + B, rect: box(x - 2, y - 2, w + 4, h + 4) };
      };
      // разряды срываются справа налево; на смене минуты секунды встают на «00» сразу — переворачиваются только минуты
      // и успевают до следующей секунды (≤ 970 мс): у каждого перехода своя компактная рамка, между ними — точный кадр
      const s = P2(hour(t.H, p.h24)) + P2(t.M), X = [7, 62, 128, 183];
      for (let i = 0; i < 4; i++) moves.push(card(`c${i}`, s[i], X[i], y0, 50, 84, 66, 380, 260, (3 - i) * 110));
      c.fillStyle = p.color;
      for (const y of [y0 + 30, y0 + 54]) { c.beginPath(); c.arc(120, y, 3.5, 0, TAU); c.fill(); }
      if (p.date) { label(c, th, dateLines(t.d), 120, y0 + 84 + 26, 20, p.color); sharp.push(box(6, y0 + 88, 228, 28)); }
      if (p.seconds) {
        const ss = P2(t.S), ys = y0 + 84 + hDate + 10;
        moves.push(card("s0", ss[0], 89, ys, 30, 46, 36, 240, 160, 70, t.S === 0), card("s1", ss[1], 121, ys, 30, 46, 36, 240, 160, 0, t.S === 0));
      }
      return reply(mem, now, p.seconds ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // лампы ИН-14: проволочные цифры «Нить», стопка погашенных катодов, сетка анода; при смене катоды прокручиваются
    id: "nixie", name: "Газоразрядные лампы",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Неоновые точки вспыхивают каждую секунду", def: true },
      { key: "stack", type: "bool", label: "Видны погашенные катоды", def: true },
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "anim", type: "bool", label: "Прокрутка катодов при смене", def: true },
      { key: "tint", type: "select", label: "Свечение", options: [["neon", "неон"], ["theme", "свой цвет"]], def: "neon" },
      { key: "color", type: "color", label: "Свой цвет свечения", theme: "accent" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, ms = t.ms, moves = [], sharp = [], BG = "#000000";  // стекло ламп — тёмное при любой теме
      c.fillStyle = BG; c.fillRect(0, 0, 240, 240);
      const NEON = exact565(p.tint === "theme" ? p.color : "#ff6a00"), CORE = exact565(mix(NEON, "#ffffff", 0.72)), WIRE = exact565(mix(NEON, "#ffffff", 0.25));
      const GLASS = exact565(mix(BG, NEON, 0.3)), MESH = exact565(mix(BG, NEON, 0.13)), DEAD = exact565(mix(BG, NEON, 0.22));
      const s = P2(hour(t.H, p.h24)) + P2(t.M), X = [7, 61, 129, 183], ty = p.date ? 30 : 46, tw = 50, tH = 138, gh = 84, sx = 0.78, gy = ty + 30;
      for (let i = 0; i < 4; i++) {
        const x = X[i], gx = x + (tw - gh * NIT_W * sx) / 2;
        c.save();  // стекло, сетка анода, блик, ножки
        roundRect(c, x, ty, tw, tH, [25, 25, 7, 7]);
        c.strokeStyle = GLASS; c.lineWidth = 1.2; c.stroke();
        c.clip();
        c.strokeStyle = MESH; c.lineWidth = 1;
        for (let k = -tH; k < tw + tH; k += 6) {
          c.beginPath(); c.moveTo(x + k, ty + 14); c.lineTo(x + k + tH * 0.58, ty + tH - 10); c.stroke();
          c.beginPath(); c.moveTo(x + k, ty + tH - 10); c.lineTo(x + k + tH * 0.58, ty + 14); c.stroke();
        }
        c.restore();
        c.strokeStyle = mix(BG, WIRE, 0.4); c.lineWidth = 1.5; c.lineCap = "round";
        c.beginPath(); c.arc(x + 25, ty + 25, 19, Math.PI * 1.08, Math.PI * 1.38); c.stroke();
        c.fillStyle = GLASS;
        for (let q = 0; q < 4; q++) c.fillRect(x + 12 + q * 9, ty + tH + 2, 2, 7);
        // какой катод горит: при смене — прокрутка с мерцанием
        const m = track(mem, `n${i}`, s[i], now), delay = (3 - i) * 120, tau = now - m.t0 - delay;
        let dig = m.v, b = 1;
        if (p.anim && m.p !== m.v && tau < 520) {
          if (tau < 0) dig = m.p;
          else { const n = Math.floor(tau / 45); dig = String(Math.floor(hash01(n * 31 + i * 7 + m.t0) * 10)); b = 0.55 + 0.45 * hash01(n * 13 + i); }
          moves.push({ from: m.t0 + delay, until: m.t0 + delay + 520, rect: box(x - 6, ty - 6, tw + 12, tH + 18) });
        }
        if (p.stack) for (let k = 0; k <= 9; k++) if (String(k) !== dig) nitStroke(c, NIT[k], gx, gy, gh, 1, DEAD, sx);
        c.save();
        c.shadowColor = NEON; c.shadowBlur = 16 * b;
        nitStroke(c, NIT[dig], gx, gy, gh, 6, rgba(NEON, 0.5 * b), sx);
        c.shadowBlur = 6 * b;
        nitStroke(c, NIT[dig], gx, gy, gh, 2.8, b < 1 ? mix(BG, WIRE, b) : WIRE, sx);
        c.shadowBlur = 0;
        nitStroke(c, NIT[dig], gx, gy, gh, 1.2, CORE, sx);
        c.restore();
      }
      // неоновые точки ИН-3: вспышка в начале секунды
      const pulse = p.seconds && !reduced(p), pb = pulse ? (ms < 600 ? 0.3 + 0.7 * Math.exp(-ms / 380) : 0.3) : 0.65;
      for (const y of [ty + 50, ty + 90]) {
        c.strokeStyle = GLASS; c.lineWidth = 1; c.beginPath(); c.arc(120, y, 5.5, 0, TAU); c.stroke();
        c.save(); c.shadowColor = NEON; c.shadowBlur = 10 * pb;
        c.fillStyle = mix(BG, WIRE, pb); c.beginPath(); c.arc(120, y, 2.6, 0, TAU); c.fill(); c.restore();
      }
      if (pulse) moves.push({ from: now - ms, until: now - ms + 600, rect: box(110, ty + 40, 20, 60) });
      if (p.date) { const y = ty + tH + 38; label(c, th, dateLines(t.d), 120, y, 20, WIRE, { weight: 500 }); sharp.push(box(6, y - 20, 228, 26)); }
      return reply(mem, now, p.seconds ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // матрица 5×7, часы над минутами: при смене горящие точки перелетают дугой, лишние осыпаются, недостающие падают сверху
    id: "matrix", name: "Пересыпание",
    params: [
      H24,
      { key: "seconds", type: "select", label: "Секунды", options: [["digits", "мелкой матрицей"], ["no", "нет"]], def: "digits", compat: { row: "digits" } },
      { key: "date", type: "bool", label: "Число, месяц и день недели", def: true },
      { key: "off", type: "bool", label: "Погашенные точки", def: true },
      { key: "square", type: "bool", label: "Квадратные точки", def: false },
      { key: "anim", type: "bool", label: "Точки перелетают при смене", def: true },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет точек (тема и свои)", theme: "accent" },
      { key: "accent", type: "color", label: "Цвет даты и секунд (тема и свои)", theme: "fg" },
    ],
    period: (p) => (p.seconds !== "no" ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, moves = [], sharp = [], secs = p.seconds !== "no";
      const sky = p.palette === "sky" ? chrono(now, parseCoords(p.coords)) : null;
      const MAIN = sky ? sky.acc : exact565(p.color), DATE = sky ? sky.acc2 : exact565(p.accent), SEC = exact565(sky ? th.fg : p.accent);
      const group = (key, str, cols, rows, ox, oy, pitch, rad, col, dur, cells) => {
        const pos = (cr) => [ox + cr[0] * pitch + pitch / 2, oy + cr[1] * pitch + pitch / 2];
        let g = mem[key];
        if (!g || g.t0 > now || g.oy !== oy || g.ox !== ox) g = mem[key] = { str, ox, oy, lit: new Set(cells.map(String)), parts: [], stay: [], t0: -Infinity, span: 0 };
        if (g.str !== str) {  // разбор смены: какие точки летят, какие падают сверху, какие осыпаются
          const nu = new Set(cells.map(String)), oldOnly = [...g.lit].filter((k) => !nu.has(k)).map((k) => k.split(",").map(Number));
          const newOnly = cells.filter((cr) => !g.lit.has(String(cr))).sort((a, b) => a[0] - b[0]);
          g.stay = [...g.lit].filter((k) => nu.has(k)).map((k) => k.split(",").map(Number));
          g.parts = [];
          for (const n of newOnly) {
            let bi = -1, bd = Infinity;
            oldOnly.forEach((o, i) => { if (o) { const dd = Math.hypot(o[0] - n[0], (o[1] - n[1]) * 1.3); if (dd < bd) { bd = dd; bi = i; } } });
            if (bi >= 0) { g.parts.push({ type: "move", a: pos(oldOnly[bi]), b: pos(n), delay: oldOnly[bi][0] * 22 }); oldOnly[bi] = null; }
            else g.parts.push({ type: "drop", b: pos(n), h: 40 + 50 * hash01(n[0] * 17 + n[1]), delay: n[0] * 22 });
          }
          for (const o of oldOnly) if (o) g.parts.push({ type: "fall", a: pos(o), delay: o[0] * 15, vx: (hash01(o[0] * 7 + o[1]) - 0.5) * 0.05 });
          // срок и рамка движения: всё, что пролетят точки, падающие — до низа экрана
          let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity, span = 0;
          const add = (x, y) => { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); };
          for (const q of g.parts) {
            if (q.type === "move") { add(...q.a); add(...q.b); add(q.b[0], Math.min(q.a[1], q.b[1]) - 28); span = Math.max(span, q.delay + dur); }
            else if (q.type === "drop") { add(...q.b); add(q.b[0], q.b[1] - q.h); span = Math.max(span, q.delay + dur); }
            else { const ft = Math.sqrt(Math.max(0, 250 - q.a[1]) / 0.0009); add(...q.a); add(q.a[0] + q.vx * ft, 240); span = Math.max(span, q.delay + ft); }
          }
          g.span = span; g.rect = x0 < x1 + 1 ? box(x0 - rad - 2, y0 - rad - 2, x1 - x0 + 2 * rad + 4, y1 - y0 + 2 * rad + 4) : null;
          g.lit = nu; g.str = str; g.t0 = now;
        }
        c.fillStyle = col;
        if (p.off) for (let i = 0; i < cols; i++) for (let j = 0; j < rows; j++) { const [x, y] = pos([i, j]); c.fillRect(Math.round(x), Math.round(y), 1, 1); }
        const dot = (x, y) => {
          if (p.square) c.fillRect(x - rad, y - rad, 2 * rad, 2 * rad);
          else { c.beginPath(); c.arc(x, y, rad, 0, TAU); c.fill(); }
        };
        const tau = now - g.t0;
        if (!p.anim || tau >= g.span) { for (const k of g.lit) dot(...pos(k.split(",").map(Number))); return null; }
        for (const cr of g.stay) dot(...pos(cr));
        for (const q of g.parts) {
          const k = clamp((tau - q.delay) / dur);
          if (q.type === "move") {
            const e = easeInOutCubic(k), lift = Math.min(28, Math.hypot(q.b[0] - q.a[0], q.b[1] - q.a[1]) * 0.45);
            dot(lerp(q.a[0], q.b[0], e), lerp(q.a[1], q.b[1], e) - Math.sin(Math.PI * k) * lift);
          } else if (q.type === "drop") { if (k > 0) dot(q.b[0], q.b[1] - q.h * (1 - easeOutBounce(k))); }
          else { const tt = Math.max(0, tau - q.delay), y = q.a[1] + 0.0009 * tt * tt; if (y < 250) dot(q.a[0] + q.vx * tt, y); }
        }
        return { from: g.t0, until: g.t0 + g.span, rect: g.rect };
      };
      const hh = P2(hour(t.H, p.h24)), mm = P2(t.M), side = p.date || secs;
      moves.push(group("main", hh + mm, 11, 16, side ? 14 : 48, 16, 13, 5.3, MAIN, 650, [...dotCells(hh, 0, 0), ...dotCells(mm, 0, 9)]));
      if (p.date) {
        group("date", P2(t.d.getDate()), 11, 7, 175, 16, 5, 2.1, DATE, 380, dotCells(P2(t.d.getDate())));
        label(c, th, MON3[t.d.getMonth()], 202, 78, 18, DATE, { maxW: 60 });
        label(c, th, WD2[t.d.getDay()], 202, 102, 18, SEC, { maxW: 60 });
        sharp.push(box(170, 60, 66, 48));
      }
      if (secs) moves.push(group("sec", P2(t.S), 11, 7, 175, 189, 5, 2.1, SEC, 380, dotCells(P2(t.S))));
      return reply(mem, now, secs ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // небо по высоте солнца над силуэтом города: солнце по сезонной дуге, ночью — луна, звёзды и окна
    id: "sun", name: "Небосвод",
    params: [
      H24, COORDS,
      { key: "moon", type: "bool", label: "Луна в фазе", def: true },
      { key: "stars", type: "bool", label: "Звёзды и падающие звёзды", def: true },
      { key: "city", type: "bool", label: "Город с окнами", def: true },
      PALETTE,
      { key: "color", type: "color", label: "Цвет времени", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет восхода и заката (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет долготы дня (тема и свои)", theme: "accent2" },
    ],
    period: () => 1000,
    draw(c, t, p, th, W, H, mem) {
      const KEYS = [  // высота солнца, зенит, горизонт
        [-1, "#000000", "#04031a"], [-0.25, "#000000", "#0d0838"], [-0.08, "#05052a", "#6a1a6a"],
        [0, "#0d1660", "#ff5a2a"], [0.12, "#1438a0", "#ff9a3a"], [0.35, "#0a46c8", "#3aa8ff"], [1, "#0646d4", "#5cc0ff"],
      ];
      const { box } = stage(c, W, H), now = t.now, co = parseCoords(p.coords), sol = solar(now, co), e = sol.e, P = tones(p, th, now);
      const moves = [], sharp = [], HZ = 146, night = e < 0.05;
      let i = 0;
      while (i < KEYS.length - 2 && e > KEYS[i + 1][0]) i++;
      const k = clamp((e - KEYS[i][0]) / (KEYS[i + 1][0] - KEYS[i][0])), top = mix(KEYS[i][1], KEYS[i + 1][1], k), hor = mix(KEYS[i][2], KEYS[i + 1][2], k);
      c.fillStyle = grad(c, "Linear", [0, 0, 0, HZ], [[0, top], [0.6, mix(top, hor, 0.35)], [1, hor]]);
      c.fillRect(0, 0, 240, HZ);
      const star = p.stars ? clamp(-e / 0.15) : 0;
      if (star > 0) {  // звёзды; каждая третья мерцает — шагом раз в секунду, а не непрерывно
        for (let n = 0; n < 48; n++) {
          const x = Math.floor(hash01(n) * 240), y = Math.floor(hash01(n + 99) * (HZ - 30)), big = hash01(n + 7) > 0.85;
          const a = star * (n % 3 === 0 ? 0.55 + 0.45 * Math.sin(t.S * 1.7 + n) : 1);
          if (a < 0.15) continue;
          c.fillStyle = rgba(n % 5 === 0 ? "#ffe9b0" : "#d8e4ff", a);
          if (big) { c.fillRect(Math.max(0, x - 1), y, 3, 1); c.fillRect(x, Math.max(0, y - 1), 1, 3); } else c.fillRect(x, y, 1, 1);
        }
        // падающая звезда — событие: в половине 20-секундных окон, 0,7 с
        if (star > 0.6) for (const sl of [Math.floor(now / 20000), Math.floor(now / 20000) + 1]) {
          if (hash01(sl) >= 0.5) continue;
          const t0 = sl * 20000 + Math.floor(hash01(sl + 7) * 12000), sx = 30 + hash01(sl + 1) * 140, sy = 10 + hash01(sl + 5) * 50;
          moves.push({ from: t0, until: t0 + 700, rect: box(sx - 30, sy - 14, 106, 46) });
          const q = (now - t0) / 700;
          if (q < 0 || q >= 1) continue;
          const hx = sx + q * 70, hy = sy + q * 28;
          c.strokeStyle = grad(c, "Linear", [hx - 26, hy - 10, hx, hy], [[0, "rgba(255,255,255,0)"], [1, `rgba(255,255,255,${(1 - q).toFixed(3)})`]]);
          c.lineWidth = 1.2; c.beginPath(); c.moveTo(hx - 26, hy - 10); c.lineTo(hx, hy); c.stroke();
        }
      }
      if (sol.f != null) {  // солнце по дуге: высота в полдень — по сезону
        const elev = sol.s.noonElev * Math.sin(Math.PI * sol.f), x = 16 + sol.f * 208, y = HZ - 15 * Math.sqrt(Math.max(0, elev)) - 2;
        const core = mix("#ff7a2a", "#fff6d8", clamp(elev / 12));
        c.fillStyle = grad(c, "Radial", [x, y, 4, x, y, 40], [[0, rgba(core, 0.5)], [1, rgba(core, 0)]]);
        c.fillRect(Math.max(0, x - 40), Math.max(0, y - 40), 80, Math.min(80, HZ - Math.max(0, y - 40)));
        c.fillStyle = core; c.beginPath(); c.arc(x, y, 9, 0, TAU); c.fill();
      }
      if (p.moon && e < 0.08) drawMoon(c, 196, 34, 11, moonPhase(now), "#ffefce");
      if (p.city) {  // силуэты на горизонте, ночью окна зажигаются и гаснут
        for (let x = 0, b = 0; x < 240; b++) {
          const bw = Math.min(240 - x, 7 + Math.floor(hash01(b * 3 + 1) * 13)), bh = 5 + Math.floor(hash01(b * 3 + 2) ** 1.6 * 30);
          c.fillStyle = th.bg; c.fillRect(x, HZ - bh, bw, bh + 1);
          if (hash01(b + 300) > 0.82) c.fillRect(x + Math.floor(bw / 2), HZ - bh - 7, 1, 7);
          if (night) {
            c.fillStyle = "#ffc339";  // точный RGB565
            for (let wy = HZ - bh + 3; wy < HZ - 2; wy += 4) for (let wx = x + 2; wx < x + bw - 2; wx += 3) {
              const id = b * 997 + wx * 13 + wy, per = 6000 + hash01(id) * 20000, ph = Math.floor((now + hash01(id + 1) * per) / per);
              if (hash01(id * 3 + ph) < 0.22 * clamp(-e / 0.05 + 0.3)) c.fillRect(wx, wy, 1, 1);
            }
          }
          x += bw + (hash01(b + 50) > 0.7 ? 2 : 0);
        }
      }
      c.fillStyle = P.acc; c.fillRect(0, HZ, 240, 1);
      label(c, th, hhmm(t.d, p.h24), 120, 206, 64, P.ink, { weight: 300, maxW: 228, min: 48 });
      if (co && sol.s.rise) {
        const wl = label(c, th, `↑ ${hhmm(new Date(sol.s.rise), p.h24)}`, 10, 232, 20, P.acc, { align: "left", maxW: 90 });
        const wr = label(c, th, `${hhmm(new Date(sol.s.set), p.h24)} ↓`, 230, 232, 20, P.acc, { align: "right", maxW: 90 });
        const dl = Math.round((sol.s.set - sol.s.rise) / 60000), room = 220 - wl - wr - 12;
        if (room >= 54) label(c, th, `${Math.floor(dl / 60)} ч ${P2(dl % 60)}`, 120, 232, 18, P.acc2, { weight: 500, maxW: room });
      } else {
        const msg = !co ? "Укажите координаты" : sol.s.polar === "day" ? "Полярный день" : "Полярная ночь";
        label(c, th, msg, 120, 232, 18, P.acc2, { weight: 500 });
      }
      sharp.push(box(4, 214, 232, 24));
      return reply(mem, now, night && (star > 0 || p.city) ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // цифры-трубки «Нить» с бликом: одна цифра перетекает в другую точка в точку, с упругим перелётом и вздутием
    id: "mercury", name: "Ртуть",
    params: [
      H24,
      { key: "seconds", type: "bool", label: "Секунды", def: true },
      { key: "date", type: "bool", label: "Дата", def: true },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет подписей", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет ртути (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет числа (тема и свои)", theme: "accent2" },
    ],
    period: (p) => (p.seconds ? 1000 : 60000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, P = tones(p, th, now), moves = [], sharp = [], HI = exact565(mix(P.acc, "#ffffff", 0.7));
      const tube = (key, ch, x, y, h, lw, dur) => {
        const m = track(mem, key, ch, now), k = prog(m, now, dur);
        const pts = k >= 1 ? NIT[m.v] : nitMorph(NIT[m.p], NIT[m.v], spring(k)), sw = k < 1 ? 1 + 0.35 * Math.sin(Math.PI * Math.min(1, k * 1.4)) : 1;
        nitStroke(c, pts, x, y, h, lw * sw, P.acc);
        nitStroke(c, pts, x - lw * 0.12, y - lw * 0.16, h, lw * 0.3 * sw, HI);
        const pad = lw * 0.7 + h * 0.12;
        moves.push(moving(m, now, dur, 0, box(x - pad, y - pad, h * NIT_W + 2 * pad, h + 2 * pad)));
      };
      const side = p.seconds || p.date, X = side ? [20, 96] : [44, 120], s = P2(hour(t.H, p.h24)) + P2(t.M);
      for (let i = 0; i < 4; i++) tube(`m${i}`, s[i], X[i % 2], i < 2 ? 21 : 126, 94, 13, 950);
      if (p.seconds) { const ss = P2(t.S); tube("s0", ss[0], 176, 102, 38, 5.5, 520); tube("s1", ss[1], 205, 102, 38, 5.5, 520); }
      if (p.date) {
        label(c, th, String(t.d.getDate()), 203, 52, 32, P.acc2, { weight: 700, maxW: 62, min: 32 });
        label(c, th, MON3[t.d.getMonth()], 203, 76, 18, P.ink, { weight: 500, maxW: 62 });
        label(c, th, WD2[t.d.getDay()], 203, 214, 18, P.ink, { weight: 500, maxW: 62 });
        sharp.push(box(170, 22, 66, 60), box(170, 196, 66, 24));
      }
      return reply(mem, now, p.seconds ? toSec(now) : toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // часовая система: окольцованная планета-час, планета-минута со спутником, комета-секунда с хвостом
    id: "orbits", name: "Орбиты",
    params: [
      H24,
      { key: "digits", type: "bool", label: "Время цифрами в центре", def: true },
      { key: "glide", type: "bool", label: "Комета-секунда плывёт", def: true },
      { key: "date", type: "bool", label: "Число и день недели", def: true },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет минутной планеты и цифр", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет кометы (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет часовой планеты (тема и свои)", theme: "accent2" },
    ],
    period: () => 1000,
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, ms = t.ms, P = tones(p, th, now), moves = [], sharp = [], cx = 120, cy = 120, GL = 350;
      const glide = p.glide && !reduced(p), sec = glide && ms < GL ? t.S - 1 + easeOutCubic(ms / GL) : t.S, min = t.M + t.S / 60, hr = (t.H % 12) + min / 60;
      const ang = (turn) => turn * TAU - Math.PI / 2, at = (a, r) => [cx + Math.cos(a) * r, cy + Math.sin(a) * r];
      c.fillStyle = P.ink;  // далёкие звёзды в углах
      for (let n = 0; n < 40; n++) { const x = hash01(n + 500) * 240, y = hash01(n + 600) * 240; if (Math.hypot(x - cx, y - cy) > 116) c.fillRect(Math.floor(x), Math.floor(y), 1, 1); }
      const orbit = (r, col, step) => {
        c.fillStyle = col;
        for (let a = 0; a < 360; a += step) { const [x, y] = at(a * RAD, r); c.fillRect(Math.round(x), Math.round(y), 1, 1); }
        c.fillRect(cx, cy - r - 3, 1, 6);
      };
      orbit(56, P.acc2, 6); orbit(82, P.ink, 4); orbit(108, P.acc, 3);
      const [hx, hy] = at(ang(hr / 12), 56);  // часовая планета с кольцом
      c.strokeStyle = P.acc2; c.lineWidth = 1.5;
      c.beginPath(); c.ellipse(hx, hy, 13, 3.8, -0.35, Math.PI, TAU); c.stroke();
      c.fillStyle = P.acc2; c.beginPath(); c.arc(hx, hy, 7, 0, TAU); c.fill();
      c.beginPath(); c.ellipse(hx, hy, 13, 3.8, -0.35, 0, Math.PI); c.stroke();
      const [mx, my] = at(ang(min / 60), 82), mm = track(mem, "min", t.M, now), rk = prog(mm, now, 900);
      if (rk < 1) {  // на смене минуты от планеты расходится волна
        c.strokeStyle = rgba(P.ink, 1 - rk); c.lineWidth = 2 * (1 - rk) + 0.5;
        c.beginPath(); c.arc(mx, my, 7 + 34 * easeOutCubic(rk), 0, TAU); c.stroke();
        moves.push(moving(mm, now, 900, 0, box(mx - 44, my - 44, 88, 88)));
      }
      c.fillStyle = P.ink; c.beginPath(); c.arc(mx, my, 6, 0, TAU); c.fill();
      const sa = (t.S / 60) * TAU * 4;  // спутник — шагом вместе с секундами
      c.fillStyle = P.acc; c.beginPath(); c.arc(mx + Math.cos(sa) * 12, my + Math.sin(sa) * 12, 2, 0, TAU); c.fill();
      for (let n = 22; n >= 0; n--) {  // комета-секунда
        const [x, y] = at(ang(sec / 60) - n * 1.5 * RAD, 108);
        c.fillStyle = P.acc; c.beginPath(); c.arc(x, y, n ? 2.6 * (1 - n / 24) + 0.4 : 4, 0, TAU); c.fill();
      }
      if (glide) {
        let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
        for (let a = ang((t.S - 1) / 60) - 34 * RAD; a <= ang(t.S / 60) + 0.01; a += 3 * RAD) {
          const [x, y] = at(a, 108); x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y);
        }
        moves.push({ from: now - ms, until: now - ms + GL, rect: box(x0 - 6, y0 - 6, x1 - x0 + 12, y1 - y0 + 12) });
      }
      const hh = track(mem, "hour", t.H, now), hk = prog(hh, now, 1400);
      if (hk < 1) {  // новый час — волна из центра на весь экран
        c.strokeStyle = rgba(P.acc2, 1 - hk); c.lineWidth = 2;
        c.beginPath(); c.arc(cx, cy, 30 + 90 * easeOutCubic(hk), 0, TAU); c.stroke();
        moves.push(moving(hh, now, 1400, 0, box(0, 0, 240, 240), { fps: 24 }));
      }
      if (p.digits) { label(c, th, hhmm(t.d, p.h24), cx, cy + 14, 40, P.ink, { weight: 700, maxW: 104, min: 32 }); sharp.push(box(66, 96, 108, 24)); }
      if (p.date) {
        label(c, th, WD2[t.d.getDay()], cx, p.digits ? cy - 30 : cy - 6, 18, P.acc2, { maxW: 60 });
        label(c, th, `${t.d.getDate()} ${MON3[t.d.getMonth()]}`, cx, p.digits ? cy + 42 : cy + 22, 18, P.acc, { maxW: 84 });
        sharp.push(box(76, cy - 50, 88, 24), box(76, cy + 2, 88, 46));
      }
      return reply(mem, now, toSec(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // время, как его говорят: «без четверти десять»; при смене старые буквы улетают вверх, новые поднимаются следом
    id: "words", name: "Словами",
    params: [
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "part", type: "bool", label: "Часть суток: утра, дня, вечера, ночи", def: true },
      { key: "digits", type: "bool", label: "Время цифрами в углу", def: true },
      H24,
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет слов", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет часа (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет даты (тема и свои)", theme: "accent2" },
    ],
    period: () => 60000,
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, P = tones(p, th, now), moves = [], sharp = [], h = t.H, m = t.M, key = `${h}:${m}`;
      const ROLE = { h: { max: 60, italic: true }, m: { max: 40, italic: false }, s: { max: 28, italic: true } };
      if (mem.key !== key || mem.t0 > now) {  // раскладка строк — один раз на минуту
        const lines = timeWords(h, m).map(([s, r]) => {
          const R = ROLE[r], f = (px) => `${R.italic ? "italic " : ""}400 ${px}px ${SERIF}`;
          c.font = f(100);
          const px = Math.max(18, Math.min(R.max, Math.floor((100 * 212) / c.measureText(s).width)));
          c.font = f(px);
          const xs = [];
          for (let i = 0; i <= s.length; i++) xs.push(c.measureText(s.slice(0, i)).width);
          return { s, r, px, font: f(px), xs };
        });
        let y = 0;
        lines.forEach((L) => { L.y = y + ROLE[L.r].max * 0.8; y += ROLE[L.r].max * 1.08; });
        lines.forEach((L) => { L.y = Math.round(L.y + 122 - y / 2); });
        mem.old = mem.lines || [];
        mem.t0 = mem.lines && mem.t0 <= now ? now : -Infinity;
        mem.lines = lines; mem.key = key;
        const span = Math.max(0, ...mem.old.map((L) => L.s.length * 14 + 260), ...lines.map((L) => 140 + L.s.length * 22 + 420));
        let rect;
        const same = (a, b) => a && b && a.s === b.s && a.y === b.y && a.px === b.px;
        for (const [list, other] of [[mem.old, lines], [lines, mem.old]]) list.forEach((L, i) => {
          if (!same(L, other[i])) { const r = box(8, L.y - L.px - 18, 228, L.px * 1.3 + 36); rect = rect === undefined ? r : unionBox(rect, r); }
        });
        mem.span = span; mem.rect = rect ?? null;
      }
      const tau = now - mem.t0, live = tau < mem.span, same = (a, b) => a && b && a.s === b.s && a.y === b.y && a.px === b.px;
      const col = (L) => (L.r === "h" ? P.acc : P.ink);
      c.textAlign = "left";
      if (live) mem.old.forEach((L, i) => {  // старые буквы улетают вверх по одной
        if (same(L, mem.lines[i])) return;
        c.font = L.font; c.fillStyle = col(L);
        [...L.s].forEach((ch, j) => {
          const k = clamp((tau - j * 14) / 260);
          if (k >= 1) return;
          c.globalAlpha = 1 - k; c.fillText(ch, 14 + L.xs[j], L.y - 14 * easeOutCubic(k));
        });
        c.globalAlpha = 1;
      });
      mem.lines.forEach((L, i) => {  // новые поднимаются следом
        c.font = L.font; c.fillStyle = col(L);
        if (!live || same(L, mem.old[i])) { c.fillText(L.s, 14, L.y); return; }
        [...L.s].forEach((ch, j) => {
          const k = clamp((tau - 140 - j * 22) / 420);
          if (k <= 0) return;
          c.globalAlpha = Math.min(1, k * 1.6); c.fillText(ch, 14 + L.xs[j], L.y + 16 * (1 - easeOutCubic(k)));
        });
        c.globalAlpha = 1;
      });
      if (live) moves.push({ from: mem.t0, until: mem.t0 + mem.span, rect: mem.rect });
      if (p.date) { label(c, th, dateLines(t.d), 14, 32, 18, P.acc2, { align: "left", fam: SERIF, italic: true, weight: 400, maxW: 212 }); sharp.push(box(4, 12, 232, 28)); }
      const noon = m === 0 && (h === 0 || h === 12), part = h < 5 ? "ночи" : h < 12 ? "утра" : h < 17 ? "дня" : "вечера";
      if (p.part && !noon) label(c, th, part, 14, 226, 18, P.acc2, { align: "left", fam: SERIF, italic: true, weight: 400, maxW: 120 });
      if (p.digits) label(c, th, hhmm(t.d, p.h24), 226, 226, 18, P.ink, { align: "right", maxW: 90 });
      if (p.part || p.digits) sharp.push(box(4, 206, 232, 28));
      return reply(mem, now, toMin(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // вода поднимается весь час и к :59 доходит до верха, на новом часе стекает; час — «Нитью» над водой и вырезом под ней
    id: "tide", name: "Прилив",
    params: [
      H24,
      { key: "waves", type: "bool", label: "Волны и пузыри (движение без остановки)", def: true },
      { key: "date", type: "bool", label: "Дата", def: true },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет цифр над водой", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет воды (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет гребня (тема и свои)", theme: "accent2" },
    ],
    period: () => 1000,
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, P = tones(p, th, now), moves = [], sharp = [], CUT = th.bg;
      const waves = p.waves && !reduced(p), L0 = (t.M + (t.S + (waves ? t.ms / 1000 : 0)) / 60) / 60;
      const hm = track(mem, "h", t.H, now), dk = prog(hm, now, 1800), L = dk < 1 ? lerp(1, L0, easeInOutCubic(dk)) : L0;
      const base = 230 - L * 210, wt = waves ? now : 0;
      const surf = (x, ph = 0, a = 1) => base + a * (3.2 * Math.sin(x * 0.045 + wt * 0.0021 + ph) + 1.8 * Math.sin(x * 0.11 - wt * 0.0034 + ph * 1.7));
      const water = () => { c.beginPath(); c.moveTo(0, surf(0)); for (let x = 4; x <= 240; x += 4) c.lineTo(x, surf(x)); c.lineTo(240, 240); c.lineTo(0, 240); c.closePath(); };
      const above = () => { c.beginPath(); c.moveTo(0, 0); c.lineTo(240, 0); for (let x = 240; x >= 0; x -= 4) c.lineTo(x, surf(x)); c.closePath(); };
      // над водой — цветом цифр, под водой — вырезом из воды
      const dual = (fn) => { c.save(); above(); c.clip(); fn(P.ink, false); c.restore(); c.save(); water(); c.clip(); fn(CUT, true); c.restore(); };
      c.strokeStyle = P.acc2; c.lineWidth = 1.5; c.beginPath();
      for (let x = 0; x <= 240; x += 4) { const y = surf(x, 2.1, 1.3) - 6; x ? c.lineTo(x, y) : c.moveTo(x, y); }
      c.stroke();
      water(); c.fillStyle = P.acc; c.fill();
      const hs = P2(hour(t.H, p.h24)), gh = 126, gx = [20, 20 + gh * NIT_W + 14], gy = 58;
      dual((col, under) => {
        for (let i = 0; i < 2; i++) {
          nitStroke(c, NIT[hs[i]], gx[i], gy, gh, 15, col);
          if (!under) nitStroke(c, NIT[hs[i]], gx[i], gy, gh, 10, CUT);
        }
      });
      if (waves) {  // пузыри поднимаются у поверхности и лопаются
        c.strokeStyle = CUT; c.lineWidth = 1.3;
        for (let n = 0; n < 8; n++) {
          const sp = 0.012 + hash01(n) * 0.015, y = base + 26 - ((now * sp + hash01(n + 9) * 400) % 22), x = 16 + hash01(n + 20) * 208 + 3 * Math.sin(now * 0.004 + n);
          if (y > surf(x) + 5 && y < 236) { c.beginPath(); c.arc(x, y, 1.6 + hash01(n + 40) * 2.2, 0, TAU); c.stroke(); }
        }
        // рамка — полоса у поверхности (гребень, волна, пузыри: base − 14 … base + 31) с шагом 8 px: вода поднимается
        // на шаг раз в ~2 мин, рамка между ними не меняется; 56 px — 23 % экрана
        const y0 = Math.floor((base - 14) / 8) * 8;
        moves.push({ until: Infinity, rect: box(0, y0, 240, 56), fps: 15 });
      }
      const fy = clamp(Math.round(base - 10), 34, 232);  // минуты держатся на уровне воды
      dual((col) => label(c, th, P2(t.M), 211, fy, 32, col, { weight: 700, maxW: 52, min: 32 }));
      if (p.date) {
        dual((col) => label(c, th, dateLines(t.d).slice(1), 14, 28, 18, col, { align: "left", maxW: 160 }));
        if (base > 60) sharp.push(box(4, 8, 168, 28));
      }
      moves.push(moving(hm, now, 1800, 0, box(0, 0, 240, 240), { fps: 24, kind: "transition" }));
      return reply(mem, now, toSec(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // экран с люминофором P7: луч обходит круг, цифры-отметки вспыхивают под ним и остывают; секунды — цель на кольце
    id: "radar", name: "Радар",
    params: [
      H24,
      { key: "sweep", type: "select", label: "Луч", options: [["minute", "обходит круг в начале минуты"], ["always", "крутится всё время"]], def: "minute" },
      { key: "date", type: "bool", label: "Дата", def: true },
      { key: "tint", type: "select", label: "Свечение", options: [["p7", "люминофор P7"], ["theme", "свой цвет"]], def: "p7" },
      { key: "color", type: "color", label: "Свой цвет отметок", theme: "accent" },
    ],
    period: () => 1000,
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, moves = [], sharp = [], cx = 120, cy = 120, PER = 4000, COOL = 900, TOP = -Math.PI / 2;
      c.fillStyle = "#000000"; c.fillRect(0, 0, 240, 240);  // экран прибора — тёмный при любой теме
      const GLOW = exact565(p.tint === "theme" ? p.color : "#b8ff3a"), FLASH = exact565(p.tint === "theme" ? mix(p.color, "#ffffff", 0.6) : "#8fdcff");
      const norm = (a) => ((a % TAU) + TAU) % TAU, always = p.sweep === "always" && !reduced(p), t0 = now - (now % 60000), el = now - t0;
      const active = always || el < PER, beam = always ? TOP + ((now % PER) / PER) * TAU : TOP + (Math.min(el, PER) / PER) * TAU;
      const age = (x, y) => {  // сколько мс назад луч прошёл точку
        const a = Math.atan2(y - cy, x - cx);
        if (always) return (norm(beam - a) / TAU) * PER;
        const reach = (norm(a - TOP) / TAU) * PER;
        return el >= reach ? el - reach : Infinity;
      };
      c.fillStyle = GLOW;  // кольца и перекрестие точками
      for (const r of [38, 74, 110]) for (let a = 0; a < 360; a += r > 100 ? 2 : 4) c.fillRect(Math.round(cx + Math.cos(a * RAD) * r), Math.round(cy + Math.sin(a * RAD) * r), 1, 1);
      for (let k = -110; k <= 110; k += 4) { c.fillRect(cx + k, cy, 1, 1); c.fillRect(cx, cy + k, 1, 1); }
      for (let i = 0; i < 60; i++) {  // риски по ободу, текущая секунда — длиннее
        const a = (i / 60) * TAU + TOP, cur = i === t.S, r0 = cur ? 99 : i % 5 ? 106 : 102;
        c.strokeStyle = cur ? FLASH : GLOW; c.lineWidth = cur ? 2 : 1;
        c.beginPath(); c.moveTo(cx + Math.cos(a) * r0, cy + Math.sin(a) * r0); c.lineTo(cx + Math.cos(a) * 110, cy + Math.sin(a) * 110); c.stroke();
      }
      if (active) {  // луч со шлейфом
        const span = 75 * RAD;
        c.fillStyle = grad(c, "Conic", [beam - span, cx, cy], [[0, rgba(GLOW, 0)], [span / TAU, rgba(GLOW, 0.3)], [span / TAU + 0.001, rgba(GLOW, 0)], [1, rgba(GLOW, 0)]]);
        c.beginPath(); c.moveTo(cx, cy); c.arc(cx, cy, 110, beam - span, beam); c.closePath(); c.fill();
        c.strokeStyle = FLASH; c.lineWidth = 1.5; c.beginPath(); c.moveTo(cx, cy); c.lineTo(cx + Math.cos(beam) * 110, cy + Math.sin(beam) * 110); c.stroke();
      }
      const blip = (x, y, big = 1) => {
        const a = age(x, y), e = Math.exp(-a / COOL), b = e < 0.08 ? 0 : e;
        c.fillStyle = a < 140 ? FLASH : GLOW;
        c.beginPath(); c.arc(x, y, (1.5 + 1.4 * b) * big, 0, TAU); c.fill();
      };
      const s = P2(hour(t.H, p.h24)) + P2(t.M), gh = 58, X = [34, 77, 128, 171], gy = 91;
      for (let i = 0; i < 4; i++) { const pts = NIT[s[i]]; for (let j = 0; j < NIT_N; j += 2) blip(X[i] + pts[j][0] * gh, gy + pts[j][1] * gh); }
      blip(120, 106, 1.3); blip(120, 136, 1.3);
      // цель-секунда на кольце и засечки прошлых секунд
      const pos = (k) => { const a = ((t.S - k) / 60) * TAU + TOP; return [cx + Math.cos(a) * 90, cy + Math.sin(a) * 90]; };
      for (let k = 6; k >= 0; k--) {
        const [x, y] = pos(k), r = k ? 1.5 + 2.5 * Math.exp(-k * 1000 / 2600) : 4;
        c.fillStyle = k ? GLOW : FLASH;
        c.beginPath(); c.moveTo(x, y - r); c.lineTo(x + r, y); c.lineTo(x, y + r); c.lineTo(x - r, y); c.closePath(); c.fill();
      }
      { const [x, y] = pos(0); c.strokeStyle = GLOW; c.lineWidth = 1; c.beginPath(); c.arc(x, y, 7, 0, TAU); c.stroke(); }
      if (p.date) { label(c, th, `${WD2[t.d.getDay()]} ${P2(t.d.getDate())}.${P2(t.d.getMonth() + 1)}`, 120, 190, 18, GLOW, { maxW: 110 }); sharp.push(box(62, 172, 116, 24)); }
      moves.push(always ? { until: Infinity, rect: box(6, 6, 228, 228), fps: 20 } : { from: t0, until: t0 + PER + 2300, rect: box(6, 6, 228, 228), fps: 20 });
      return reply(mem, now, toSec(now), moves, { sharp, slow: reduced(p) });
    },
  },
  {
    // цифры из ~600 частиц на пружинах: на смене частицы цифры взрываются вихрем и собираются в новую
    id: "swarm", name: "Рой",
    params: [
      H24,
      { key: "wave", type: "select", label: "Светлая волна по рою", options: [["10", "каждые 10 с"], ["1", "каждую секунду"], ["no", "нет"]], def: "10" },
      { key: "date", type: "bool", label: "Дата", def: true },
      PALETTE, COORDS,
      { key: "color", type: "color", label: "Цвет волны", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет роя (тема и свои)", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет искр (тема и свои)", theme: "accent2" },
    ],
    period: (p) => (p.wave === "no" ? 60000 : 1000),
    draw(c, t, p, th, W, H, mem) {
      const { box } = stage(c, W, H), now = t.now, P = tones(p, th, now), moves = [], sharp = [], STEP = 33, slow = reduced(p);
      const s = P2(hour(t.H, p.h24)) + P2(t.M), gh = 76, X = [8, 64, 131, 187], gy = 82, tgt = [], per = slow ? 1 : 2;
      // по две частицы на точку «Нити» с постоянным разбросом — штрих толще и «искрится» (под нагрузкой — по одной)
      for (let i = 0; i < 4; i++) NIT[s[i]].forEach(([x, y], j) => {
        for (let n = 0; n < per; n++) { const id = i * 1000 + j * 2 + n; tgt.push([X[i] + x * gh + (hash01(id) - 0.5) * 5, gy + y * gh + (hash01(id + 77) - 0.5) * 5, i]); }
      });
      for (const yy of [104, 136]) for (let k = 0; k < 10; k++) tgt.push([120 + Math.cos((k / 10) * TAU) * (k % 2 ? 4 : 1.5), yy + Math.sin((k / 10) * TAU) * (k % 2 ? 4 : 1.5), -1]);
      if (!mem.ps || mem.tp > now || mem.ps.length !== tgt.length) {
        mem.ps = tgt.map(([x, y], i) => ({ x, y, vx: 0, vy: 0, tone: hash01(i + 5) < 0.18, r: 1.1 + hash01(i + 9) * 1.1 }));
        mem.tp = now; mem.zone = null;
      }
      for (let i = 0; i < 4; i++) {  // смена цифры: вихрь из её частиц в своей зоне (рамка движения на весь переход)
        const m = track(mem, `d${i}`, s[i], now);
        if (m.t0 !== now || mem[`k${i}`] === now) continue;
        mem[`k${i}`] = now;
        const z = [X[i] - 40, gy - 44, X[i] + gh * NIT_W + 40, gy + gh + 26];  // снизу — до даты: мелкий текст вне рамки
        mem.zone = mem.zone ? [Math.min(mem.zone[0], z[0]), Math.min(mem.zone[1], z[1]), Math.max(mem.zone[2], z[2]), Math.max(mem.zone[3], z[3])] : z;
        const ccx = X[i] + gh * NIT_W / 2, ccy = gy + gh / 2;
        mem.ps.forEach((q, j) => {
          if (tgt[j][2] !== i) return;
          const dx = q.x - ccx, dy = q.y - ccy;
          q.vx += -dy * 0.22 + dx * 0.12 + (hash01(j + now) - 0.5) * 7; q.vy += dx * 0.22 + dy * 0.12 - 3 - hash01(j * 3 + now) * 4;
        });
      }
      // пружины шагами по 33 мс — по времени, а не по кадрам; долгий перерыв — сразу на место. Частицы не вылетают из зоны
      const steps = Math.floor((now - mem.tp) / STEP), snap = steps > 90, z = mem.zone;
      mem.tp = snap ? now : mem.tp + steps * STEP;
      let busy = false;
      mem.ps.forEach((q, j) => {
        const [tx, ty] = tgt[j];
        if (snap) { q.x = tx; q.y = ty; q.vx = q.vy = 0; }
        for (let k = 0; k < steps && !snap && (q.x !== tx || q.y !== ty || q.vx || q.vy); k++) {
          q.vx = (q.vx + (tx - q.x) * 0.05) * 0.86; q.vy = (q.vy + (ty - q.y) * 0.05) * 0.86;
          q.x += q.vx; q.y += q.vy;
          if (z) {
            if (q.x < z[0] || q.x > z[2]) { q.x = clamp(q.x, z[0], z[2]); q.vx *= -0.5; }
            if (q.y < z[1] || q.y > z[3]) { q.y = clamp(q.y, z[1], z[3]); q.vy *= -0.5; }
          }
          if (Math.abs(tx - q.x) < 0.2 && Math.abs(ty - q.y) < 0.2 && Math.abs(q.vx) + Math.abs(q.vy) < 0.05) { q.x = tx; q.y = ty; q.vx = q.vy = 0; }
        }
        if (q.x !== tx || q.y !== ty || q.vx || q.vy) busy = true;
      });
      if (busy && z) moves.push({ until: now + 2 * STEP, rect: box(z[0] - 4, z[1] - 4, z[2] - z[0] + 8, z[3] - z[1] + 8) });
      else if (!busy) mem.zone = null;
      const wp = p.wave === "1" ? 1000 : 10000, on = p.wave !== "no" && !slow, ws = now - (now % wp), wave = on && now - ws < 720, wx = (now - ws) * 0.36 - 20;
      if (on) moves.push({ from: ws, until: ws + 720, rect: box(0, gy - 8, 240, gh + 16) }, { from: ws + wp, until: ws + wp + 720, rect: box(0, gy - 8, 240, gh + 16) });
      mem.ps.forEach((q) => {
        const w = wave ? Math.exp(-(((q.x - wx) / 11) ** 2)) : 0;
        c.fillStyle = w > 0.35 ? P.ink : q.tone ? P.acc2 : P.acc;
        c.beginPath(); c.arc(q.x, q.y, q.r + w * 0.8, 0, TAU); c.fill();
      });
      if (p.date) { label(c, th, dateLines(t.d), 120, 212, 18, P.acc2); sharp.push(box(6, 194, 228, 26)); }
      return reply(mem, now, toMin(now), moves, { sharp, slow: reduced(p) });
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
export function dither(img, levels = board555 ? [32, 32, 32] : [32, 64, 32]) {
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

// ---------- живые скины: общие помощники (lv…) ----------
// Скины из прототипов 240×240 (research/redesign-240) рисуют в квадрате 240×240 «единиц» по центру экрана (lvBox): на
// плате 240×240 единица — пиксель. Время — st.now (мс), а не номер кадра. Ответ draw — контракт движения
// (docs/scenes.md, «Контракт движения»): {next, motion: {until, fps, rect, kind}, sharp, key}. Движение — событие
// (новый трек, уведомление, смена фазы таймера): в покое почти ничего не меняется, движущееся — в одной области.

const LV = 240, LV_TAU = Math.PI * 2;
const LV_SANS = 'system-ui, -apple-system, "Segoe UI", sans-serif';
const LV_SERIF = 'Georgia, "Times New Roman", serif';
const lvClamp = (v, a = 0, b = 1) => (v < a ? a : v > b ? b : v);
const lvLerp = (a, b, k) => a + (b - a) * k;
const lvOut3 = (k) => 1 - (1 - lvClamp(k)) ** 3;
const lvIn3 = (k) => lvClamp(k) ** 3;
const lvInOut = (k) => { k = lvClamp(k); return k < 0.5 ? 4 * k * k * k : 1 - (-2 * k + 2) ** 3 / 2; };
/** С небольшим перелётом в конце. */
const lvBack = (k) => { k = lvClamp(k); return 1 + 2.4 * (k - 1) ** 3 + 1.4 * (k - 1) ** 2; };
/** Затухающая пружина 0→1 за ms (с нулевой скоростью в начале); ровно 1, когда колебания меньше 0,4 %. */
function lvSpring(ms, f = 2.2, z = 0.38) {
  if (!(ms > 0)) return 0;
  const s = ms / 1000, e = Math.exp(-z * f * LV_TAU * s);
  if (e < 0.004) return 1;
  const r = Math.sqrt(1 - z * z), wd = f * LV_TAU * r;
  return 1 - e * (Math.cos(wd * s) + (z / r) * Math.sin(wd * s));
}
/** Через сколько мс пружина lvSpring(f, z) замирает. */
const lvSettle = (f = 2.2, z = 0.38) => Math.ceil(1000 * Math.log(250) / (z * f * LV_TAU));
/** Отскок около 0 — «глоток» значка при +1. */
const lvBounce = (ms, dur = 900) => (ms < 0 || ms > dur ? 0 : Math.exp(-ms / 200) * Math.sin(ms / 1000 * LV_TAU * 3));
/** Псевдослучайное 0..1 по номеру: картинка одна и та же при каждой отрисовке. */
const lvRnd = (s) => { const x = Math.sin(s * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
const lvNum = (v) => (v === null || v === undefined || v === "" || typeof v === "boolean" || !Number.isFinite(+v) ? null : +v);
/** Шаг времени между кадрами (с) по st.now: не больше 0,1 с, назад — 0. */
function lvDt(mem, now) { const d = mem.lt === undefined ? 0 : lvClamp((now - mem.lt) / 1000, 0, 0.1); mem.lt = now; return d; }
const lvToSec = (now) => 1000 - (now % 1000) + 15;
const lvToMin = (now) => 60000 - (now % 60000) + 15;
/** «сейчас», «5 мин», «3 ч», «вчера», «4 дн» — коротко, для строк шириной 240. */
function lvAgo(ms) {
  const m = Math.floor(Math.max(0, ms || 0) / 60000);
  if (m < 1) return "сейчас";
  if (m < 60) return `${m} мин`;
  const h = Math.floor(m / 60);
  return h < 24 ? `${h} ч` : h < 48 ? "вчера" : `${Math.floor(h / 24)} дн`;
}
const lvMmss = (sec) => { sec = Math.max(0, Math.ceil(sec)); return `${P2(Math.floor(sec / 60))}:${P2(sec % 60)}`; };
const lvHm = (ms) => { const d = new Date(ms); return `${P2(d.getHours())}:${P2(d.getMinutes())}`; };
const lvDeg = (v) => { const r = Math.round(v); return `${r < 0 ? "−" : ""}${Math.abs(r)}°`; };

/** Квадрат 240×240 единиц на экране W×H (anchor: center, top, bottom): масштаб s, сдвиг ox, oy. r(x, y, w, h) —
 *  область в пикселях экрана (для motion.rect и sharp). */
function lvBox(W, H, anchor = "center") {
  const s = Math.min(W, H) / LV, ox = Math.round((W - LV * s) / 2);
  const oy = anchor === "top" ? 0 : anchor === "bottom" ? Math.round(H - LV * s) : Math.round((H - LV * s) / 2);
  const r = (x, y, w, h) => {
    const x0 = lvClamp(Math.floor(ox + x * s), 0, W), y0 = lvClamp(Math.floor(oy + y * s), 0, H);
    const x1 = lvClamp(Math.ceil(ox + (x + w) * s), 0, W), y1 = lvClamp(Math.ceil(oy + (y + h) * s), 0, H);
    return [x0, y0, x1 - x0, y1 - y0];
  };
  return { s, ox, oy, W, H, r };
}
/** Перейти в единицы квадрата (Scene уже обернул draw в save/restore). */
function lvEnter(c, W, H, anchor) {
  const b = lvBox(W, H, anchor);
  if (b.ox || b.oy) c.translate(b.ox, b.oy);
  if (b.s !== 1) c.scale(b.s, b.s);
  return b;
}
/** Плоская заливка без дизера: цвет, точно представимый в RGB565 (R, B — 5 бит, G — 6), чтобы плата не рассыпала его в зерно. */
function lv565(hex) {
  const [r, g, b] = rgb(hex), R = r >> 3, G = board555 ? g >> 3 : g >> 2, B = b >> 3;
  return `#${[(R << 3) | (R >> 2), board555 ? (G << 3) | (G >> 2) : (G << 2) | (G >> 4), (B << 3) | (B >> 2)].map((v) => v.toString(16).padStart(2, "0")).join("")}`;
}
/** Залить весь экран (не только квадрат) цветом col — в единицах квадрата. */
function lvFill(c, b, col) { c.fillStyle = lv565(col); c.fillRect(-b.ox / b.s - 1, -b.oy / b.s - 1, b.W / b.s + 2, b.H / b.s + 2); }

/** Ответ скина по контракту: next — мс до перерисовки; motion — {until, fps, rect, kind}; sharp — области мелкого
 *  текста (пиксели экрана); key — кадр окончательный (по умолчанию — когда нет движения). */
function lvRet(next, motion = null, sharp = null, key) {
  const o = { next: Math.max(1, Math.round(motion ? Math.min(next, 1000 / (motion.fps || 30)) : next)) };
  if (motion) o.motion = { kind: "anim", fps: 30, rect: null, ...motion, until: Math.round(motion.until) };
  if (sharp?.length) o.sharp = sharp.filter((r) => r[2] > 0 && r[3] > 0);
  o.key = key ?? !motion;
  return o;
}

const lvFont = (c, px, weight = 600, fam = LV_SANS) => { c.font = `${weight} ${Math.max(6, Math.round(px))}px ${fam}`; };
/** Курсив антиквой — «человеческие слова» рядом с инженерными цифрами. */
const lvSerif = (c, px, weight = 400) => { c.font = `italic ${weight} ${Math.max(6, Math.round(px))}px ${LV_SERIF}`; };
function lvText(c, s, x, y, col, align = "left") { c.fillStyle = col; c.textAlign = align; c.fillText(s, x, y); }
/** Текст не шире maxW (многоточие); align — как у fillText. */
function lvFit(c, s, x, y, maxW, col, align = "left") { lvText(c, ellipsize(c, s, maxW), x, y, col, align); }
function lvCircle(c, x, y, r) { c.beginPath(); c.arc(x, y, Math.max(0, r), 0, LV_TAU); }
function lvRR(c, x, y, w, h, r) { c.beginPath(); c.roundRect(x, y, Math.max(0, w), Math.max(0, h), Math.max(0, Math.min(r, w / 2, h / 2))); }
/** Поворот без c.rotate (его нет в заглушке контекста тестов). */
function lvRot(c, a) { const cs = Math.cos(a), sn = Math.sin(a); c.transform(cs, sn, -sn, cs, 0, 0); }
/** Градиенты — с запасным сплошным цветом (заглушка контекста в тестах их не умеет). */
function lvRadial(c, x, y, r, stops, fallback) {
  if (!c.createRadialGradient) return fallback;
  const g = c.createRadialGradient(x, y, 0, x, y, Math.max(0.1, r));
  for (const [k, col] of stops) g.addColorStop(k, col);
  return g;
}
function lvLinear(c, x0, y0, x1, y1, stops, fallback) {
  if (!c.createLinearGradient) return fallback;
  const g = c.createLinearGradient(x0, y0, x1, y1);
  for (const [k, col] of stops) g.addColorStop(k, col);
  return g;
}
/** Цвет, поднятый до читаемого на чёрном (тёмные синий и фиолетовый высветляются сильнее). */
function lvReadable(hex, min = 0.55) {
  const [r, g, b] = rgb(hex), L = (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255;
  return L >= min ? hex : mix(hex, "#ffffff", (min - L) / (1 - L));
}
/** Чистый оттенок h (градусы) с насыщенностью s и яркостью v — #rrggbb. */
function lvHue(h, s = 1, v = 1) {
  const f = (n) => { const k = (n + h / 60) % 6; return Math.round(255 * v * (1 - s * Math.max(0, Math.min(k, 4 - k, 1)))); };
  return `#${[f(5), f(3), f(1)].map((x) => x.toString(16).padStart(2, "0")).join("")}`;
}
/** Строка серая — запасной цвет приложения: VIVID по имени. */
const lvAppColor = (n) => vividOf(n.app || n.appId || "?");
/** Значок приложения: круг цвета приложения с первой буквой (буква — только если круг не меньше 7). */
function lvGlyph(c, n, x, y, r, cut) {
  if (cut) { c.fillStyle = cut; lvCircle(c, x, y, r + 2); c.fill(); }
  c.fillStyle = lvAppColor(n); lvCircle(c, x, y, r); c.fill();
  if (r >= 7) { lvFont(c, r * 1.25, 800); c.fillStyle = "#000000"; c.textAlign = "center"; c.fillText([...(n.app || "?")][0].toUpperCase(), x, y + r * 0.42); }
}
/** Расходящиеся кольца: n колец за period мс, a0 — начальная непрозрачность. */
function lvRipples(c, x, y, r0, r1, t, period, n, col, lw = 2, a0 = 0.6) {
  for (let i = 0; i < n; i++) {
    const k = (t / period + i / n) % 1;
    c.strokeStyle = rgba(col, lvClamp((1 - k) * a0)); c.lineWidth = lw;
    lvCircle(c, x, y, r0 + (r1 - r0) * lvOut3(k)); c.stroke();
  }
}
/** Число прокручивается при смене: старое уезжает вверх, новое въезжает снизу (k — 0..1). */
function lvRoll(c, from, to, k, x, y, h) {
  k = lvOut3(k);
  if (k >= 1 || from === to) { c.fillText(to, x, y); return; }
  c.save(); c.beginPath(); c.rect(x - 200, y - h, 400, h * 1.35); c.clip();
  c.globalAlpha = 1 - k; c.fillText(from, x, y - h * k);
  c.globalAlpha = k; c.fillText(to, x, y + h * (1 - k));
  c.restore();
}
/** Заглушка живого источника без данных: off — недоступен, wait — данных нет, stale — давно не приходили.
 *  Рисует в пикселях экрана (до lvEnter); возвращает ответ на минуту. */
function lvIdle(c, st, th, W, H, what) {
  if (st.mode === "off") placeholder(c, st, th, W, H, "Источник недоступен", st.reason, th.accent);
  else if (st.mode === "stale") placeholder(c, st, th, W, H, "Нет данных", `Последние — ${agoRu(st.age)}`, th.accent, true);
  else placeholder(c, st, th, W, H, "Нет данных", what, th.accent, true);
  return lvRet(lvToMin(st.now));
}
/** Общая часть живых источников: data нет — wait, status.available === false — off, данные старше stale мс — stale. */
function lvLiveBase(now, data, stale) {
  const base = clockPart(now);
  if (data?.status?.available === false) return { ...base, mode: "off", reason: clean(data.status.reason, 120) };
  if (!data || typeof data !== "object") return { ...base, mode: "wait" };
  const time = lvNum(data.time), age = time === null ? 0 : now - time;
  return { ...base, mode: stale && age > stale ? "stale" : "ok", age, time: time ?? now };
}

// ---------- «Сейчас играет» ----------

/** Позиция трека (с) на момент now: играет — досчитывается от замера (m.at), не дальше длительности. */
export function mediaPos(m, now) {
  if (!m) return 0;
  let p = (+m.position || 0) + (m.playing ? (now - (+m.at || now)) / 1000 : 0);
  if (m.duration > 0) p = Math.min(p, m.duration);
  return Math.max(0, p);
}

/** Состояние часов на момент now (мс эпохи): now — для плавной анимации, d, H, M, S и ms — местное время. */
const clockPart = (now) => { const d = new Date(now); return { now, d, H: d.getHours(), M: d.getMinutes(), S: d.getSeconds(), ms: d.getMilliseconds() }; };

/** data: {status: {available, reason, hint}, media: {...событие media; bands?: 16 уровней звука 0..1, colors?: цвета обложки},
 *  cover: ImageBitmap|null, coverId}.
 *  mode: wait — данных ещё нет, off — источник недоступен, idle — ничего не играет, play — трек (играет или пауза). */
function mediaState(now, data) {
  const base = clockPart(now), m = data?.media, status = data?.status;
  if (status?.available === false || m?.available === false) return { ...base, mode: "off", reason: clean(status?.reason, 120) };
  if (!m) return { ...base, mode: "wait" };
  const title = clean(m.title, 200);
  if (!title) return { ...base, mode: "idle" };
  return { ...base, mode: "play", title, artist: clean(m.artist, 200), album: clean(m.album, 200), app: clean(m.app, 40),
    playing: !!m.playing, pos: mediaPos(m, now), dur: m.duration > 0 ? +m.duration : 0, cover: data.cover ?? null, coverId: data.coverId ?? null,
    bands: lvBands(m.bands ?? data.bands), colors: [m.colors ?? data.colors].flat().filter((x) => /^#[0-9a-f]{6}$/i.test(x)).slice(0, 3) };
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

// --- помощники живых скинов «Сейчас играет» (Аура, Винил, Кассета, Спектр, Караоке) ---

function lvMediaIdle(c, st, th, W, H) { mediaIdle(c, st, th, W, H); return lvRet(lvToMin(st.now)); }

/** Полоса прогресса h высотой: дорожка dim, пройденное — цветом обложки (на паузе — приглушённым). */
function lvMediaBar(c, st, th, cols, x, y, w, h) {
  c.fillStyle = th.dim; c.fillRect(x, y, w, h);
  if (!(st.dur > 0)) return;
  c.fillStyle = st.playing ? lvReadable(cols[0], 0.55) : th.muted;
  c.fillRect(x, y, Math.max(h, Math.round(w * lvClamp(st.pos / st.dur))), h);
}

/** До трёх заметных оттенков картинки (RGBA data): секторы по 30°, как у vividColor; вес — насыщенность × яркость. */
function lvHues(data) {
  const bins = new Float64Array(12), hx = new Float64Array(12), hy = new Float64Array(12);
  for (let i = 0; i < data.length; i += 4) {
    const r = data[i] / 255, g = data[i + 1] / 255, b = data[i + 2] / 255, mx = Math.max(r, g, b), ch = mx - Math.min(r, g, b);
    if (ch < 0.15 || mx < 0.2) continue;
    let h = mx === r ? ((g - b) / ch) % 6 : mx === g ? (b - r) / ch + 2 : (r - g) / ch + 4;
    h = (h * 60 + 360) % 360;
    const wt = ch * mx, k = Math.floor(h / 30) % 12;
    bins[k] += wt; hx[k] += Math.cos(h * RAD) * wt; hy[k] += Math.sin(h * RAD) * wt;
  }
  const top = Math.max(...bins), order = [...bins.keys()].sort((a, b) => bins[b] - bins[a]).filter((k) => bins[k] > 0 && bins[k] >= 0.15 * top);
  return order.slice(0, 3).map((k) => lvHue((Math.atan2(hy[k], hx[k]) / RAD + 360) % 360, 0.85, 1));
}

/** Три цвета обложки [главный, второй, третий]: data.colors от коллектора (если пришлёт), иначе оттенки самой обложки,
 *  без обложки или серая — из темы. Кэш в mem по обложке и теме. */
function lvCoverPal(mem, st, th) {
  const key = `${st.coverId}|${(st.colors || []).join()}|${th.accent}|${th.accent2}`;
  if (mem.pal?.key === key) return mem.pal.cols;
  let cols = (st.colors || []).filter((x) => /^#[0-9a-f]{6}$/i.test(x)).slice(0, 3);
  if (!cols.length && st.cover && typeof OffscreenCanvas !== "undefined") {
    try {
      const oc = new OffscreenCanvas(24, 24), x = oc.getContext("2d", { willReadFrequently: true });
      x.drawImage(st.cover, 0, 0, 24, 24);
      cols = lvHues(x.getImageData(0, 0, 24, 24).data);
    } catch { cols = []; }
  }
  const c0 = cols[0] ?? th.accent;
  cols = [c0, cols[1] ?? (cols.length ? mix(c0, th.accent2, 0.55) : th.accent2), cols[2] ?? mix(c0, th.danger, 0.5)].map(lv565);
  mem.pal = { key, cols };
  return cols;
}

/** Уровни спектра из данных: 16 чисел 0..1 (другая длина — пересчёт); нет или мусор — null. */
function lvBands(a) {
  if (!Array.isArray(a) || !a.length) return null;
  const v = a.map((x) => lvClamp(lvNum(x) ?? 0));
  return Array.from({ length: 16 }, (_, i) => v[Math.min(v.length - 1, Math.floor(i * v.length / 16))]);
}

/** Раскладка названия для «Караоке»: самый крупный кегль (40..22), при котором влезает в 2 строки (мелкий — в 3). */
function lvTitleLayout(c, title) {
  let px = 40, lines = [];
  for (; px >= 22; px -= 2) {
    lvFont(c, px, 800);
    lines = wrapText(c, title, 208, 3);
    if (lines.length <= (px > 28 ? 2 : 3) && !String(lines.at(-1) ?? "").endsWith("…")) break;
  }
  if (px < 22) { px = 22; lvFont(c, px, 800); lines = wrapText(c, title, 208, 3); }
  return { px, lines: lines.length ? lines : [" "], lh: Math.round(px * 1.06) };
}

/** Название по буквам: fill — пройденная доля (буквы цвета acc), kIn — мс с начала входа (Infinity — стоит),
 *  kOut — мс с начала ухода (-Infinity — не уходит). Внизу экрана, от левого края 16. */
function lvKaraoke(c, L, fill, kIn, kOut, acc, dim) {
  const total = L.lines.reduce((s, l) => s + [...l].length, 0), nf = fill * total, stag = Math.min(24, 700 / Math.max(1, total));
  const y0 = 228 - (L.lines.length - 1) * L.lh;
  lvFont(c, L.px, 800); c.textAlign = "left";
  let ci = 0;
  L.lines.forEach((line, li) => {
    const y = y0 + li * L.lh, chars = [...line];
    for (let i = 0; i < chars.length; i++, ci++) {
      const ch = chars[i];
      if (ch === " ") continue;
      const kin = kIn === Infinity ? 1 : lvBack((kIn - 380 - ci * stag) / 420), kout = kOut === -Infinity ? 0 : lvIn3((kOut - ci * 9) / 260);
      const a = lvClamp(kin) * (1 - kout);
      if (a <= 0.01) continue;
      const x = 16 + c.measureText(chars.slice(0, i).join("")).width, dy = (1 - kin) * -18 - kout * 22, f = lvClamp(nf - ci);
      c.globalAlpha = a;
      c.fillStyle = f >= 1 ? acc : dim;
      c.fillText(ch, x, y + dy);
      if (f > 0 && f < 1) {
        c.save(); c.beginPath(); c.rect(x, y - L.px - 20, c.measureText(ch).width * f, L.px + 40); c.clip();
        c.fillStyle = acc; c.fillText(ch, x, y + dy); c.restore();
      }
    }
  });
  c.globalAlpha = 1;
}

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
    id: "aura", name: "Аура обложки",
    params: [{ key: "live", type: "bool", label: "Живой фон, пока играет", def: true }, COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // верх экрана — медленная «лава» из цветов обложки (дышит с басом, если есть уровни); обложка и текст стоят
      if (st.mode !== "play") return lvMediaIdle(c, st, th, W, H);
      const b = lvEnter(c, W, H), cols = lvCoverPal(mem, st, th), live = p.live && st.playing;
      if (st.playing) mem.at = st.now;  // на паузе аура замирает
      const s = (mem.at ?? st.now) / 1000, bass = st.bands ? (st.bands[0] + st.bands[1] + st.bands[2]) / 3 : 0;
      c.save();
      c.globalCompositeOperation = "lighter";
      [[cols[0], 60, 56, 0.21, 0.17, 120], [cols[1], 182, 50, 0.15, 0.23, 108], [cols[2], 120, 112, 0.19, 0.13, 116], [cols[0], 200, 120, 0.12, 0.19, 96]]
        .forEach(([col, x0, y0, fx, fy, r], i) => {
          const x = x0 + 40 * Math.sin(s * fx * 1.6 + i * 1.7), y = y0 + 22 * Math.cos(s * fy * 1.6 + i), rad = r * (1 + 0.1 * bass);
          const g = lvRadial(c, x, y, rad, [[0, rgba(col, 0.5)], [1, rgba(col, 0)]], null);
          if (g) { c.fillStyle = g; c.fillRect(0, 0, LV, 136); } else { c.fillStyle = rgba(col, 0.2); lvCircle(c, x, y, rad * 0.6); c.fill(); }
        });
      c.restore();
      c.fillStyle = lvLinear(c, 0, 104, 0, 136, [[0, rgba(th.bg, 0)], [1, th.bg]], th.bg);
      c.fillRect(0, 104, LV, 34);
      c.fillStyle = th.bg; c.fillRect(0, 136, LV, 104);
      c.save();  // обложка с цветной тенью
      lvRR(c, 64, 10, 112, 112, 10); c.shadowColor = rgba(cols[1], 0.75); c.shadowBlur = 26 * b.s; c.fillStyle = th.bg; c.fill();
      c.restore();
      drawCover(c, mem, st, th, p.proc, 64, 10, 112, 112, 10);
      lvFont(c, 24, 700); lvFit(c, st.title, 120, 160, 216, p.color, "center");
      lvFont(c, 20, 500); lvFit(c, st.artist || st.album || " ", 120, 186, 216, lvReadable(cols[1], 0.6), "center");
      lvMediaBar(c, st, th, cols, 16, 200, 208, 4);
      lvFont(c, 18, 500);
      lvText(c, fmtTime(st.pos), 16, 228, th.muted);
      if (st.dur > 0) lvText(c, fmtTime(st.dur), 224, 228, th.muted, "right");
      const sharp = [b.r(0, 140, LV, 54), b.r(0, 208, LV, 32)];
      if (live) return lvRet(83, { until: st.now + 1000, fps: 12, rect: b.r(0, 0, LV, 136) }, sharp);
      return lvRet(st.playing ? lvToSec(st.now) : 60000, null, sharp);
    },
  },
  {
    id: "vinyl", name: "Винил",
    params: [COVER_PROC,
      { key: "color", type: "color", label: "Цвет названия", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет тонарма", theme: "muted" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // крутится только «яблоко» с обложкой (33⅓ об/мин); блик на дорожках неподвижен, как в жизни. Пауза — мотор
      // тормозит по инерции, тонарм приподнимается; игла ползёт к центру — прогресс
      if (st.mode !== "play") return lvMediaIdle(c, st, th, W, H);
      const b = lvEnter(c, W, H), cols = lvCoverPal(mem, st, th), dt = lvDt(mem, st.now), RPM = 3.49;
      const tw = st.playing ? RPM : 0, tl = st.playing ? 0 : 1;
      mem.w ??= tw; mem.a ??= 0; mem.lift ??= tl;
      mem.w += (tw - mem.w) * (1 - Math.exp(-dt / (st.playing ? 0.3 : 0.9)));
      if (Math.abs(mem.w - tw) < 0.02) mem.w = tw;
      mem.a = (mem.a + mem.w * dt) % LV_TAU;
      mem.lift += (tl - mem.lift) * (1 - Math.exp(-dt / 0.15));
      if (Math.abs(mem.lift - tl) < 0.01) mem.lift = tl;
      const C = { x: 120, y: 96 }, R = 88, LBL = 33, P = { x: 206, y: 34 }, L = 100;
      lvFill(c, b, mix(cols[0], th.bg, 0.84));
      c.fillStyle = th.bg; c.fillRect(-b.ox / b.s - 1, 194, b.W / b.s + 2, 60);
      c.save(); c.shadowColor = "rgba(0,0,0,0.7)"; c.shadowBlur = 14 * b.s; c.shadowOffsetY = 4 * b.s;
      c.fillStyle = "#0e0e11"; lvCircle(c, C.x, C.y, R); c.fill(); c.restore();
      c.lineWidth = 1; c.strokeStyle = "rgba(255,255,255,0.045)";
      for (let r = LBL + 6; r < R - 3; r += 2.5) { lvCircle(c, C.x, C.y, r); c.stroke(); }
      c.strokeStyle = "#000000"; c.lineWidth = 1.6;
      for (const r of [50, 63, 76]) { lvCircle(c, C.x, C.y, r); c.stroke(); }
      c.strokeStyle = "rgba(255,255,255,0.16)"; c.lineWidth = 1; lvCircle(c, C.x, C.y, R - 0.5); c.stroke();
      if (c.createConicGradient) {  // неподвижный блик
        const cg = c.createConicGradient(-Math.PI / 4, C.x, C.y);
        for (const [k, a] of [[0, 0], [0.07, 0.13], [0.14, 0], [0.5, 0], [0.57, 0.1], [0.64, 0], [1, 0]]) cg.addColorStop(k, `rgba(255,255,255,${a})`);
        c.fillStyle = cg; c.beginPath(); c.arc(C.x, C.y, R - 2, 0, LV_TAU); c.arc(C.x, C.y, LBL + 3, 0, LV_TAU, true); c.fill();
      }
      c.save(); c.translate(C.x, C.y); lvRot(c, mem.a);
      if (st.cover) drawCover(c, mem, st, th, p.proc, -LBL, -LBL, 2 * LBL, 2 * LBL, LBL);
      else {  // без обложки — «яблоко» цветов темы с полосой
        c.fillStyle = cols[0]; lvCircle(c, 0, 0, LBL); c.fill();
        c.fillStyle = cols[1]; c.fillRect(-LBL, -6, 2 * LBL, 12);
      }
      c.fillStyle = rgba(cols[2], 0.9); c.fillRect(-2, -LBL, 4, 9);  // метка на «яблоке»: вращение видно и на однотонной обложке
      c.restore();
      c.fillStyle = "#000000"; lvCircle(c, C.x, C.y, 2.5); c.fill();
      // тонарм: точка на окружности радиуса rn на расстоянии L от оси
      const needleAt = (rn) => {
        const dx = C.x - P.x, dy = C.y - P.y, d = Math.hypot(dx, dy), a = (L * L - rn * rn + d * d) / (2 * d), h = Math.sqrt(Math.max(0, L * L - a * a));
        const mx = P.x + (a * dx) / d, my = P.y + (a * dy) / d;
        return { x: mx + (h * dy) / d, y: my - (h * dx) / d };
      };
      const prog = st.dur > 0 ? lvClamp(st.pos / st.dur) : 0.3, N = needleAt(lvLerp(84, 42, prog)), lift = mem.lift;
      const ang = Math.atan2(N.y - P.y, N.x - P.x), ux = Math.cos(ang), uy = Math.sin(ang), sh = 2 + 6 * lift, up = 3 * lift;
      c.lineCap = "round";
      c.strokeStyle = "rgba(0,0,0,0.55)"; c.lineWidth = 5;
      c.beginPath(); c.moveTo(P.x + sh, P.y + sh); c.lineTo(N.x + sh, N.y + sh); c.stroke();
      c.fillStyle = "#26282e"; lvCircle(c, P.x, P.y, 13); c.fill(); c.strokeStyle = "#3c3f46"; c.lineWidth = 1.5; c.stroke();
      c.fillStyle = mix(p.accent, th.bg, 0.4); lvCircle(c, P.x - ux * 17, P.y - uy * 17, 8); c.fill();  // противовес
      c.strokeStyle = p.accent; c.lineWidth = 4;
      c.beginPath(); c.moveTo(P.x - ux * 10, P.y - uy * 10); c.lineTo(N.x - up * ux, N.y - up); c.stroke();
      c.save(); c.translate(N.x - up * ux, N.y - up); lvRot(c, ang); c.fillStyle = p.accent; lvRR(c, -4, -5, 15, 10, 2); c.fill(); c.restore();
      c.fillStyle = p.accent; lvCircle(c, P.x, P.y, 5); c.fill();
      c.lineCap = "butt";
      lvFont(c, 22, 700); lvFit(c, st.title, 16, 216, 208, p.color);
      const tm = st.playing ? fmtTime(st.pos) : "пауза";
      lvFont(c, 18, 500); const tmW = c.measureText(tm).width;
      lvText(c, tm, 224, 236, th.muted, "right");
      lvFit(c, st.artist || st.album || "", 16, 236, 200 - tmW, lvReadable(cols[1], 0.6));
      const sharp = [b.r(0, 196, LV, 44)];
      const lifting = mem.lift !== tl, spinning = mem.w > 0;
      if (spinning || lifting) return lvRet(42, { until: st.now + 500, fps: 24, rect: lifting ? b.r(80, 14, 152, 186) : b.r(84, 60, 72, 72) }, sharp);
      return lvRet(st.playing ? lvToSec(st.now) : 60000, null, sharp);
    },
  },
  {
    id: "tape", name: "Кассета",
    params: [{ key: "color", type: "color", label: "Цвет исполнителя", theme: "fg" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // лента перематывается с левой катушки на правую по ходу трека; скорость ленты постоянна, поэтому пустеющая
      // катушка крутится всё быстрее. Двигаются только втулки в окошке
      if (st.mode !== "play") return lvMediaIdle(c, st, th, W, H);
      const b = lvEnter(c, W, H), cols = lvCoverPal(mem, st, th), dt = lvDt(mem, st.now);
      const HUB = 11, FULL = 36, V = 20, f = st.dur > 0 ? lvClamp(st.pos / st.dur) : 0.5, A = FULL * FULL - HUB * HUB;
      const r1 = Math.sqrt(HUB * HUB + A * (1 - f)), r2 = Math.sqrt(HUB * HUB + A * f);
      mem.a1 = (mem.a1 ?? 0) + (st.playing ? (V / r1) * dt : 0); mem.a2 = (mem.a2 ?? 0) + (st.playing ? (V / r2) * dt : 0);
      const edge = mix(th.card, th.fg, 0.12), ink = "#1f1b2a", paper = mix(cols[1], "#f1ede6", 0.84);
      lvRR(c, 8, 12, 224, 146, 12); c.fillStyle = th.card; c.fill(); c.strokeStyle = edge; c.lineWidth = 1.5; c.stroke();
      c.fillStyle = edge; for (const [x, y] of [[18, 22], [222, 22], [18, 148], [222, 148]]) { lvCircle(c, x, y, 3); c.fill(); }
      lvRR(c, 22, 22, 196, 100, 6); c.fillStyle = paper; c.fill();  // наклейка цветов обложки
      cols.forEach((col, i) => { c.fillStyle = col; c.fillRect(22, 104 + i * 5, 196, 5); });
      lvSerif(c, 20, 600); lvFit(c, st.title, 34, 46, 172, ink);
      c.fillStyle = rgba(ink, 0.25); c.fillRect(34, 52, 172, 1);
      lvSerif(c, 18); lvText(c, "A", 30, 98, rgba(ink, 0.7));
      const reel = (x, y, r, a) => {
        c.fillStyle = "#3b2619"; lvCircle(c, x, y, r); c.fill();
        c.fillStyle = "#ece8df"; lvCircle(c, x, y, HUB); c.fill();
        c.fillStyle = "#0a0a0c"; lvCircle(c, x, y, 5.5); c.fill();
        c.save(); c.translate(x, y); lvRot(c, a);
        for (let i = 0; i < 6; i++) { lvRot(c, LV_TAU / 6); c.fillRect(-1.5, 5, 3, 4); }
        c.restore();
      };
      c.save(); lvRR(c, 56, 58, 128, 40, 20); c.fillStyle = "#0a0a0c"; c.fill(); c.clip();
      reel(84, 78, r1, mem.a1); reel(156, 78, r2, mem.a2);
      c.fillStyle = "rgba(255,255,255,0.06)"; c.beginPath(); c.moveTo(70, 58); c.lineTo(96, 58); c.lineTo(76, 98); c.lineTo(50, 98); c.fill();
      c.restore();
      c.strokeStyle = edge; c.lineWidth = 1.5; lvRR(c, 56, 58, 128, 40, 20); c.stroke();
      c.fillStyle = mix(th.card, th.fg, 0.06); c.beginPath(); c.moveTo(58, 158); c.lineTo(68, 134); c.lineTo(172, 134); c.lineTo(182, 158); c.fill();
      c.fillStyle = th.bg; for (const x of [92, 148]) { lvCircle(c, x, 147, 4); c.fill(); }
      const tm = fmtTime(st.pos);
      lvFont(c, 18, 500); const tmW = c.measureText(tm).width;
      lvText(c, tm, 226, 186, th.muted, "right");
      lvFont(c, 20, 700); lvFit(c, st.artist || " ", 14, 186, 200 - tmW, p.color);
      lvFont(c, 18, 500); lvFit(c, st.album || "", 14, 210, 212, th.muted);
      lvMediaBar(c, st, th, cols, 14, 224, 212, 3);
      const sharp = [b.r(0, 166, LV, 74)];
      if (st.playing) return lvRet(50, { until: st.now + 1000, fps: 20, rect: b.r(56, 58, 128, 40) }, sharp);
      return lvRet(60000, null, sharp);
    },
  },
  {
    id: "spectrum", name: "Спектр",
    params: [COVER_PROC, { key: "color", type: "color", label: "Цвет названия", theme: "fg" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // 16 светодиодных столбиков цветов обложки: быстрый рост, мягкий спад, пики падают с ускорением. Уровни звука —
      // data.media.bands (16 чисел 0..1); пока их нет — спокойная волна, пока играет (не притворяется звуком)
      if (st.mode !== "play") return lvMediaIdle(c, st, th, W, H);
      const b = lvEnter(c, W, H), cols = lvCoverPal(mem, st, th), dt = lvDt(mem, st.now), real = !!st.bands;
      const SEGN = 17, SH = 5, SG = 1, BW = 10, BG = 3, X0 = 16, BASE = 200;
      if (mem.segKey !== cols.join()) {
        mem.segKey = cols.join();
        mem.seg = Array.from({ length: SEGN }, (_, j) => { const f = j / (SEGN - 1); return lvReadable(f < 0.5 ? mix(cols[2], cols[0], f * 2) : mix(cols[0], cols[1], (f - 0.5) * 2), 0.42); });
      }
      mem.lv ??= new Array(16).fill(0); mem.pk ??= new Array(16).fill(0); mem.pv ??= new Array(16).fill(0); mem.ph ??= new Array(16).fill(0);
      const t = st.now / 1000;
      drawCover(c, mem, st, th, p.proc, 16, 14, 58, 58, 8);
      lvFont(c, 20, 700); lvFit(c, st.title, 86, 32, 138, p.color);
      lvFont(c, 18, 500); lvFit(c, st.artist || st.album || " ", 86, 54, 138, lvReadable(cols[1], 0.6));
      lvFit(c, st.dur > 0 ? `${fmtTime(st.pos)} / ${fmtTime(st.dur)}` : fmtTime(st.pos), 86, 74, 138, th.muted);
      let moving = false;
      for (let i = 0; i < 16; i++) {
        const target = !st.playing ? 0 : real ? st.bands[i] : 0.18 + 0.42 * (0.5 + 0.5 * Math.sin(t * 2.4 - i * 0.42)) * (0.75 + 0.25 * Math.sin(t * 0.9));
        mem.lv[i] = target > mem.lv[i] ? target : Math.max(target, mem.lv[i] - 1.6 * dt);
        if (mem.lv[i] >= mem.pk[i]) { mem.pk[i] = mem.lv[i]; mem.pv[i] = 0; mem.ph[i] = 0.25; }
        else if ((mem.ph[i] -= dt) <= 0) { mem.pv[i] += 2.4 * dt; mem.pk[i] = Math.max(mem.lv[i], mem.pk[i] - mem.pv[i] * dt); }
        if (mem.lv[i] < 0.004 && mem.pk[i] < 0.004) mem.lv[i] = mem.pk[i] = 0; else moving = true;
        const lit = Math.round(mem.lv[i] * SEGN), pk = Math.min(SEGN - 1, Math.round(mem.pk[i] * SEGN)), x = X0 + i * (BW + BG);
        for (let j = 0; j < SEGN; j++) {
          c.fillStyle = j < lit ? mem.seg[j] : j === pk && pk > 0 ? th.fg : th.dim;
          c.fillRect(x, BASE - (j + 1) * (SH + SG), BW, SH);
        }
        for (let j = 0; j < Math.min(3, lit); j++) {  // отражение
          c.fillStyle = rgba(mem.seg[j], [0.28, 0.14, 0.06][j]);
          c.fillRect(x, BASE + 2 + j * (SH + SG), BW, SH);
        }
      }
      lvMediaBar(c, st, th, cols, 16, 226, 208, 3);
      const sharp = [b.r(80, 12, 160, 70)];
      if (moving || st.playing) return lvRet(real ? 33 : 66, { until: st.now + 500, fps: real ? 30 : 15, rect: b.r(X0, 96, 208, 126) }, sharp);
      return lvRet(60000, null, sharp);
    },
  },
  {
    id: "karaoke", name: "Караоке",
    params: [COVER_PROC, { key: "color", type: "color", label: "Цвет непройденных букв", theme: "muted" }],
    period: mediaPeriod,
    draw(c, st, p, th, W, H, mem) {
      // название крупно, заливка цветом обложки ползёт по буквам с прогрессом трека. Смена трека: обложка
      // переворачивается, буквы старого названия улетают, нового — падают по одной (~1,5 с), потом снова покой
      if (st.mode !== "play") return lvMediaIdle(c, st, th, W, H);
      const b = lvEnter(c, W, H), cols = lvCoverPal(mem, st, th), key = `${st.title}\u0001${st.artist}`;
      const fill = st.dur > 0 ? lvClamp(st.pos / st.dur) : 0, acc = lvReadable(cols[1], 0.62);
      if (mem.key !== undefined && mem.key !== key) { mem.prev = { L: mem.L, cover: mem.cover, cols: mem.cols, fill: mem.fill }; mem.chAt = st.now; }
      if (mem.key !== key) { mem.key = key; mem.L = lvTitleLayout(c, st.title); }
      mem.cover = st.cover; mem.cols = cols; mem.fill = fill;
      const k = mem.chAt === undefined ? Infinity : st.now - mem.chAt, L = mem.L, prev = mem.prev;
      const total = L.lines.reduce((s, l) => s + [...l].length, 0), stag = Math.min(24, 700 / Math.max(1, total));
      const ptotal = prev ? prev.L.lines.reduce((s, l) => s + [...l].length, 0) : 0;
      const END = Math.max(600, 380 + total * stag + 420, 260 + ptotal * 9);
      // обложка: переворот 0–600 мс
      const flip = lvClamp(k / 600), sx = Math.abs(Math.cos(lvInOut(flip) * Math.PI)), old = flip < 0.5 && prev;
      if (flip >= 1) drawCover(c, mem, st, th, p.proc, 16, 16, 96, 96, 10);
      else {
        c.save(); c.translate(64, 64); c.scale(Math.max(0.02, sx), 1);
        if (old) {
          lvRR(c, -48, -48, 96, 96, 10); c.fillStyle = prev.cols[0]; c.fill();
          if (prev.cover) { c.clip(); try { c.drawImage(prev.cover, -48, -48, 96, 96); } catch { /* обложку уже закрыли */ } }
        } else drawCover(c, mem, st, th, p.proc, -48, -48, 96, 96, 10);
        c.fillStyle = `rgba(0,0,0,${(1 - sx) * 0.6})`; lvRR(c, -48, -48, 96, 96, 10); c.fill();
        c.restore();
      }
      // правая колонка въезжает 200–600 мс
      const kc = k === Infinity ? 1 : lvOut3((k - 200) / 400);
      c.save(); c.globalAlpha = kc; c.translate(0, (1 - kc) * 10);
      lvFont(c, 20, 700);  // слово шире колонки — мельче, а не перенос посреди слова
      if (Math.max(0, ...clean(st.artist).split(" ").map((w) => c.measureText(w).width)) > 100) lvFont(c, 18, 700);
      c.fillStyle = acc; c.textAlign = "left";
      wrapText(c, st.artist || " ", 100, 2).forEach((l, i) => c.fillText(l, 124, 32 + i * 22));
      lvFont(c, 18, 500); c.fillStyle = th.muted;
      wrapText(c, st.album, 100, 2).forEach((l, i) => c.fillText(l, 124, 80 + i * 20));
      lvFit(c, st.dur > 0 ? `${fmtTime(st.pos)} / ${fmtTime(st.dur)}` : fmtTime(st.pos), 124, 118, 104, th.fg);
      c.restore();
      if (prev && k < END) lvKaraoke(c, prev.L, prev.fill, Infinity, k, acc, p.color);
      lvKaraoke(c, L, fill, prev ? k : Infinity, -Infinity, acc, p.color);
      const sharp = [b.r(118, 10, 122, 116)];
      if (k < END) return lvRet(42, { until: mem.chAt + END, fps: 24, rect: b.r(0, 0, LV, LV) }, sharp);
      if (!st.playing) return lvRet(60000, null, sharp);
      lvFont(c, L.px, 800);
      const tw = L.lines.reduce((s, l) => s + c.measureText(l).width, 0);  // заливка подрастает на пиксель
      return lvRet(Math.min(lvToSec(st.now), lvClamp(st.dur * 1000 / Math.max(1, tw), 100, 1000)), null, sharp);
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

/** Уведомление важное: помечено важным (n.important — от скрипта, /api/notify) или в приложении, заголовке или тексте
 *  есть одно из слов (без учёта регистра). */
export function isImportant(n, words) {
  if (n.important === true) return true;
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
    return { app: clean(n.app || n.appId, 60), appId: String(n.appId || ""), title: title || body, body: title ? body : "", time: +n.time || +n.recv || now,
      recv: +n.recv || 0, important: n.important === true };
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

/** Слова «важного» по умолчанию — как у правил «Динамических уведомлений». */
const LV_WORDS = "срочно, важно, позвони, звонок, urgent";

/** Карточка «Стопки»: d — глубина (0 — передняя, < 0 — ещё падает сверху, > 1 — видна краем), k — мс с прихода. */
function lvPileCard(c, th, p, n, d, now, k) {
  const X = 12, Y0 = 14, CW = 216, CH = 168, col = lvAppColor(n), bg = mix(col, th.bg, 0.84);
  const y = d < 0 ? Y0 + d * 210 : Y0 + d * 9, sc = d < 0 ? 1 : 1 - d * 0.05, w = CW * sc, x = X + (CW - w) / 2;
  lvRR(c, x, y, w, CH, 16); c.fillStyle = bg; c.fill();
  if (d > 1.05) { c.fillStyle = rgba("#000000", Math.min(0.7, (d - 1) * 0.3 + 0.25)); c.fill(); return; }
  const imp = isImportant(n, keywords(LV_WORDS));
  c.save(); lvRR(c, x, y, w, CH, 16); c.clip();
  c.fillStyle = rgba(col, 0.7); c.fillRect(x, y, w, 2);
  lvGlyph(c, n, x + 22, y + 22, 9);
  lvFont(c, 18, 500);
  const ago = imp ? "важное" : lvAgo(now - n.time), aw = c.measureText(ago).width;
  lvText(c, ago, x + w - 16, y + 28, imp ? th.danger : th.muted, "right");
  lvFont(c, 18, 700); lvFit(c, n.app || "Уведомление", x + 38, y + 28, Math.max(20, w - 38 - aw - 26), lvReadable(col, 0.6));
  drawBadge(c, th, x + 38, y + 68, 22, n, whoOf(n), col, "icon");
  lvFont(c, 22, 700); lvFit(c, n.title || n.app || "Уведомление", x + 70, y + 76, w - 86, p.color);
  if (p.body !== false && n.body) {
    lvFont(c, 18, 500); c.fillStyle = mix(p.color, th.bg, 0.15); c.textAlign = "left";
    wrapText(c, n.body, w - 32, p.lines || 2).forEach((l, i) => c.fillText(l, x + 16, y + 110 + i * 20));
  }
  if (d > 0) { c.fillStyle = rgba("#000000", d * 0.45); c.fillRect(x, y, w, CH); }
  c.restore();
  if (imp && d < 0.5) {  // важное: обводка пульсирует первые 3 с после прихода, потом горит ровно
    const a = k < 3000 ? 0.55 + 0.45 * Math.cos((k / 1000) * LV_TAU * 1.2) : 0.8;
    lvRR(c, x + 1, y + 1, w - 2, CH - 2, 15); c.strokeStyle = rgba(th.danger, lvClamp(a)); c.lineWidth = 2; c.stroke();
  }
}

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
    id: "urgent", name: "Важное",
    params: [HOLD,
      { key: "words", type: "text", label: "Слова (через запятую)", def: LV_WORDS },
      SHOW_BODY,
      { key: "color", type: "color", label: "Цвет текста", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет «важного» и колец", theme: "danger" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // только важные (слова из списка или n.important от скрипта): весь экран, аватар выпрыгивает, кольца «звонка»
      // первые ≤10 с; через «Держать на экране» — галочка «прочитано», текст уходит, остаются часы и счётчик за сегодня
      if (st.mode !== "ok" || !st.allowed) { notifyIdle(c, st, th, W, H); return lvRet(lvToMin(st.now)); }
      const words = keywords(p.words), hot = st.items.filter((x) => isImportant(x, words)), n = hot[0], now = st.now;
      const day = new Date(now).toDateString(), today = hot.filter((x) => new Date(x.time).toDateString() === day).length;
      const R = p.hold * 1000, k = n?.recv ? now - n.recv : Infinity, red = p.$motion === "reduced", END = R + 1700;
      if (!n || k >= END) {
        placeholder(c, st, th, W, H, words.length ? "Важных нет" : "Слова не заданы", `Важных сегодня: ${today}`, p.accent, true);
        return lvRet(lvToMin(now));
      }
      const b = lvEnter(c, W, H), X = 120, Y = 84, col = lvAppColor(n), RING = Math.min(R, 10000);
      const ke = red ? Infinity : k, gone = red ? 0 : lvIn3((k - R - 1200) / 500), enter = ke === Infinity ? 1 : lvSpring(ke, 2.2, 0.45);
      const readK = lvClamp((k - R) / (red ? 1 : 700)), tk = (d) => (ke === Infinity ? 1 : lvOut3((ke - d) / 350));
      c.save(); c.globalAlpha = 1 - gone; c.translate(0, -gone * 20);
      if (!red && k > 300 && k < RING) lvRipples(c, X, Y, 38, 78, k - 300, 1800, 3, p.accent, 2, 0.55);
      const r = 36 * enter;
      if (r > 0.5) drawBadge(c, th, X, Y, r, n, whoOf(n), mix(col, th.bg, readK * 0.5), "initials");
      if (readK > 0) {  // галочка «прочитано»
        const ok = th.accent2;
        c.fillStyle = rgba("#000000", 0.35 * readK); lvCircle(c, X, Y, r); c.fill();
        c.strokeStyle = ok; c.lineWidth = 3; c.beginPath(); c.arc(X, Y, r + 4, -Math.PI / 2, -Math.PI / 2 + LV_TAU * lvOut3(readK)); c.stroke();
        const ck = red ? 1 : lvOut3((k - R - 300) / 350);
        if (ck > 0) {
          const p1 = [X - 13, Y + 1], p2 = [X - 4, Y + 10], p3 = [X + 14, Y - 9];
          c.lineWidth = 5; c.lineCap = "round"; c.lineJoin = "round"; c.strokeStyle = "#ffffff";
          c.beginPath(); c.moveTo(...p1);
          if (ck < 0.4) c.lineTo(lvLerp(p1[0], p2[0], ck / 0.4), lvLerp(p1[1], p2[1], ck / 0.4));
          else { c.lineTo(...p2); c.lineTo(lvLerp(p2[0], p3[0], (ck - 0.4) / 0.6), lvLerp(p2[1], p3[1], (ck - 0.4) / 0.6)); }
          c.stroke(); c.lineCap = "butt"; c.lineJoin = "miter";
        }
      }
      c.globalAlpha = (1 - gone) * tk(150);
      lvFont(c, 18, 700);
      const head = ellipsize(c, readK > 0.5 ? "прочитано" : `важное · ${n.app || "уведомление"}`, 190), hw = c.measureText(head).width, hx = 120 - (hw + 24) / 2;
      lvGlyph(c, n, hx + 9, 21, 9);
      lvText(c, head, hx + 24, 27, readK > 0.5 ? th.muted : p.accent);
      const body = p.body && n.body;
      c.globalAlpha = (1 - gone) * tk(250); lvFont(c, 26, 800); c.fillStyle = mix(p.color, th.muted, readK); c.textAlign = "center";
      wrapText(c, n.title || n.app || "Важное", 216, body ? 1 : 2).forEach((l, i) => c.fillText(l, X, 154 + i * 30 + (1 - tk(250)) * 8));
      if (body) {
        c.globalAlpha = (1 - gone) * tk(350); lvFont(c, 18, 500); c.fillStyle = mix(mix(p.color, th.muted, 0.2), th.dim, readK);
        wrapText(c, n.body, 204, 3).forEach((l, i) => c.fillText(l, X, 182 + i * 21 + (1 - tk(350)) * 8));
      }
      c.restore();
      if (!red && k < 1000) return lvRet(33, { until: n.recv + 1000, fps: 30, rect: b.r(0, 0, LV, LV) });
      if (!red && k >= R) return lvRet(33, { until: n.recv + END, fps: 30, rect: b.r(0, 0, LV, LV) });
      if (!red && k < RING) return lvRet(50, { until: n.recv + RING, fps: 20, rect: b.r(36, 0, 168, 166) }, [b.r(0, 130, LV, 110)]);
      return lvRet(Math.max(15, Math.min(n.recv + R - now, red && k >= R ? n.recv + END - now : Infinity)), null, [b.r(0, 0, LV, LV)]);
    },
  },
  {
    id: "pile", name: "Стопка",
    params: [SHOW_BODY,
      { key: "lines", type: "select", label: "Строк текста", options: [[1, "1"], [2, "2"], [3, "3"]], def: 2 },
      { key: "color", type: "color", label: "Цвет заголовка и текста", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет «ещё N»", theme: "accent" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem = {}) {
      // свежее уведомление падает сверху на пружине и задвигает прежние назад (видны краями); важное — обводка
      // цвета danger, первые 3 с пульсирует. Движение ~1 с на приход, потом кадр стоит
      if (st.mode !== "ok" || !st.items?.length) { notifyIdle(c, st, th, W, H, "Нет уведомлений"); return lvRet(lvToMin(st.now)); }
      const b = lvEnter(c, W, H), items = st.items, n0 = items[0], DROP = lvSettle(1.7, 0.42);
      const k = n0.recv && p.$motion !== "reduced" ? st.now - n0.recv : Infinity, a = k === Infinity ? 1 : lvSpring(k, 1.7, 0.42);
      for (let j = Math.min(3, items.length - 1); j >= 0; j--) lvPileCard(c, th, p, items[j], j - 1 + a, st.now, j === 0 ? k : Infinity);
      const more = items.length - 1;
      if (more > 0) {
        lvFont(c, 18, 500);
        const s = `ещё ${more > 99 ? "99+" : more}`;
        lvText(c, s, 16, 232, p.accent);
        let x = 16 + c.measureText(s).width + 14;
        for (const n of [...new Map(items.slice(1).map((x) => [x.app, x])).values()].slice(0, 4)) { lvGlyph(c, n, x, 226, 6); x += 16; }
      }
      const sharp = [b.r(0, 210, LV, 30)];
      const pulse = isImportant(n0, keywords(LV_WORDS)) && k < 3000;
      if (k < Math.max(DROP, pulse ? 3000 : 0)) return lvRet(33, { until: n0.recv + Math.max(DROP, pulse ? 3000 : 0), fps: 30, rect: b.r(0, 0, LV, 206) }, sharp);
      return lvRet(Math.max(50, 60000 - ((st.now - n0.time) % 60000) + 15), null, sharp);
    },
  },
  {
    id: "chronicle", name: "Хроника",
    params: [{ ...HOLD, label: "Новыми считать, с", def: 30 },
      { key: "color", type: "color", label: "Цвет заголовков", theme: "fg" },
      { key: "accent", type: "color", label: "Цвет счётчика", theme: "fg" }],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem = {}) {
      // лента на линии времени: новое раздвигает список, аватар выпрыгивает с кольцом цвета приложения. Когда
      // уведомления затихли на «Новыми считать», «прочитано» идёт волной сверху вниз: точки гаснут, текст тускнеет
      if (st.mode !== "ok" || !st.items?.length) { notifyIdle(c, st, th, W, H, "Нет уведомлений"); return lvRet(lvToMin(st.now)); }
      const b = lvEnter(c, W, H), items = st.items, n0 = items[0], red = p.$motion === "reduced", now = st.now;
      const IH = 46, TOP = 50, LX = 26, R0 = n0.recv ? n0.recv + p.hold * 1000 : -Infinity;
      const kA = n0.recv && !red ? now - n0.recv : Infinity, open = kA === Infinity ? 1 : lvOut3(kA / 420);
      const isNew = (i) => items[i].recv > 0 && n0.recv - items[i].recv < 600000;
      const readAt = (i) => (red ? (now >= R0 ? 1 : 0) : lvClamp((now - R0 - i * 320) / 380));
      const rk = (i) => (isNew(i) ? readAt(i) : 1);
      const fresh = items.map((_, i) => i).filter(isNew), unread = fresh.filter((i) => rk(i) < 0.5).length;
      if (mem.cnt !== unread) { mem.prev = mem.cnt ?? unread; mem.at = mem.cnt === undefined ? -Infinity : now; mem.cnt = unread; }
      lvFont(c, 18, 500); lvText(c, `${P2(st.H)}:${P2(st.M)}`, 224, 32, th.muted, "right");
      if (unread > 0) {
        lvFont(c, 32, 800); c.fillStyle = p.accent; c.textAlign = "left";
        const s = String(unread), w = c.measureText(s).width;
        lvRoll(c, String(mem.prev), s, red ? 1 : (now - mem.at) / 300, 16, 34, 32);
        lvSerif(c, 20); lvText(c, unread === 1 ? "новое" : "новых", 16 + w + 8, 33, th.muted);
      } else { lvSerif(c, 22); lvText(c, "Всё прочитано", 16, 33, th.muted); }
      c.fillStyle = th.dim; c.fillRect(LX - 1, TOP, 2, LV - TOP);
      for (let i = 0; i < 5; i++) {
        const n = items[i];
        if (!n) break;
        const y = TOP + (i === 0 ? (open - 1) * 8 : open * IH + (i - 1) * IH);
        if (y + 42 > LV) break;  // только строки, что видны целиком
        const r = rk(i), col = lvAppColor(n), first = i === 0 && kA !== Infinity;
        c.save();
        if (first) c.globalAlpha = lvClamp((kA - 120) / 260);
        const ay = y + 17, ar = first ? 15 * lvSpring(kA - 60, 2.6, 0.4) : 15;
        if (first && kA < 900) lvRipples(c, LX, ay, 15, 30, kA, 900, 1, col, 2, 0.8 * (1 - kA / 900));
        c.fillStyle = th.bg; lvCircle(c, LX, ay, ar + 3); c.fill();
        if (ar > 0.5) drawBadge(c, th, LX, ay, ar, n, whoOf(n), col, "icon");
        const ago = lvAgo(now - n.time), agoX = 224 - 14 * (1 - lvOut3(r));
        lvFont(c, 18, 500); const agoW = c.measureText(ago).width;
        lvText(c, ago, agoX, y + 18, th.muted, "right");
        lvFont(c, 20, 700); lvFit(c, n.title || n.app || "Уведомление", 48, y + 18, Math.max(20, agoX - agoW - 8 - 48), mix(p.color, th.muted, r));
        if (r < 1) { c.fillStyle = col; lvCircle(c, 219, y + 12, 4 * (1 - lvIn3(r))); c.fill(); }
        lvFont(c, 18, 500); lvFit(c, n.body || n.app || "", 48, y + 39, 180, mix(mix(p.color, th.muted, 0.35), mix(th.muted, th.bg, 0.3), r));
        c.restore();
      }
      const waveEnd = R0 + fresh.length * 320 + 680;
      if (kA < 1000) return lvRet(33, { until: n0.recv + 1000, fps: 30, rect: b.r(0, 0, LV, LV) });
      if (!red && now >= R0 && now < waveEnd) return lvRet(33, { until: waveEnd, fps: 30, rect: b.r(0, 0, LV, LV) });
      return lvRet(Math.max(15, Math.min(lvToMin(now), now < R0 ? R0 - now : Infinity)), null, [b.r(0, 0, LV, LV)]);
    },
  },
  {
    id: "orbs", name: "Значки",
    params: [
      { key: "span", type: "select", label: "Считать", options: [["today", "за сегодня"], ["hour", "за час"], ["all", "все"]], def: "today" },
      { key: "words", type: "text", label: "Важные — со словами (через запятую)", def: LV_WORDS },
      { ...HOLD, label: "Важное пульсирует, с", def: 30 },
      { key: "color", type: "color", label: "Цвет подписей", theme: "muted" }],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // уведомления по приложениям: размер круга — сколько их. Новое влетает аватаром снизу, круг «глотает» его
      // с отскоком, цифра прокручивается; у важного расходятся кольца, пока оно свежее
      if (st.mode !== "ok" || !st.allowed) { notifyIdle(c, st, th, W, H); return lvRet(lvToMin(st.now)); }
      const now = st.now, day = new Date(now).toDateString(), words = keywords(p.words);
      const list = st.items.filter((n) => p.span === "all" || (p.span === "hour" ? now - n.time < 3600000 : new Date(n.time).toDateString() === day));
      const by = new Map();
      for (const n of list) {
        const g = by.get(n.app) ?? { app: n.app, n, count: 0, imp: 0 };
        g.count++;
        if (n.recv && isImportant(n, words)) g.imp = Math.max(g.imp, n.recv);
        by.set(n.app, g);
      }
      if (!by.size) { notifyIdle(c, st, th, W, H, p.span === "today" ? "Сегодня уведомлений нет" : "Нет уведомлений"); return lvRet(lvToMin(now)); }
      const b = lvEnter(c, W, H), groups = [...by.values()].sort((x, y) => y.count - x.count).slice(0, 4), n0 = list[0], FLY = 450, red = p.$motion === "reduced";
      const POS = [[[120, 96]], [[70, 96], [170, 96]], [[72, 74], [170, 68], [120, 150]], [[72, 72], [170, 66], [166, 146], [70, 152]]][groups.length - 1];
      const rad = (n) => (n <= 0 ? 7 : Math.min(36, 15 + 6 * Math.sqrt(n)));
      const kA = n0.recv && !red ? now - n0.recv : Infinity;
      let ring = null;
      groups.forEach((g, i) => {
        const [x, y] = POS[i], last = g.app === n0.app, msEv = last ? kA - FLY : Infinity, prevCnt = last && msEv < 600 ? g.count - 1 : g.count;
        const r = lvLerp(rad(prevCnt), rad(g.count), lvOut3(msEv / 350)) + lvBounce(msEv) * 6, col = vividOf(g.app);
        const imp = g.imp && now - g.imp < p.hold * 1000;
        if (imp) {
          if (!red) lvRipples(c, x, y, r, r + 16, now, 1500, 2, th.danger, 2, 0.7);
          ring = { x, y, r, until: g.imp + p.hold * 1000 };
        }
        c.fillStyle = col; lvCircle(c, x, y, r); c.fill();
        if (imp) { c.strokeStyle = th.danger; c.lineWidth = 2; lvCircle(c, x, y, r + 2); c.stroke(); }
        if (r > 12) {
          const s = g.count > 99 ? "99+" : String(g.count), ps = prevCnt > 99 ? "99+" : String(prevCnt);
          lvFont(c, Math.min(r * 0.82, (r * 1.6) / Math.max(1, s.length * 0.6)), 800); c.fillStyle = "#000000"; c.textAlign = "center";
          lvRoll(c, ps, s, msEv / 300, x, y + r * 0.29, r * 0.82);
        }
        lvFont(c, 18, 600); lvFit(c, g.app || "Уведомление", x, Math.min(212, y + rad(g.count) + 20), groups.length > 1 ? 96 : 200, p.color, "center");
        if (last && kA >= 0 && kA < FLY) {  // летящий аватар
          const f = kA / FLY, fx = lvLerp(120, x, lvInOut(f)), fy = lvLerp(250, y, lvInOut(f)) - Math.sin(f * Math.PI) * 30;
          drawAvatar(c, th, fx, fy, lvLerp(14, 8, f), whoOf(n0), col);
        }
      });
      drawAvatar(c, th, 22, 225, 9, whoOf(n0), vividOf(n0.app));
      lvFont(c, 18, 700); const who = `${whoOf(n0)}: `, ww = Math.min(120, c.measureText(who).width);
      lvFit(c, who, 36, 231, 120, th.fg);
      lvFont(c, 18, 500); lvFit(c, n0.body || n0.title || "", 36 + ww, 231, Math.max(10, 190 - ww), th.muted);
      const sharp = [b.r(0, 212, LV, 28)];
      if (kA < FLY + 900) return lvRet(33, { until: n0.recv + FLY + 900, fps: 30, rect: b.r(0, 0, LV, 212) }, sharp);
      if (ring && !red) return lvRet(50, { until: ring.until, fps: 20, rect: b.r(ring.x - ring.r - 20, ring.y - ring.r - 20, 2 * ring.r + 40, 2 * ring.r + 40) }, sharp);
      return lvRet(lvToMin(now), null, sharp);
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
  { key: "anim", type: "bool", label: "Появляется и уходит плавно", def: true },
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

// Появление — POP_IN мс на пружине (popSpring: с лёгким перелётом, к POP_IN ровно 1), уход — POP_OUT мс с ускорением.
// view.k — доля пути 0..1 (монотонно, 1 — на месте; на уходе убывает), view.s — смещение пружины (с перелётом, до ~1,09).
// Пока идут появление, уход или новое в группе «×N», Popups.next отдаёт кадры через POP_FRAME мс (~30 кадров/с); пока
// уведомление читают, меняется только полоска оставшегося времени — шаг, когда она укоротилась на пиксель шкалы 240.
export const POP_IN = 420, POP_OUT = 280, POP_FRAME = 33;
const POP_BAR_PX = 240;
/** Смещение пружины выезда через t мс: 0 — за краем, 1 — на месте; в середине — перелёт до ~1,09; с POP_IN — ровно 1. */
export function popSpring(t) {
  if (!(t > 0)) return 0;
  if (t >= POP_IN) return 1;
  const s = lvSpring(t, 2.6, 0.6), w = lvClamp((t - POP_IN * 0.75) / (POP_IN * 0.25)) ** 2;  // последняя четверть — точно к 1
  return s + (1 - s) * w;
}
/** Доля пути выезда через t мс: 0..1, монотонно, ровно 1 с POP_IN (для Scene: k < 1 — переход). */
export const popEase = (t) => (t >= POP_IN ? 1 : t > 0 ? 1 - (1 - t / POP_IN) ** 3 : 0);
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
      same.older = [same.n, ...(same.older ?? [])].slice(0, 2);  // для «Группы ×N»: прежние уходят в стопку
      Object.assign(same, { n, count: same.count + 1, hot: same.hot || hot, dur: Math.max(same.dur, dur), upd: now });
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

  _show(x, now) { x.shown = now; x.upd = now; x.until = now + x.dur; this.cur = x; }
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

  /** Что рисовать на момент now или null: {n, count, more (ждут в очереди), hot, test, k (доля пути 0..1: 1 — на месте),
   *  s (смещение пружины, с перелётом), phase ("in" | "read" | "out"), out (доля ухода 0..1), t (мс с начала показа),
   *  since (мс с последнего «×N»), older (прежние уведомления группы, до двух), left (доля оставшегося времени),
   *  progress, dur, now}. */
  view(now, r) {
    const x = this.tick(now);
    if (!x) return null;
    const end = this._end(x), t = now - x.shown, out = r.anim ? lvClamp((now - (end - POP_OUT)) / POP_OUT) : 0;
    let k = 1, s = 1, phase = "read";
    if (out > 0) { k = s = 1 - lvIn3(out); phase = "out"; }
    else if (r.anim && t < POP_IN) { k = popEase(t); s = popSpring(t); phase = "in"; }
    return { n: privacyOf(x.n, r.privacy, now), count: x.count, more: this.queue.length, hot: x.hot, test: x.test, k, s, phase, out, t,
      since: now - (x.upd ?? x.shown), older: (x.older ?? []).map((o) => privacyOf(o, r.privacy, now)),
      left: Math.min(1, Math.max(0, (end - now) / Math.max(1, end - x.shown))), progress: r.progress, dur: end - x.shown, now };
  }

  /** Движение на момент now: {until, fps, kind: "transition"} — появление, уход или новое в группе; иначе null. */
  motion(now, r) {
    const x = this.tick(now);
    if (!x || !r.anim) return null;
    const end = this._end(x), upd = x.upd ?? x.shown;
    if (now >= end - POP_OUT) return { until: end, fps: 30, kind: "transition" };
    const until = Math.max(x.shown + POP_IN, upd + POP_IN);
    return now < until ? { until, fps: 30, kind: "transition" } : null;
  }

  /** Через сколько мс картинка изменится: кадр движения (POP_FRAME), шаг полоски, начало ухода, конец показа;
   *  null — ничего не показано. */
  next(now, r) {
    const x = this.tick(now);
    if (!x) return null;
    const end = this._end(x), t = now - x.shown;
    let ms = end - now;
    if (this.motion(now, r)) return Math.max(1, Math.min(ms, POP_FRAME));
    if (r.anim) ms = Math.min(ms, end - POP_OUT - now);
    if (r.progress) { const step = Math.max(POP_FRAME, Math.ceil((end - x.shown) / POP_BAR_PX)); ms = Math.min(ms, step - (t % step)); }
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

/** Скин на весь экран (cover) стоит на месте: сцену под ним можно не рисовать. Пока выезжает и уходит — рисовать:
 *  из-под него видна сцена. */
const popCovers = (v, skin) => !!v && !!skin?.cover && (v.phase ?? "read") === "read" && v.k >= 1;

// --- вид: скины всплывающих уведомлений ---
// draw(c, v, p, th, W, H): v — Popups.view (n уже почищено), рисует поверх уже нарисованной картинки. Фон под текстом
// сплошной: полупрозрачная плашка на видео в RGB565 и JPEG читалась бы плохо. cover — скин закрывает весь экран
// (картинку под ним можно не рисовать). Важное (v.hot) — цветом danger темы.

const popAccent = (v, p, th) => (v.hot ? th.danger : p.accent);
const slide = (v, d) => Math.round((1 - Math.min(1, v.s ?? v.k)) * d);  // сдвиг при выезде и уходе: 1 — на месте; перелёт пружины у края не виден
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

// Экран 1,3" (~261 ppi): поверх картинки уведомление читается, только если оно крупное. Поэтому все скины, кроме
// «Важного поверх», занимают от половины экрана до всего: отправитель — от 28 px, текст — от 22 px (подробности 18 px).
// Мелкие полоски и капсулы прежних скинов на плате не читались. Под карточкой — сплошной фон: полупрозрачная плашка
// на видео в RGB565 и JPEG читалась бы плохо. Пока уведомление читают, меняется только полоска (или кольцо) времени.

/** Цвет приложения, читаемый на подложке темы; важное — danger темы. */
const pvTint = (v, n, th) => (v.hot ? th.danger : lvReadable(lv565(lvAppColor(n)), th.bg === "#000000" ? 0.55 : 0));
/** Отправитель (или приложение, если текста нет). */
const pvWho = (n) => (n.body ? n.title : n.app) || n.app || "?";
/** Текст уведомления; у «только заголовок» его нет — тогда заголовок. */
const pvText = (n) => (n.body ? n.body : n.title) || "";
/** Самый крупный кегль от big до small (шаг 2), при котором text влезает в maxW × maxH не больше чем в maxLines строк;
 *  не влез и на small — на small с многоточием. {px, lines, lh}. */
function pvFitText(c, text, maxW, maxH, big, small, weight = 600, maxLines = 6, lead = 1.2) {
  for (let px = big; px >= small; px -= 2) {
    lvFont(c, px, weight);
    const lines = wrapText(c, text, maxW), lh = Math.round(px * lead);
    if (lines.length <= maxLines && lines.length * lh <= maxH) return { px, lines, lh };
  }
  lvFont(c, small, weight);
  const lh = Math.round(small * lead);
  return { px: small, lines: wrapText(c, text, maxW, Math.max(1, Math.min(maxLines, Math.floor(maxH / lh)))), lh };
}
/** Строка заголовка (отправитель): от big до small, затем многоточие. */
function pvTitle(c, s, x, y, maxW, big, small, col, align = "left") {
  let px = big;
  for (; px > small; px -= 2) { lvFont(c, px, 800); if (c.measureText(s).width <= maxW) break; }
  lvFont(c, px, 800); lvFit(c, s, x, y, maxW, col, align);
  return px;
}
/** Шапка карточки: значок (или инициалы) приложения, его имя цветом приложения и справа «×3 · ещё 2» / «только что». */
function pvHead(c, v, p, th, x, y, w, col) {
  const n = v.n, meta = popMeta(v);
  let tx = x;
  if (p.avatar !== "none") { drawBadge(c, th, x + 12, y - 6, 12, n, pvWho(n), lv565(lvAppColor(n)), p.avatar); tx = x + 32; }
  // имя приложения важнее: справа «×3 · ещё 2» или время — если влезают целиком; не влезло — только «×3» (имя тогда
  // с многоточием), а время не показывается
  lvFont(c, 18, 700);
  const aw = c.measureText(n.app).width, room = x + w - tx;
  lvFont(c, 18, 600);
  let m = meta, mw = c.measureText(m).width;
  if (aw + 12 + mw > room) { m = v.count > 1 ? `×${v.count}` : ""; mw = m ? c.measureText(m).width : 0; }
  if (m) lvText(c, m, x + w, y, th.muted, "right");
  lvFont(c, 18, 700);
  lvFit(c, n.app, tx, y, m ? room - mw - 12 : room, col);
}
/** Полоска оставшегося времени (шаг — целый пиксель). */
function pvBar(c, v, x, y, w, h, col, track) {
  if (!v.progress) return;
  if (track) { c.fillStyle = track; c.fillRect(x, y, w, h); }
  c.fillStyle = col; c.fillRect(x, y, Math.round(w * v.left), h);
}
/** Выезд и уход вдоль одной оси: 0 — на месте, 1 — за краем. Перелёт пружины даёт лёгкий «отскок». */
const pvOff = (v) => (v.phase === "out" ? lvIn3(v.out) : 1 - (v.s ?? v.k ?? 1));

export const POPUP_SKINS = [
  {
    id: "shade", name: "Шторка",
    params: [POP_AVATAR, POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // сверху опускается карточка во всю ширину — до трёх четвертей экрана, по высоте текста; внизу остаётся
      // видна сцена. Отправитель — до 30 px, текст — 22 px, до трёх строк
      const b = lvEnter(c, W, H, "top"), n = v.n, tint = pvTint(v, n, th), a = v.hot ? th.danger : p.accent;
      const title = pvWho(n), text = n.body;
      lvFont(c, 22, 500);
      const lines = text ? wrapText(c, text, 208, 3) : [];
      const Hc = Math.min(184, 52 + 38 + lines.length * 27 + 14), y = -Math.round(pvOff(v) * (Hc + 12));
      c.save(); c.translate(0, y);
      lvRR(c, 0, -40, LV, Hc + 40, 22); c.fillStyle = lv565(th.card); c.fill();
      c.fillStyle = lv565(a); c.fillRect(0, 0, LV, 4);  // кромка цвета: обычное — акцент, важное — danger
      pvHead(c, v, p, th, 16, 34, 208, tint);
      pvTitle(c, title, 16, 76, 208, 30, 24, p.color);
      c.fillStyle = mix(p.color, th.card, 0.12); c.textAlign = "left"; lvFont(c, 22, 500);
      lines.forEach((l, i) => c.fillText(l, 16, 104 + i * 27));
      pvBar(c, v, 16, Hc - 9, 208, 4, a, th.dim);
      c.restore();
      return { motion: { rect: b.r(0, 0, LV, 196) }, sharp: [b.r(0, 0, LV, Hc)] };
    },
  },
  {
    id: "strip", name: "Половина",
    params: [POP_POS, POP_AVATAR, POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // половина экрана у края — вторая половина сцены (часы, обложка) остаётся видна. Отправитель — 28 px,
      // текст — 22 px, две строки. Полоска времени — по кромке со стороны сцены
      const top = p.pos === "top", b = lvEnter(c, W, H, top ? "top" : "bottom"), n = v.n, tint = pvTint(v, n, th);
      const a = v.hot ? th.danger : p.accent, Hc = 124, off = Math.round(pvOff(v) * (Hc + 8));
      const y0 = top ? -off : LV - Hc + off;
      c.save(); c.translate(0, y0);
      lvRR(c, 0, top ? -40 : 0, LV, Hc + 40, 20); c.fillStyle = lv565(th.card); c.fill();
      if (top) c.fillRect(0, -40, LV, 40);
      pvHead(c, v, p, th, 16, 28, 208, tint);
      pvTitle(c, pvWho(n), 16, 62, 208, 28, 22, p.color);
      if (n.body) {
        c.fillStyle = mix(p.color, th.card, 0.12); c.textAlign = "left"; lvFont(c, 22, 500);
        wrapText(c, n.body, 208, 2).forEach((l, i) => c.fillText(l, 16, 89 + i * 26));
      }
      const by = top ? Hc - 4 : 0;
      c.fillStyle = lv565(th.dim); c.fillRect(0, by, LV, 4);
      pvBar(c, v, 0, by, LV, 4, a);
      if (!v.progress) { c.fillStyle = lv565(a); c.fillRect(0, by, LV, 4); }
      c.restore();
      const r = top ? b.r(0, 0, LV, Hc + 8) : b.r(0, LV - Hc - 8, LV, Hc + 8);
      return { motion: { rect: r }, sharp: [top ? b.r(0, 0, LV, Hc) : b.r(0, LV - Hc, LV, Hc)] };
    },
  },
  {
    id: "full", name: "Крупный текст", cover: true,
    params: [POP_AVATAR, POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // весь экран — под текст: кегль подбирается самый крупный, при котором сообщение влезает (44…22 px, до шести
      // строк). Короткое «Ты где?» — огромными буквами, длинное — мельче; не влезло и в 22 px — многоточие
      // (длинным — «Листание»). Выезжает снизу на весь экран
      const b = lvEnter(c, W, H), n = v.n, tint = pvTint(v, n, th), a = v.hot ? th.danger : p.accent;
      const y = Math.round(pvOff(v) * (LV + 8));
      c.save(); c.translate(0, y);
      lvFill(c, b, th.bg);
      c.fillStyle = lv565(a); c.fillRect(0, 0, LV, 4);
      // шапка: кто — крупно цветом приложения, справа «×N» / время
      const meta = popMeta(v);
      lvFont(c, 18, 600);
      const mw = Math.min(120, c.measureText(meta).width);
      lvFit(c, meta, 224, 34, mw, th.muted, "right");
      let tx = 16;
      if (p.avatar !== "none") { drawBadge(c, th, 30, 27, 14, n, pvWho(n), lv565(lvAppColor(n)), p.avatar); tx = 52; }
      pvTitle(c, n.body ? n.title : n.app, tx, 36, 224 - mw - 10 - tx, 26, 20, tint);
      const f = pvFitText(c, pvText(n), 208, 166, 44, 22, 700, 6, 1.18);
      const y0 = 54 + Math.round((166 - f.lines.length * f.lh) / 2) + f.px;
      lvFont(c, f.px, 700); c.fillStyle = p.color; c.textAlign = "left";
      f.lines.forEach((l, i) => c.fillText(l, 16, y0 + i * f.lh));
      pvBar(c, v, 0, LV - 4, LV, 4, a, th.dim);
      c.restore();
      return { motion: { rect: [0, 0, W, H] }, sharp: [b.r(0, 0, LV, LV)] };
    },
  },
  {
    id: "pager", name: "Листание", cover: true,
    params: [POP_AVATAR, POP_COLOR, POP_ACCENT, { key: "page", type: "range", label: "Страница, с (не меньше)", min: 2, max: 8, def: 3 }],
    draw(c, v, p, th, W, H) {
      // длинное сообщение — страницами по пять строк крупным кеглем 26 px: страница сменяется сама, новая въезжает
      // снизу (0,3 с, только область текста). Время показа делится на страницы, но не меньше «Страница, с»
      const b = lvEnter(c, W, H), n = v.n, tint = pvTint(v, n, th), a = v.hot ? th.danger : p.accent, L = 5, LH = 31;
      // влезает на одну страницу — как «Крупный текст»: самым крупным кеглем
      const fit = pvFitText(c, pvText(n), 208, L * LH, 44, 26, 600, L, 1.18);
      lvFont(c, 26, 600);
      const all = wrapText(c, pvText(n), 208), pages = all.length <= L ? 1 : Math.ceil(all.length / L);
      const span = Math.max(1, (v.dur ?? 0) - POP_IN - POP_OUT), pageMs = Math.max(p.page * 1000, span / pages);
      const t = Math.max(0, (v.t ?? 0) - POP_IN), pg = Math.min(pages - 1, Math.floor(t / pageMs)), tp = t - pg * pageMs;
      const flip = pg > 0 && tp < 320 && v.phase !== "out" ? 1 - lvOut3(tp / 320) : 0;
      const y = Math.round(pvOff(v) * (LV + 8));
      c.save(); c.translate(0, y);
      lvFill(c, b, th.bg);
      c.fillStyle = lv565(a); c.fillRect(0, 0, LV, 4);
      let tx = 16;
      if (p.avatar !== "none") { drawBadge(c, th, 30, 27, 14, n, pvWho(n), lv565(lvAppColor(n)), p.avatar); tx = 52; }
      lvFont(c, 18, 700);
      const pgs = pages > 1 ? `${pg + 1}/${pages}` : popMeta(v), pw = Math.min(120, c.measureText(pgs).width);
      lvFit(c, pgs, 224, 34, pw, pages > 1 ? a : th.muted, "right");
      pvTitle(c, n.body ? n.title : n.app, tx, 36, 224 - pw - 10 - tx, 26, 20, tint);
      // текст: при смене страницы прежняя уезжает вверх, новая въезжает снизу
      c.save(); c.beginPath(); c.rect(0, 52, LV, L * LH + 12); c.clip();
      c.fillStyle = p.color; c.textAlign = "left";
      const one = pages === 1;
      lvFont(c, one ? fit.px : 26, 600);
      const y1 = one ? 52 + Math.round((L * LH + 12 - fit.lines.length * fit.lh) / 2) + fit.px : 82;
      const draw = (k, dy) => (one ? fit.lines : all.slice(k * L, k * L + L)).forEach((l, i) => c.fillText(l, 16, y1 + i * (one ? fit.lh : LH) + dy));
      if (flip > 0) { draw(pg - 1, -Math.round((1 - flip) * (L * LH + 12))); draw(pg, Math.round(flip * (L * LH + 12))); }
      else draw(pg, 0);
      c.restore();
      if (pages > 1) for (let i = 0; i < pages && i < 12; i++) {  // точки страниц
        c.fillStyle = lv565(i === pg ? a : th.dim); lvCircle(c, 120 + (i - (Math.min(pages, 12) - 1) / 2) * 12, 222, 3.5); c.fill();
      }
      pvBar(c, v, 0, LV - 4, LV, 4, a, th.dim);
      c.restore();
      const body = b.r(0, 52, LV, L * LH + 12), sharp = [b.r(0, 0, LV, LV)];
      if (flip > 0) return { motion: { until: v.now + Math.ceil(320 - tp), fps: 30, rect: body, kind: "anim" }, sharp: [b.r(0, 0, LV, 52)] };
      if (pg < pages - 1 && v.t !== undefined && v.phase === "read") return { next: Math.max(1, Math.ceil(pageMs - tp)), sharp };
      return { motion: { rect: [0, 0, W, H] }, sharp };
    },
  },
  {
    id: "caller", name: "Кто пишет", cover: true,
    params: [{ ...POP_AVATAR, def: "initials" }, { key: "body", type: "bool", label: "Строка текста", def: true }, POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // как входящий звонок: экран цвета приложения раскрывается кругом из аватара, по центру — крупный аватар,
      // имя 30 px и приложение; текст — одна строка (или без него — тогда видно только «кто»). Оставшееся время —
      // кольцо вокруг аватара (шаг 6°). Первые 1,6 с от аватара расходятся кольца «звонка»
      const b = lvEnter(c, W, H), n = v.n, app = lv565(lvAppColor(n)), a = v.hot ? th.danger : app, t = v.t ?? Infinity;
      const bg = lv565(mix(v.hot ? th.danger : app, "#000000", th.bg === "#000000" ? 0.78 : 0.86));
      const ink = th.bg === "#000000" ? p.color : "#ffffff", R = 44, cx = 120, cy = 84;
      const open = v.phase === "out" ? 1 - lvIn3(v.out) : Math.min(1, v.s ?? v.k ?? 1);
      c.save();
      c.beginPath(); c.arc(cx, cy, Math.max(0, open * 230), 0, LV_TAU); c.clip();
      lvFill(c, b, bg);
      if (t < 1600) lvRipples(c, cx, cy, R + 4, R + 40, t, 1600, 2, lvReadable(a, 0.5), 2, 0.6 * (1 - t / 1600));
      c.strokeStyle = lv565(mix(bg, "#ffffff", 0.18)); c.lineWidth = 4; lvCircle(c, cx, cy, R + 8); c.stroke();
      const left = v.progress === false ? 1 : Math.round(v.left * 60) / 60;
      if (left > 0) {
        c.strokeStyle = lvReadable(a, 0.5); c.lineCap = "round";
        c.beginPath(); c.arc(cx, cy, R + 8, -Math.PI / 2, -Math.PI / 2 + LV_TAU * left); c.stroke(); c.lineCap = "butt";
      }
      const sc = v.phase === "in" ? lvLerp(0.6, 1, v.s ?? 1) : 1;
      c.save(); c.translate(cx, cy); c.scale(sc, sc); c.translate(-cx, -cy);
      if (p.avatar === "none") lvGlyph(c, n, cx, cy, R); else drawBadge(c, th, cx, cy, R, n, pvWho(n), app, p.avatar);
      c.restore();
      pvTitle(c, pvWho(n), 120, 170, 216, 30, 22, ink, "center");
      lvFont(c, 18, 700);
      const sub = `${n.app}${v.count > 1 ? ` ×${v.count}` : ""}${v.more ? ` · ещё ${v.more}` : ""}`;
      lvFit(c, sub, 120, 196, 216, lvReadable(app, 0.6), "center");
      if (p.body && n.body) { lvFont(c, 20, 500); lvFit(c, n.body, 120, 224, 220, mix(ink, bg, 0.2), "center"); }
      c.restore();
      return { motion: { rect: [0, 0, W, H] }, sharp: [b.r(0, 150, LV, 90)] };
    },
  },
  {
    id: "alert", name: "Важное поверх",
    params: [{ ...POP_AVATAR, def: "initials" }, POP_COLOR, POP_ACCENT],
    draw(c, v, p, th, W, H) {
      // приглушает картинку и встаёт по центру: аватар с кольцами «звонка» и рамка цвета «важное» — только первые
      // 1,6 с, потом движется одна полоска времени (у важного она вдвое длиннее). Уход — уменьшается и гаснет
      const k = v.k ?? 1, out = v.phase === "out" ? v.out : 0, dim = out > 0 ? 1 - lvIn3(out) : Math.min(1, k * 1.2);
      c.fillStyle = rgba("#000000", 0.72 * dim); c.fillRect(0, 0, W, H);
      const b = lvEnter(c, W, H), n = v.n, a = popAccent(v, p, th), s = v.s ?? k, t = v.t ?? Infinity, R = { x: 18, y: 22, w: 204, h: 196 };
      const sc = out > 0 ? lvLerp(1, 0.9, lvIn3(out)) : lvLerp(0.86, 1, s);
      c.save(); c.globalAlpha = out > 0 ? 1 - lvIn3(out) : lvClamp(k * 2);
      c.translate(120, 120); c.scale(sc, sc); c.translate(-120, -120);
      lvRR(c, R.x, R.y, R.w, R.h, 22); c.fillStyle = th.card; c.fill();
      c.strokeStyle = rgba(a, t < 1600 ? 0.55 + 0.45 * Math.cos((t / 1000) * LV_TAU * 0.8) : 0.9); c.lineWidth = 2; c.stroke();
      lvFont(c, 18, 800);
      const chip = `${v.hot ? "важное" : "новое"}${v.count > 1 ? ` ×${v.count}` : ""}`, cw = c.measureText(chip).width + 24;
      lvRR(c, 120 - cw / 2, R.y + 10, cw, 26, 13); c.fillStyle = a; c.fill();
      lvText(c, chip, 120, R.y + 29, "#000000", "center");
      if (t < 1600) lvRipples(c, 120, R.y + 76, 28, 46, t, 1600, 2, a, 2, 0.5 * (1 - t / 1600));
      if (p.avatar !== "none") drawBadge(c, th, 120, R.y + 76, 28, n, whoOf(n), lvAppColor(n), p.avatar);
      lvFont(c, 24, 800); lvFit(c, n.title, 120, R.y + 134, 184, p.color, "center");
      lvFont(c, 18, 500); c.fillStyle = mix(p.color, th.bg, 0.2); c.textAlign = "center";
      wrapText(c, n.body, 184, 2).forEach((l, i) => c.fillText(l, 120, R.y + 158 + i * 20));
      if (v.progress) {
        c.fillStyle = th.dim; c.fillRect(R.x + 24, R.y + R.h - 9, R.w - 48, 3);
        c.fillStyle = a; c.fillRect(R.x + 24, R.y + R.h - 9, Math.round((R.w - 48) * v.left), 3);
      }
      c.restore();
      return { motion: { rect: [0, 0, W, H] }, sharp: [b.r(R.x, R.y, R.w, R.h)] };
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
const TONE_DEF = { on: false, ...Object.fromEntries(TONE_PARAMS.map((d) => [d.key, d.def])) };
export const toneKey = (id) => `espd.tone.${id}`;
/** Экран для цвета и тона: «screen» или «источник.скин». */
export const toneId = (src, skin) => (src === "screen" || !skin ? src : `${src}.${skin}`);

/** Настройки {on, lift, curve, contrast, sat, r, g, b}: допустимые значения из o, остальное — из base. */
export function normTone(o, base = TONE_DEF) {
  o = o && typeof o === "object" ? o : {};
  const t = { on: typeof o.on === "boolean" ? o.on : base.on ?? false };
  for (const d of TONE_PARAMS) t[d.key] = Number.isFinite(o[d.key]) ? Math.min(d.max, Math.max(d.min, Math.round(o[d.key]))) : base[d.key] ?? d.def;
  return t;
}

/** Настройки экрана id («screen» или «источник.скин») из store; у скина без своих — настройки источника; нет или
 *  испорчены — умолчания (выключено, без обработки). */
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

// ---------- «Сенсоры ПК» ----------
// data от start_web.py: {cpu, ram, gpu?, cpuTemp?, gpuTemp?, netDown, netUp, time} — загрузка в %, температуры в °C,
// сеть в МБ/с, time — когда снято (мс). Необязательных полей может не быть. Старше 15 с — «нет данных».

function sensorsState(now, data) {
  const st = lvLiveBase(now, data, 15000);
  if (st.mode !== "ok") return st;
  const pct = (v) => (lvNum(v) === null ? null : lvClamp(lvNum(v), 0, 100)), temp = (v) => (lvNum(v) === null ? null : lvClamp(lvNum(v), -50, 150));
  const out = { ...st, cpu: pct(data.cpu), ram: pct(data.ram), gpu: pct(data.gpu), cpuTemp: temp(data.cpuTemp), gpuTemp: temp(data.gpuTemp),
    netDown: Math.max(0, lvNum(data.netDown) ?? 0), netUp: Math.max(0, lvNum(data.netUp) ?? 0) };
  return out.cpu === null && out.ram === null ? { ...clockPart(now), mode: "wait" } : out;
}
const LV_NO_SENSORS = "Сенсоры ПК пока не прислали показаний";
/** 4,2 — до 10 с десятыми (запятая), дальше целые. */
const lvMb = (v) => (v < 10 ? v.toFixed(1).replace(".", ",") : String(Math.round(v)));
/** Удобная верхняя граница шкалы сети: 1, 2, 5, 10, 20, 50 … МБ/с. */
function lvNiceMax(v) { for (let e = 1; ; e *= 10) for (const k of [1, 2, 5]) if (k * e >= v) return k * e; }

const SENSOR_SKINS = [
  {
    id: "sweep", name: "Развёртка",
    params: [
      { key: "window", type: "select", label: "Окно графика", options: [[60, "1 мин"], [300, "5 мин"], [900, "15 мин"]], def: 60 },
      { key: "accent", type: "color", label: "Цвет ЦП", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет ГП (нет ГП — памяти)", theme: "accent2" },
      { key: "color", type: "color", label: "Цвет сети", theme: "fg" }],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem) {
      // луч, как у кардиомонитора, пишет ЦП, ГП (или память) и сеть слева направо и стирает старое перед собой.
      // Шаг — пиксель за окно/240: меняется только узкая полоса у луча и цифры, без «движения»
      if (st.mode !== "ok") return lvIdle(c, st, th, W, H, LV_NO_SENSORS);
      const b = lvEnter(c, W, H), now = st.now, pxMs = (p.window * 1000) / LV, pos = Math.floor(now / pxMs), bx = ((pos % LV) + LV) % LV;
      const Y0 = 10, Y1 = 150, GAP = 10, sec = st.gpu ?? st.ram ?? 0;
      if (!mem.cpu || mem.win !== p.window || pos - mem.last > LV * 4 || pos < mem.last) {
        mem.cpu = new Float32Array(LV).fill(NaN); mem.sec = new Float32Array(LV).fill(NaN); mem.net = new Float32Array(LV).fill(NaN);
        mem.win = p.window; mem.last = pos - 1;
        if (st.hist) for (let i = 0; i < LV; i++) {  // образец для миниатюры: история уже есть
          const q = (bx - LV + 1 + i + LV) % LV, h = st.hist;
          mem.cpu[q] = h.cpu[i % h.cpu.length]; mem.sec[q] = h.sec[i % h.sec.length]; mem.net[q] = h.net[i % h.net.length];
        }
      }
      for (let q = Math.max(mem.last + 1, pos - LV + 1); q <= pos; q++) { const i = ((q % LV) + LV) % LV; mem.cpu[i] = st.cpu ?? NaN; mem.sec[i] = sec; mem.net[i] = st.netDown; }
      mem.last = pos;
      c.fillStyle = th.dim;  // сетка: точки на пересечениях и пунктир посередине
      for (let x = 0; x <= LV; x += 30) for (let y = Y0; y <= Y1; y += 20) c.fillRect(x, y, 2, 2);
      for (let x = 0; x < LV; x += 6) c.fillRect(x, (Y0 + Y1) >> 1, 2, 1);
      let netMax = 1;
      for (const v of mem.net) if (v > netMax) netMax = v;
      netMax = lvNiceMax(netMax);
      const yOf = (v, max) => Y1 - 3 - lvClamp(v / max) * (Y1 - Y0 - 6);
      const trace = (arr, max, col, w) => {
        c.strokeStyle = col; c.lineWidth = w; c.lineJoin = "round"; c.beginPath();
        let pen = false;
        for (let i = 0; i < LV; i++) {
          const d = (i - bx + LV) % LV;
          if ((d >= 1 && d <= GAP) || Number.isNaN(arr[i])) { pen = false; continue; }
          const y = yOf(arr[i], max);
          if (!pen) { c.moveTo(i, y); pen = true; } else c.lineTo(i, y);
        }
        c.stroke();
        if (Number.isNaN(arr[bx])) return;
        const hy = yOf(arr[bx], max);
        c.fillStyle = rgba(col, 0.25); lvCircle(c, bx, hy, 7); c.fill();
        c.fillStyle = th.fg; lvCircle(c, bx, hy, 2.5); c.fill();
      };
      trace(mem.net, netMax, p.color, 1.5); trace(mem.sec, 100, p.accent2, 2); trace(mem.cpu, 100, p.accent, 2.5);
      c.fillStyle = th.dim; c.fillRect(0, 158, LV, 1);
      lvFont(c, 18, 500); lvFit(c, st.cpuTemp !== null ? `ЦП, ${Math.round(st.cpuTemp)}°` : "ЦП", 14, 182, 112, th.muted);
      lvFont(c, 48, 800); lvFit(c, st.cpu === null ? "—" : `${Math.round(st.cpu)}%`, 12, 230, 112, p.accent);
      const row = (label, val, unit, col, y) => {
        lvFont(c, 18, 500); lvText(c, label, 130, y, th.muted);
        const lw = label ? c.measureText(label).width + 6 : 0;
        lvFont(c, 26, 700); lvText(c, val, 130 + lw, y, col);
        const vw = c.measureText(val).width + 4;
        lvFont(c, 18, 500); lvFit(c, unit, 130 + lw + vw, y, Math.max(0, 228 - (130 + lw + vw)), th.muted);
      };
      row(st.gpu !== null ? "ГП" : "ОЗУ", String(Math.round(sec)), "%", p.accent2, 190);
      row("", lvMb(st.netDown), "МБ/с", p.color, 226);
      return lvRet(pxMs - (now % pxMs) + 5, null, [b.r(0, 160, LV, 80)]);
    },
  },
  {
    id: "gauge", name: "Прибор",
    params: [
      { key: "zone", type: "range", label: "Красная зона с, %", min: 50, max: 100, def: 80 },
      { key: "accent", type: "color", label: "Цвет стрелки", theme: "accent" },
      { key: "accent2", type: "color", label: "Цвет дуги ГП (нет ГП — памяти)", theme: "accent2" },
      { key: "color", type: "color", label: "Цвет шкалы и цифр", theme: "fg" }],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem) {
      // стрелочный прибор ЦП с инерцией и перелётом; внутренняя дуга — ГП или память, по углам — нагрев и второе.
      // Стрелка движется ~0,6 с после нового показания, дальше стоит
      if (st.mode !== "ok") return lvIdle(c, st, th, W, H, LV_NO_SENSORS);
      const b = lvEnter(c, W, H), CX = 120, CY = 122, R = 102, A0 = Math.PI * 0.75, SW = Math.PI * 1.5, dt = lvDt(mem, st.now);
      const cpu = st.cpu ?? 0, sec = st.gpu ?? st.ram ?? 0, red = p.$motion === "reduced";
      if (!mem.n || red) mem.n = { x: cpu, v: 0 };
      mem.g = red || mem.g === undefined ? sec : mem.g;
      const from = mem.n.x;
      mem.n.v += ((cpu - mem.n.x) * 120 - mem.n.v * 14) * dt; mem.n.x += mem.n.v * dt;
      if (Math.abs(cpu - mem.n.x) < 0.2 && Math.abs(mem.n.v) < 0.5) mem.n = { x: cpu, v: 0 };
      mem.g += (sec - mem.g) * Math.min(1, dt * 6);
      if (Math.abs(sec - mem.g) < 0.3) mem.g = sec;
      const ang = (v) => A0 + SW * lvClamp(v / 100, 0, 1.03), zoneC = th.danger;
      c.lineWidth = 6; c.strokeStyle = zoneC; c.beginPath(); c.arc(CX, CY, R - 3, ang(p.zone), ang(100)); c.stroke();
      for (let v = 0; v <= 100; v += 5) {
        const a = ang(v), big = v % 10 === 0, r0 = R - (big ? 16 : 9);
        c.strokeStyle = v >= p.zone ? zoneC : big ? p.color : th.muted; c.lineWidth = big ? 3 : 1.5;
        c.beginPath(); c.moveTo(CX + Math.cos(a) * r0, CY + Math.sin(a) * r0); c.lineTo(CX + Math.cos(a) * R, CY + Math.sin(a) * R); c.stroke();
      }
      lvFont(c, 18, 600);
      for (const v of [0, 50, 100]) { const a = ang(v); lvText(c, String(v), CX + Math.cos(a) * (R - 32), CY + Math.sin(a) * (R - 32) + 6, th.muted, "center"); }
      c.lineCap = "round"; c.lineWidth = 5;
      c.strokeStyle = th.dim; c.beginPath(); c.arc(CX, CY, R - 46, A0, A0 + SW); c.stroke();
      c.strokeStyle = p.accent2; c.beginPath(); c.arc(CX, CY, R - 46, A0, Math.max(A0 + 0.001, ang(mem.g))); c.stroke(); c.lineCap = "butt";
      lvFont(c, 20, 600); lvText(c, `${st.gpu !== null ? "ГП" : "ОЗУ"} ${Math.round(mem.g)}%`, CX, CY + 40, p.accent2, "center");
      const a = ang(mem.n.x), ca = Math.cos(a), sa = Math.sin(a);
      c.fillStyle = p.accent; c.beginPath();
      c.moveTo(CX + ca * (R - 6), CY + sa * (R - 6));
      c.lineTo(CX - sa * 5 - ca * 18, CY + ca * 5 - sa * 18);
      c.lineTo(CX + sa * 5 - ca * 18, CY - ca * 5 - sa * 18); c.closePath(); c.fill();
      c.fillStyle = p.color; lvCircle(c, CX, CY, 9); c.fill();
      c.fillStyle = th.bg; lvCircle(c, CX, CY, 3); c.fill();
      lvFont(c, 48, 800); lvText(c, `${Math.round(cpu)}%`, CX, 220, p.color, "center");
      lvSerif(c, 18); lvText(c, "процессор", CX, 238, th.muted, "center");
      if (st.cpuTemp !== null) {
        const t = Math.round(st.cpuTemp);
        lvFont(c, 26, 700); lvText(c, `${t}°`, 10, 214, t >= 85 ? zoneC : t >= 70 ? p.accent : p.color);
        lvSerif(c, 18); lvText(c, "нагрев", 10, 236, th.muted);
      }
      const [rv, rl] = st.gpu !== null && st.ram !== null ? [`${Math.round(st.ram)}%`, "память"] : [lvMb(st.netDown), "МБ/с ↓"];
      lvFont(c, 26, 700); lvText(c, rv, 230, 214, p.color, "right");
      lvSerif(c, 18); lvText(c, rl, 230, 236, th.muted, "right");
      const sharp = [b.r(0, 192, LV, 48)];
      const moving = mem.n.x !== cpu || mem.g !== sec;
      if (!moving) return lvRet(1000, null, sharp);
      // вся дуга, по которой ходит стрелка между прежним и новым значением (с перелётом)
      const lo = Math.min(from, cpu, mem.n.x) - 8, hi = Math.max(from, cpu, mem.n.x) + 8, pts = [[CX - 20, CY - 20], [CX + 20, CY + 20]];
      for (let v = lo; v <= hi; v += 2) { const q = ang(v); pts.push([CX + Math.cos(q) * R, CY + Math.sin(q) * R]); }
      if (mem.g !== sec) pts.push([CX - 60, CY - 60], [CX + 60, CY + 60]);
      const xs = pts.map((q) => q[0]), ys = pts.map((q) => q[1]), x0 = Math.min(...xs) - 6, y0 = Math.min(...ys) - 6;
      return lvRet(33, { until: st.now + 700, fps: 30, rect: b.r(x0, y0, Math.max(...xs) + 6 - x0, Math.min(190, Math.max(...ys) + 6) - y0) }, sharp);
    },
  },
];

const lvHours = (ms) => { const d = new Date(ms); return d.getHours() + d.getMinutes() / 60 + d.getSeconds() / 3600; };

// ---------- «Заставки» ----------
// Без данных: идут по времени. Движение непрерывное, но в одной области и с умеренной частотой (иллюминатор «Варпа» ~70 % экрана —
// 20 кадров/с, камин ~85 % — 15); при p.$motion = "reduced" — вдвое реже.

/** Залить строку клеток уровнями lv (индексы в cols) отрезками одного цвета: x0, y — левый верх, cell — размер клетки. */
function lvRuns(c, lv, cols, x0, y, cell, from = 0, to = lv.length) {
  let s = from;
  for (let i = from + 1; i <= to; i++) {
    if (i < to && lv[i] === lv[s]) continue;
    if (cols[lv[s]]) { c.fillStyle = cols[lv[s]]; c.fillRect(x0 + s * cell, y, (i - s) * cell, cell); }
    s = i;
  }
}
const lvFpsOf = (p, fps) => (p.$motion === "reduced" ? Math.max(2, Math.round(fps / 2)) : fps);
/** Костёр: уровни пламени 1…6 (0 — пусто), ступени кирпича и раствора, дерево и угли — точные цвета RGB565. */
const LV_FLAME = [null, ...["#8a1606", "#c8300c", "#f2701a", "#ffab2c", "#ffd96a", "#fff4c4"].map(lv565)];
const LV_BRICK = ["#160706", "#2e0e09", "#52160b", "#7c2410", "#a8340f", "#cf4a16", "#ee6a22", "#ff8c3a"].map(lv565);
const LV_MORTAR = ["#0a0302", "#120504", "#1c0806", "#2c0d08", "#3e130a", "#52190c", "#66200f", "#7a2812"].map(lv565);
const LV_LOGLIT = ["#4a2410", "#6e3314", "#96451a"].map(lv565);
const LV_EMBER = ["#7a1a08", "#d8480f", "#ff9a26"].map(lv565);
const [LV_BARK, LV_BARK_D, LV_RING, LV_RING_D] = ["#2b170d", "#150a05", "#b9763a", "#7a4220"].map(lv565);

// «Плазма» v2 — стеклянный шар с нитями разряда на столе. Черновик по DESIGN.md.
// Отличие от версии в проекте: не клетки, а гладкие кривые и объём; у каждого экрана своя раскладка.
// IPS: свечение слоями, градиенты, полупрозрачность. TN: объём 3–4 плоскими ступенями, нити и обод — полным цветом,
// приглушённое — точками. Движется только шар: рамка в бюджете 30 кадров/с на обеих платах.
const PL_HUES = {
  ion: { a: "#20d6ff", b: "#8a3cff" },     // бирюза + фиолетовый
  neon: { a: "#ff45d8", b: "#7a2bff" },    // пурпур + фиолетовый
  amber: { a: "#ffb03a", b: "#ff4a12" },   // янтарь + оранжевый
  mint: { a: "#3cff9a", b: "#22a8ff" },    // мята + голубой
};

/** Раскладка: у каждого экрана своя. Широкий — шар слева от центра, справа кружка и книги, стол во всю ширину. */
function plLayout(W, H) {
  if (W > H * 1.2) {
    const cx = Math.round(W * 0.35), cy = Math.round(H * 0.475);
    return { wide: true, cx, cy, R: 64, box: 72, desk: Math.round(H * 0.7875),
      books: [[46, 236, 84, 9], [43, 227, 90, 9], [50, 218, 76, 9]], mug: [286, 214, 40, 38],
      stack: [[348, 245, 50, 7], [346, 238, 54, 7]],
      shelf: [296, 470, 124], shelfBooks: [[306, 40, 12, "#22323f"], [320, 44, 13, "#4a1c17"],
        [335, 36, 11, "#4f3a12"], [348, 42, 14, "#1c2a38"], [364, 38, 10, "#3a2438"]] };
  }
  const S = Math.min(W, H), k = S / 240;
  const cx = Math.round(W / 2 / 8) * 8, cy = Math.round((H * 0.4) / 8) * 8, R = Math.round(S * 0.2);
  return { wide: false, cx, cy, R, box: R + Math.round(S * 0.033), desk: Math.round(H * 0.7625),
    books: [[30, 176, 44, 7], [28, 169, 48, 7], [33, 162, 38, 7]], mug: [170, 157, 27, 26], stack: [],
    shelf: null, shelfBooks: [], k };
}

/** Точка кубической кривой; нить рисуется ломаной — кривые контекста в заглушке тестов не нужны. */
function plBez(p0, p1, p2, p3, t) {
  const u = 1 - t, a = u * u * u, b = 3 * u * u * t, d = 3 * u * t * t, e = t * t * t;
  return [a * p0[0] + b * p1[0] + d * p2[0] + e * p3[0], a * p0[1] + b * p1[1] + d * p2[1] + e * p3[1]];
}

function plPath(c, pts) {
  c.beginPath();
  for (let i = 0; i < pts.length; i++) (i ? c.lineTo : c.moveTo).call(c, Math.round(pts[i][0]), Math.round(pts[i][1]));
}

/** Ореол точками: приглушённое на TN — узором из полного цвета, а не серым. */
function plDots(c, cx, cy, r, col, dens, size) {
  const n = Math.max(10, Math.round((Math.PI * 2 * r) / 3));
  c.fillStyle = col;
  for (let i = 0; i < n; i++) {
    if (lvRnd(i * 7.31 + r) > dens) continue;
    const a = (i / n) * Math.PI * 2;
    c.fillRect(Math.round(cx + Math.cos(a) * r - size / 2), Math.round(cy + Math.sin(a) * r - size / 2), size, size);
  }
}

const PD_C = 6800;   // цикл разряда, мс

/** Заставка «Плазма»: стеклянный шар на столе, внутри — бегущие нити разряда.
 *  В отличие от клеточной версии — гладкие кривые, объём и свечение; у каждого экрана своя раскладка.
 *  IPS: свечение слоями, градиенты, полупрозрачность. TN: объём 3–4 плоскими ступенями, нити и обод — полным цветом,
 *  приглушённое — точками. Движется только шар: рамка уже выровнена по плиткам 16×16 и укладывается в бюджет
 *  30 кадров/с на обеих платах (замер стенда: плата 59 % и 57 %, канал 16 % и 56 %). Всё вне рамки —
 *  стена, стол, книги, кружка, полка, подставка и статичный ореол — уходит один раз.
 */
function plDraw(c, st, p, th, W, H, mem) {
  // скорость: 70…500 % шагом 10 % (44 положения ползунка); время сцены масштабируется целиком —
  // нити, огоньки, ответвления, искры, дымка, дыхание, разряды и всплески. Темп кадров задаёт fps.
  const sp = Math.min(500, Math.max(70, Math.round((+p.speed || 100) / 10) * 10)) / 100;
  const now = st.now * sp, red = reduced(p), L = plLayout(W, H), tn = Math.min(W, H) >= 320;
  const hue = PL_HUES[p.hue] ?? PL_HUES.ion;
  const A = exact565(hue.a), B = exact565(hue.b);
  const WIRE = exact565(mix(A, "#ffffff", 0.55)), CORE = exact565(mix(A, "#ffffff", 0.88));
  const R = L.R, cx = L.cx, cy = L.cy, fps = lvFpsOf(p, Math.min(30, Math.max(10, Math.round(+p.fps || 30))));

  // фаза: разряд раз в ~7 с (часть циклов пропускается), дыхание яркости
  const ph = (now + 1900) / PD_C, cyc = Math.floor(ph), lok = (ph - cyc) * PD_C;
  const burst = red || lvRnd(cyc * 2.71) > 0.72 ? 0 : Math.max(0, 1 - lok / 340) * (0.6 + 0.4 * lvRnd(cyc * 3.71));
  const life = 0.75 + 0.25 * Math.sin(now / 1600) * Math.sin(now / 4100 + 1.3);
  // второй масштаб времени: редкий «всплеск» раз в 30–60 с (часть циклов пропускается) — нити ярче, искр больше
  const sgPh = (now + 700) / 30000, scyc = Math.floor(sgPh), su = (sgPh - scyc) * 30000;
  const surge = red || lvRnd(scyc * 5.77) > 0.45 ? 0 : Math.max(0, 1 - Math.abs(su - 800) / 800) * (0.7 + 0.3 * lvRnd(scyc * 9.13));

  // ---- комната: стена, стол, реквизит (статика)
  if (tn) {
    c.fillStyle = exact565("#05050b"); c.fillRect(0, 0, W, L.desk);
    c.fillStyle = exact565("#2a1409"); c.fillRect(0, L.desk, W, H - L.desk);
  } else {
    c.fillStyle = lvLinear(c, 0, 0, 0, L.desk, [[0, "#010104"], [1, "#0b0b16"]], "#05050b");
    c.fillRect(0, 0, W, L.desk);
    c.fillStyle = lvLinear(c, 0, L.desk, 0, H, [[0, "#331a0b"], [1, "#120904"]], "#24120a");
    c.fillRect(0, L.desk, W, H - L.desk);
  }
  c.fillStyle = exact565("#ff5a00"); c.fillRect(0, L.desk, W, 2);          // кромка стола: тёплая, полным цветом
  c.fillStyle = exact565("#2a1409"); c.fillRect(0, L.desk + 2, W, 3);
  // книги слева
  for (let i = 0; i < L.books.length; i++) {
    const [bx, by, bw, bh] = L.books[i], col = exact565(["#12323f", "#4a1c17", "#4f3a12"][i]);
    c.fillStyle = "rgba(0,0,0,0.55)";
    c.beginPath(); c.ellipse(bx + bw / 2, L.desk + 2, bw / 2 + 2, 3, 0, 0, Math.PI * 2); c.fill();
    c.fillStyle = tn ? col : lvLinear(c, 0, by, 0, by + bh, [[0, mix(col, "#ffffff", 0.22)], [1, mix(col, "#000000", 0.6)]], col);
    c.beginPath(); c.roundRect(bx, by, bw, bh, 2); c.fill();
  }
  // кружка справа
  c.fillStyle = "rgba(0,0,0,0.55)";
  c.beginPath(); c.ellipse(L.mug[0] + L.mug[2] / 2, L.desk + 2, L.mug[2] / 2 + 3, 3, 0, 0, Math.PI * 2); c.fill();
  c.fillStyle = tn ? exact565("#7a3416") : lvLinear(c, L.mug[0], 0, L.mug[0] + L.mug[2], 0, [[0, "#5a2410"], [0.45, "#8f4220"], [1, "#4e1d0d"]], "#7a3416");
  c.beginPath(); c.roundRect(L.mug[0], L.mug[1], L.mug[2], L.mug[3], 4); c.fill();
  c.strokeStyle = exact565("#7a3416"); c.lineWidth = Math.max(2, L.mug[2] * 0.09);
  c.beginPath(); c.arc(L.mug[0] + L.mug[2] + 1, L.mug[1] + L.mug[3] * 0.45, L.mug[2] * 0.24, -1.25, 1.25); c.stroke();
  c.fillStyle = "#0d0603";
  c.beginPath(); c.ellipse(L.mug[0] + L.mug[2] / 2, L.mug[1] + 2, L.mug[2] / 2 - 2, 3, 0, 0, Math.PI * 2); c.fill();
  // стопка книг справа (только широкий экран)
  for (let i = 0; i < L.stack.length; i++) {
    const [bx, by, bw, bh] = L.stack[i], col = exact565(["#4f3a12", "#12323f"][i]);
    c.fillStyle = "rgba(0,0,0,0.55)";
    c.beginPath(); c.ellipse(bx + bw / 2, L.desk + 2, bw / 2 + 2, 3, 0, 0, Math.PI * 2); c.fill();
    c.fillStyle = col; c.beginPath(); c.roundRect(bx, by, bw, bh, 2); c.fill();
  }

  // полка на стене справа (широкий экран): держит правую половину кадра
  if (L.shelf) {
    const [sx0, sx1, sy] = L.shelf;
    c.fillStyle = exact565("#4a2410"); c.fillRect(sx0, sy, sx1 - sx0, 4);
    c.fillStyle = exact565("#ff5a00"); c.fillRect(sx0, sy, sx1 - sx0, 2);   // кромка полки ловит свет
    c.fillStyle = exact565("#2a1409"); c.fillRect(sx0, sy + 4, sx1 - sx0, 3);
    for (const [bx, bh, bw, col] of L.shelfBooks) {
      c.fillStyle = exact565(col);
      c.fillRect(bx, sy - bh, bw, bh);
      c.fillStyle = "#000000"; c.fillRect(bx + bw - 2, sy - bh, 2, bh);
    }
    c.fillStyle = exact565("#4f3a12");   // корешок изнутри подсвечен
    c.fillRect(L.shelfBooks[1][0] + 1, sy - L.shelfBooks[1][1] + 6, 2, L.shelfBooks[1][1] - 12);
  }

  // ---- свет шара: IPS — градиенты, TN — точки (приглушённое узором)
  if (p.glow !== false) {
    if (tn) {
      plDots(c, cx, cy, R + 6, A, 0.5, 2);
      plDots(c, cx, cy, R + 14, A, 0.3, 2);
      plDots(c, cx, cy, R + 26, B, 0.16, 2);
      // свет на столе — редкие точки цвета разряда
      for (let i = 0; i < 46; i++) {
        const an = lvRnd(i * 3.7) * Math.PI;
        const rx = R * 1.6 * lvRnd(i * 5.1 + 2), ry = R * 0.34 * lvRnd(i * 7.3 + 4);
        c.fillStyle = i % 3 ? A : B;
        c.fillRect(Math.round(cx + Math.cos(an) * rx), Math.round(L.desk + 10 + Math.sin(an) * ry), 2, 2);
      }
    } else {
      c.fillStyle = lvRadial(c, cx, cy, R * 4.6, [[0, rgba(A, 0.34)], [0.18, rgba(A, 0.16)],
        [0.45, rgba(B, 0.07)], [1, rgba(B, 0)]], "rgba(0,0,0,0)");
      c.beginPath(); c.arc(cx, cy, R * 4.6, 0, Math.PI * 2); c.fill();
      if (!L.wide) {   // на широком экране вспышка на столе вышла бы из бюджета рамки
        c.fillStyle = lvRadial(c, cx, L.desk + 12, R * 1.2, [[0, rgba(A, 0.20 + 0.34 * burst)],
          [0.45, rgba(A, 0.06 + 0.12 * burst)], [1, rgba(A, 0)]], "rgba(0,0,0,0)");
        c.beginPath(); c.ellipse(cx, L.desk + 12, R * 1.17, 13 + 2 * burst, 0, 0, Math.PI * 2); c.fill();
      }
    }
  }

  // ---- подставка
  const standTop = cy + R - 4;
  if (tn) c.fillStyle = exact565("#141a26");
  else c.fillStyle = lvLinear(c, cx - R * 0.45, 0, cx + R * 0.45, 0, [[0, "#080b11"], [0.4, "#232c3d"], [1, "#070a10"]], "#141a26");
  c.beginPath();
  c.moveTo(cx - R * 0.19, standTop); c.lineTo(cx + R * 0.19, standTop);
  c.lineTo(cx + R * 0.44, L.desk); c.lineTo(cx - R * 0.44, L.desk); c.closePath(); c.fill();
  c.fillStyle = exact565(tn ? "#2b3549" : "#18202e");
  c.beginPath(); c.roundRect(cx - R * 0.56, L.desk - 7, R * 1.12, 8, 2); c.fill();
  c.fillStyle = A; c.fillRect(cx + Math.round(R * 0.3), L.desk - 3, 3, 3);   // светодиод

  // ---- стекло
  if (tn) {
    // объём тремя плоскими ступенями
    c.fillStyle = exact565("#06030f"); c.beginPath(); c.arc(cx, cy, R, 0, Math.PI * 2); c.fill();
    c.fillStyle = exact565("#0c0620"); c.beginPath(); c.arc(cx, cy, R * 0.84, 0, Math.PI * 2); c.fill();
    c.fillStyle = exact565("#140a33"); c.beginPath(); c.arc(cx, cy, R * 0.52, 0, Math.PI * 2); c.fill();
  } else {
    c.save(); c.beginPath(); c.arc(cx, cy, R, 0, Math.PI * 2); c.clip();
    c.fillStyle = lvRadial(c, cx, cy, R, [[0, "#1b0e3c"], [0.5, "#0b051e"], [1, "#040209"]], "#090417");
    c.fillRect(cx - R, cy - R, 2 * R, 2 * R);
    c.restore();
  }
  c.strokeStyle = tn ? WIRE : "rgba(150,180,230,0.5)";
  c.lineWidth = Math.max(1.5, R * 0.03);
  c.beginPath(); c.arc(cx, cy, R - c.lineWidth / 2, 0, Math.PI * 2); c.stroke();

  // ---- нити разряда
  const N = Math.max(3, Math.min(10, Math.round(+p.arcs || 6))), spin = now * 0.00007;
  c.lineCap = "round"; c.lineJoin = "round";
  for (let i = 0; i < N; i++) {
    if (red && i % 2) continue;
    const sd = i * 41.3 + 7;
    const ang = spin + (i / N) * Math.PI * 2 + Math.sin(now / 2600 + sd) * 0.18 + (lvRnd(sd) - 0.5) * 0.4;
    const reach = R * (0.9 - lvRnd(sd + 1) * 0.07);
    const swirl = Math.sin(now / 900 + sd) * 0.5 + Math.sin(now / 2300 + sd * 2.1) * 0.35;
    const ca = Math.cos(ang), sa = Math.sin(ang), nx = -sa, ny = ca;
    const p1 = [cx + ca * reach * 0.34 + nx * swirl * R * 0.42, cy + sa * reach * 0.34 + ny * swirl * R * 0.42];
    const p2 = [cx + ca * reach * 0.7 + nx * swirl * R * 0.19, cy + sa * reach * 0.7 + ny * swirl * R * 0.19];
    const tip = [cx + ca * reach, cy + sa * reach], pts = [];
    for (let q = 0; q <= 18; q++) pts.push(plBez([cx, cy], p1, p2, tip, q / 18));
    const bright = 0.45 + 0.55 * Math.max(0, Math.sin(now / (420 + 320 * lvRnd(sd + 2)) + lvRnd(sd + 3) * Math.PI * 2));
    const k = burst > 0.15 ? 1 : Math.min(1, (0.32 + 0.68 * bright) * (1 + 0.85 * surge));
    if (tn) {
      c.strokeStyle = A; c.lineWidth = Math.max(3, R * 0.07); plPath(c, pts); c.stroke();
      c.strokeStyle = WIRE; c.lineWidth = Math.max(1.6, R * 0.033); plPath(c, pts); c.stroke();
      c.strokeStyle = "#ffffff"; c.lineWidth = 1; plPath(c, pts); c.stroke();
    } else {
      for (const [w, col] of [[R * 0.27, rgba(A, 0.05 * k)], [R * 0.135, rgba(A, 0.11 * k)],
        [R * 0.054, rgba(WIRE, 0.5 * k)], [1, rgba(burst > 0.15 ? "#ffffff" : CORE, 0.95)]]) {
        c.strokeStyle = col; c.lineWidth = w; plPath(c, pts); c.stroke();
      }
    }
    const u = (now / (850 + 450 * lvRnd(sd + 4)) + lvRnd(sd + 5)) % 1;   // бегущий огонёк
    const hp = plBez([cx, cy], p1, p2, tip, u);
    c.fillStyle = tn ? "#ffffff" : rgba("#ffffff", 0.9);
    c.beginPath(); c.arc(Math.round(hp[0]), Math.round(hp[1]), tn ? 2 : 2.2, 0, Math.PI * 2); c.fill();
    if (!tn) { c.fillStyle = rgba(A, 0.3 * k); c.beginPath(); c.arc(hp[0], hp[1], 5, 0, Math.PI * 2); c.fill(); }
    // ответвление
    if (!red && i % 2 === 0 && bright > 0.55) {
      const t0 = 0.42 + 0.16 * lvRnd(sd + 6), base0 = plBez([cx, cy], p1, p2, tip, t0);
      const side = (Math.sin(now / 1300 + sd) > 0 ? 1 : -1) * (0.5 + 0.5 * lvRnd(sd + 7));
      const bp = plBez([cx, cy], p1, p2, tip, Math.min(0.96, t0 + 0.22));
      const mid = [(base0[0] + bp[0]) / 2 + nx * side * R * 0.24, (base0[1] + bp[1]) / 2 + ny * side * R * 0.24];
      const br = [];
      for (let q = 0; q <= 6; q++) { const t = q / 6; br.push([base0[0] + (mid[0] - base0[0]) * t * 1.2, base0[1] + (mid[1] - base0[1]) * t * 1.2]); }
      c.strokeStyle = tn ? WIRE : rgba(WIRE, 0.5 * k); c.lineWidth = tn ? 2 : 1.2; plPath(c, br); c.stroke();
    }
  }

  // ---- электрод
  if (tn) {
    c.fillStyle = A; c.beginPath(); c.arc(cx, cy, Math.max(4, R * 0.1), 0, Math.PI * 2); c.fill();
    c.fillStyle = "#ffffff"; c.beginPath(); c.arc(cx, cy, Math.max(2, R * 0.045), 0, Math.PI * 2); c.fill();
  } else {
    c.fillStyle = lvRadial(c, cx, cy, R * (0.5 + 0.09 * life + 0.3 * burst),
      [[0, rgba(mix(A, "#ffffff", 0.6), 0.5 * (0.65 + 0.35 * life))], [0.38, rgba(A, 0.2)], [1, rgba(B, 0)]], "rgba(0,0,0,0)");
    c.fillRect(cx - R, cy - R, 2 * R, 2 * R);
    c.fillStyle = rgba(WIRE, 0.5); c.beginPath(); c.arc(cx, cy, R * 0.09 + 1, 0, Math.PI * 2); c.fill();
    c.fillStyle = "#ffffff"; c.beginPath(); c.arc(cx, cy, R * 0.045 + 1, 0, Math.PI * 2); c.fill();
  }

  // ---- искры и пылинки внутри стекла
  if (!red) {
    c.save(); c.beginPath(); c.arc(cx, cy, R - 2, 0, Math.PI * 2); c.clip();
    for (let i = 0; i < (tn ? 5 : 7); i++) {
      const T = 2400 + 1800 * lvRnd(i + 11), ph0 = lvRnd(i + 31);
      const u = (now / T + ph0) % 1, cc = Math.floor(now / T + ph0);
      const a0 = lvRnd(i * 17 + cc * 5) * Math.PI * 2, rr = R * (0.2 + lvRnd(i * 29 + cc * 3) * 0.62);
      const sx = cx + Math.cos(a0) * rr + Math.sin(u * 7 + i) * 2.5, sy = cy + Math.sin(a0) * rr - u * R * 0.34;
      const al = Math.sin(Math.PI * u);
      if (tn) { c.fillStyle = "#ffffff"; if (al > 0.45) c.fillRect(Math.round(sx), Math.round(sy), 2, 2); }
      else {
        c.fillStyle = rgba(A, 0.22 * al); c.beginPath(); c.arc(sx, sy, 3.2, 0, Math.PI * 2); c.fill();
        c.fillStyle = rgba("#ffffff", 0.85 * al); c.beginPath(); c.arc(sx, sy, 1.1, 0, Math.PI * 2); c.fill();
      }
    }
    if (surge > 0.35) for (let i = 0; i < 3; i++) {   // всплеск: редкие искры вылетают из нитей
      const T = 2100 + 900 * lvRnd(i + 601), ph1 = lvRnd(i + 641);
      const u = (now / T + ph1) % 1, cc = Math.floor(now / T + ph1);
      const a0 = lvRnd(i * 23 + cc * 7) * Math.PI * 2, rr = R * (0.25 + lvRnd(i * 31 + cc * 5) * 0.55);
      const sx = cx + Math.cos(a0) * rr + Math.sin(u * 9 + i) * 3, sy = cy + Math.sin(a0) * rr - u * R * 0.45;
      const al = Math.sin(Math.PI * u) * surge;
      if (tn) { if (al > 0.4) { c.fillStyle = "#ffffff"; c.fillRect(Math.round(sx), Math.round(sy), 2, 2); } }
      else {
        c.fillStyle = rgba(A, 0.3 * al); c.beginPath(); c.arc(sx, sy, 3.4, 0, Math.PI * 2); c.fill();
        c.fillStyle = rgba("#ffffff", 0.9 * al); c.beginPath(); c.arc(sx, sy, 1.3, 0, Math.PI * 2); c.fill();
      }
    }
    if (!tn) for (let i = 0; i < 10; i++) {   // пылинки
      const sd = i * 53 + 19, rr = R * (0.25 + lvRnd(sd) * 0.5);
      const an = now * (0.00007 + 0.00009 * lvRnd(sd + 1)) * (i % 2 ? 1 : -1) + lvRnd(sd + 2) * Math.PI * 2;
      const al = 0.25 + 0.55 * Math.abs(Math.sin(now / 1700 + sd));
      c.fillStyle = rgba(WIRE, al * 0.5);
      c.beginPath(); c.arc(cx + Math.cos(an) * rr, cy + Math.sin(an) * rr * 0.92, 1.1, 0, Math.PI * 2); c.fill();
    }
    c.restore();
  }

  // ---- разряд: ломаная от электрода к стеклу с ответвлением
  if (burst > 0.04) {
    const a0 = lvRnd(cyc * 5.3) * Math.PI * 2, segs = 6, ca = Math.cos(a0), sa = Math.sin(a0), pts = [[cx, cy]];
    for (let q = 1; q <= segs; q++) {
      const t = q / segs, rr = R * 0.92 * t;
      const lat = (lvRnd(cyc * 7.1 + q) - 0.5) * R * 0.42 * Math.sin(t * Math.PI);
      pts.push([cx + ca * rr - sa * lat, cy + sa * rr + ca * lat]);
    }
    if (tn) {
      c.strokeStyle = A; c.lineWidth = 4; plPath(c, pts); c.stroke();
      c.strokeStyle = "#ffffff"; c.lineWidth = 1.6; plPath(c, pts); c.stroke();
      c.strokeStyle = A; c.lineWidth = 2;
      c.beginPath(); c.arc(cx, cy, R - 2, 0, Math.PI * 2); c.stroke();
    } else {
      for (const [w, col] of [[16, rgba(A, 0.14 * burst)], [6, rgba(WIRE, 0.7 * burst)], [2.2, rgba("#ffffff", burst)]]) {
        c.strokeStyle = col; c.lineWidth = w; plPath(c, pts); c.stroke();
      }
      const br = [pts[2], [pts[2][0] + (lvRnd(cyc * 3.3) - 0.5) * R * 0.7, pts[2][1] + (lvRnd(cyc * 4.1) - 0.5) * R * 0.7]];
      c.strokeStyle = rgba(WIRE, 0.5 * burst); c.lineWidth = 2.2; plPath(c, br); c.stroke();
      c.strokeStyle = rgba("#ffffff", 0.55 * burst); c.lineWidth = 2.2;
      c.beginPath(); c.arc(cx, cy, R - 1, 0, Math.PI * 2); c.stroke();
    }
  }

  // ---- блики на стекле (поверх всего)
  c.lineCap = "round";
  c.strokeStyle = tn ? "#ffffff" : "rgba(240,250,255,0.62)"; c.lineWidth = Math.max(1.6, R * 0.035);
  c.beginPath(); c.arc(cx, cy, R - 3, -2.45, -1.8); c.stroke();
  if (tn) { c.strokeStyle = B; c.lineWidth = 2; c.beginPath(); c.arc(cx, cy, R - 5, 0.5, 1.2); c.stroke(); }
  else { c.strokeStyle = rgba(A, 0.3); c.lineWidth = 1.2; c.beginPath(); c.arc(cx, cy, R - 5, 0.5, 1.2); c.stroke(); }

  // Рамка движения — шар с запасом на свечение, по плиткам 16×16. Всё вне её (стена, стол, книги, кружка,
  // подставка, статичный ореол) не меняется никогда и уходит один раз.
  const box = L.box, bx0 = Math.floor((cx - box) / 16) * 16, by0 = Math.floor((cy - box) / 16) * 16;
  const bx1 = Math.ceil((cx + box) / 16) * 16;
  // на квадратном экране в рамку входит и свет на столе: он вспыхивает вместе с разрядом
  let by1 = Math.ceil((cy + box) / 16) * 16;
  if (!L.wide && p.glow !== false) by1 = Math.max(by1, Math.ceil((L.desk + 32) / 16) * 16);
  const x0 = Math.max(0, bx0), y0 = Math.max(0, by0);
  return lvRet(1000 / fps, { until: Infinity, fps, rect: [x0, y0, Math.min(W, bx1) - x0, Math.min(H, by1) - y0] });
}

// «Ёлка» — рой огней кружится, собирается в ёлку, на макушке загорается звезда; дальше ёлка медленно вращается.
// Движется одна рамка (огни, звезда, падающий снег у ёлки). Свет за ёлкой, снежное поле и ёлочки вдали — статика: уходят один раз, свет — ещё и когда переходит от роя к ёлке и обратно.
// IPS: мягкие боке, сложение света, градиенты. TN: плоские ступени сияния, огни полным цветом от 3 px.
const FT_HUES = {
  // near — ближние огни, mid — основные, far — дальняя сторона; halo — сияние от центра к краю; odd — редкие огни
  ice: { near: "#ffffff", mid: ["#19c8ff", "#5fe0ff", "#1aa0ff"], far: "#0a5cff", halo: ["#0048b8", "#00308a", "#001848"], odd: "#ff7ad9" },
  gold: { near: "#ffffff", mid: ["#ffb52a", "#ffd76a", "#ff8c1a"], far: "#e05a00", halo: ["#8a3a00", "#5c2400", "#2c1000"], odd: "#ff4a4a" },
  green: { near: "#ffffff", mid: ["#2cff8c", "#9dffb8", "#12d860"], far: "#00a050", halo: ["#006a3c", "#00462a", "#002014"], odd: "#ffd23a" },
  party: { near: "#ffffff", mid: ["#ff4a5a", "#ffc62a", "#35e06a", "#3aa8ff", "#ff6ae0"], far: null, glow: "#2a50ff", halo: ["#001c70", "#001450", "#000a2c"], odd: "#ffffff" },
};
// цвет сияния отдельно от огней: auto — как у огней, theme — свой цвет
const FT_HALO = { blue: "#0064ff", cyan: "#00b4d8", violet: "#7a2bff", pink: "#ff2a9a", red: "#ff2418", amber: "#ff7a00", green: "#00c46a" };
const FT_OUT = 2400, FT_IN = 5600, FT_STAR = 900, FT_HOLD = 8000;      // рассыпается, собирается, звезда; сколько стоит ёлка и кружит рой
const FT_FPS = [[39400, 20], [53100, 15], [Infinity, 10]];               // рамка движения, px → кадров/с: плата занята не больше чем на 70 %

/** Цвет ярче или темнее в f раз; оттенок держится: ярче полного канала не становится. */
function ftLum(hex, f) {
  const c = rgb(hex), g = Math.min(f, 255 / Math.max(1, ...c));
  return "#" + c.map((v) => Math.round(v * g).toString(16).padStart(2, "0")).join("");
}

/** Сияние: {stops — от центра к краю или null, glow — свет самой ёлки (null — из цвета огней), f — его сила}. Светлый цвет
 *  гасится сильнее, чтобы огни не тонули. Ползунок «Яркость света» (power) умножает и фон, и свет самой ёлки. Для света «круг» и без света; остальное — ftlTone. */
function ftHalo(p, hue) {
  const kind = p.halo ?? "auto", f = clamp((Number.isFinite(+p.power) ? +p.power : 100) / 100, 0, 2);
  if (kind === "no") return { stops: null, glow: hue.glow ?? null, f: 1 };
  const { stops, glow } = ftHaloBase(p, hue, kind);
  return { stops: f > 0 ? stops.map((v) => ftLum(v, f)) : null, glow, f };
}
function ftHaloBase(p, hue, kind) {
  const base = kind === "theme" ? p.color : FT_HALO[kind];
  if (!base) return { stops: hue.halo, glow: hue.glow ?? null };
  const [r, g, b] = rgb(base), lum = (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255, q = Math.min(0.7, 0.28 / Math.max(0.01, lum));
  return { stops: [q, q * 0.68, q * 0.36].map((v) => mix("#000000", base, v)), glow: mix("#000000", base, Math.min(1, q * 1.3)) };
}

/** Раскладка: квадрат — ёлка по центру; широкий — левее центра с ёлочками вдали или (center) строго по центру без них.
 *  z — приближение всей сцены вместе с полом, 1 — обычное. Пока ёлка помещается, приближаемся к её середине; дальше звезда
 *  держится у верхнего края (sMin), а пол уходит вниз за экран: видимый конус тогда не шире рамки, которую тянет плата.
 *  X, Y — из сцены в пиксели экрана; rect — рамка движения по сетке 16, fps — под её площадь; sh, sv — полуширина и высота роя.
 *  tight — просят 30 кадров/с: на 240×240 рой собраннее, рамка 144 px вместо 176 — иначе плата занята на 90 %. */
function ftLayout(W, H, center, z, tight) {
  const k = Math.min(W, H) / 240, tn = Math.min(W, H) >= 320;
  let s;
  if (W > H * 1.2 && H >= 320) {                                            // 480×320; экран больше — та же композиция по центру
    const ox = Math.round((W - 480) / 32) * 16, oy = Math.round((H - 320) / 32) * 16;
    s = center ? { cx: 240, top: 76, base: 232, R: 58, sh: 82, sMin: 36, halo: [240, 146, 250, 160], far: [] }
      : { cx: 200, top: 60, base: 232, R: 60, sh: 74, sMin: 28, halo: [206, 140, 262, 160], far: [[44, 230, 92, 24], [350, 235, 122, 32], [430, 228, 80, 21]] };
    s = { ...s, wide: true, cx: s.cx + ox, top: s.top + oy, base: s.base + oy, hor: 218 + oy, halo: [s.halo[0] + ox, s.halo[1] + oy, s.halo[2], s.halo[3]], far: s.far.map(([x, y, h, q]) => [x + ox, y + oy, h, q]) };
  } else if (H > W * 1.2 && W >= 320) {                                     // повёрнутый большой экран
    const y0 = Math.round((H * 0.36) / 16) * 16;
    s = { wide: false, cx: Math.round(W / 32) * 16, top: y0 + 28, base: y0 + 182, R: 58, sh: 82, sMin: H - 280, hor: y0 + 168, halo: [W / 2, y0 + 92, 200, 215], far: [] };
  } else {
    const base = Math.round(H * 0.79);
    s = { wide: false, cx: Math.round(W / 2), top: base - 146 * k, base, R: 51 * k, sh: 78 * k, sMin: 38 * k, hor: base - Math.round(13 * k), halo: [W / 2, H * 0.5, W * 0.62, H * 0.46], far: [] };
  }
  const s0 = s.top - 4 * k, mid = (s0 + s.base) / 2, star = z < 1 ? s.hor - (s.hor - s0) * z : Math.max(Math.min(s0, s.sMin), mid - (mid - s0) * z);
  const X = (x) => s.cx + (x - s.cx) * z, Y = (y) => star + (y - s0) * z, base = Y(s.base), R = s.R * z, end = Math.min(H, base), sw = s.base - s.top;
  const cone = (R * (end - star)) / (base - star);                          // полуширина видимой части ёлки
  const sh = tight && !tn ? Math.min(s.sh * Math.min(1, z), (72 - 10 * Math.min(1, z)) * k) : z < 1 ? s.sh * z : tn ? Math.max(s.sh, Math.min(s.sh * z, cone - 6)) : s.sh;
  const half = Math.max(cone + 4 + (tn ? 2 : 4) * z, sh + 10 * k * Math.min(1, z)), a = (v, f) => f(v / 16) * 16;
  const x0 = Math.max(0, a(s.cx - half, Math.floor)), x1 = Math.min(W, a(s.cx + half, Math.ceil));
  const y0 = Math.max(0, a(star - 22 * k * (tn ? 0.75 : 1), Math.floor)), y1 = Math.min(H, a(base + R * 0.08 + 3, Math.ceil));
  const sv = z < 1 ? sw * z : tn ? Math.min(sw * z, y1 - y0 - 24) : sw, vis = (star + end) / 2;
  const hz = Math.pow(z, 0.6), area = (x1 - x0) * (y1 - y0);
  return { wide: s.wide, z, cx: s.cx, X, Y, top: Y(s.top), base, R, end, vis, sh, sv, hor: Y(s.hor), deep: H - s.hor, star, rect: [x0, y0, x1 - x0, y1 - y0], fps: FT_FPS.find(([px]) => area <= px)[1],
    halo: [X(s.halo[0]), Math.min(Y(s.halo[1]), Math.max(vis, s.halo[1])), s.halo[2] * hz, s.halo[3] * hz], far: s.far.map(([x, y, h, q]) => [X(x), Y(y), h * z, q * z]) };
}

/** Постоянные свойства огней: место на ёлке (h — высота 0…1, r — доля радиуса, a — угол) и место в рое. */
function ftLights(n) {
  return Array.from({ length: n }, (_, i) => {
    const h = 1 - Math.pow((i + 0.5) / n, 0.62), big = hash01(i + 3000);
    return { h, a: i * 2.39996 + (hash01(i + 40) - 0.5) * 1.5, r: 0.3 + 0.7 * Math.sqrt(hash01(i + 900)), s: 0.7 + 0.6 * big * big * big,
      ch: 0.03 + 0.94 * hash01(i + 1700), cr: 0.3 + 0.7 * Math.sqrt(hash01(i + 2100)), cs: 1 + 2.3 * Math.pow(hash01(i + 2500), 3),
      d: hash01(i + 3700), tw: hash01(i + 4100), c: hash01(i + 4500) };
  });
}

/** Круг: на TN — целые координаты, чтобы огонь не мерцал краем. */
function ftDot(c, x, y, r, tn) {
  c.beginPath(); c.arc(tn ? Math.round(x * 2) / 2 : x, tn ? Math.round(y * 2) / 2 : y, r, 0, Math.PI * 2); c.fill();
}

/** Снежное поле: точки гуще у горизонта, крупнее к зрителю. Приближается вместе со сценой; при отдалении поле шире и глубже. */
function ftSnow(c, W, H, L, k, tn, hue) {
  const far = L.z < 1, n = Math.round(((W * 0.95) / (tn ? 1.5 : 1)) / Math.min(1, L.z)), D = far ? (H - L.hor) / L.z : L.deep, zs = Math.pow(L.z, 0.8);
  for (let i = 0; i < n; i++) {
    const u = lvRnd(i + 5200), z = u * u, x0 = lvRnd(i + 6100) * W, x = far ? x0 : L.X(x0), y = L.hor + (z * (D - 6) + lvRnd(i + 6900) * 5) * L.z;
    if (y > H || x < -8 || x > W + 8) continue;
    const near = Math.max(0, 1 - Math.abs(x - L.cx) / (W * 0.5)), s = tn ? (z > 0.55 && i % 3 === 0 ? 3 : 2) : z > 0.3 ? 2 : lvRnd(i + 7300) > 0.6 ? 2 : 1, px = Math.max(tn ? 2 : 1, Math.round(s * zs));
    if (tn) c.fillStyle = lvRnd(i + 7700) > 0.45 ? "#ffffff" : exact565(hue.mid[0]);
    else c.fillStyle = rgba(mix("#ffffff", hue.mid[1], lvRnd(i + 7700) * 0.6), 0.3 + 0.35 * near + 0.35 * lvRnd(i + 8100));
    if (px > 3) ftDot(c, x, y, px / 2, tn);                                  // вблизи снежинка круглая
    else c.fillRect(Math.round(x), Math.round(y), px, px);
  }
}

/** Падающий снег внутри рамки: у её краёв хлопья гаснут (на TN — мельчают), чтобы граница не читалась;
 *  пока кружит рой, снег стихает (vis). part — за ёлкой (0) или перед ней (1). */
function ftFall(c, L, now, n, part, tn, hue, vis) {
  // на квадрате снег уже рамки: иначе меняется больше половины плиток 16×16, и пульт шлёт весь экран
  const zs = Math.pow(clamp(L.z, 0.6, 1.9), 0.8), pad = tn ? 0 : 16 + 26 * clamp((L.z - 1) / 0.4), x0 = L.rect[0] + pad, y0 = L.rect[1], w = L.rect[2] - 2 * pad, h = L.rect[3], yE = L.end + 2 - y0;
  for (let i = part; i < n; i += 2) {
    const T = 5200 + 4200 * hash01(i + 8200), u0 = now / T + hash01(i + 8300), cyc = Math.floor(u0), u = u0 - cyc;
    const x = 10 + hash01(i * 31 + (cyc % 100000) * 7 + 8400) * (w - 20) + Math.sin(u * 7 + i) * 5, y = 4 + u * (yE - 4);
    const ed = clamp(Math.min(x, w - x, y, Math.min(h, yE + 6) - y) / 22) * vis, big = part && hash01(i + 8500) > 0.5;
    if (ed < 0.15) continue;
    if (tn) {
      const s = ed < 0.5 ? 2 : Math.max(3, Math.round((big ? 4 : 3) * zs));
      c.fillStyle = part ? "#ffffff" : exact565(hue.mid[1]); c.fillRect(Math.round(x0 + x), Math.round(y0 + y), s, s);
    } else {
      c.fillStyle = rgba(part ? "#ffffff" : hue.mid[1], ed * (part ? 0.9 : 0.6)); ftDot(c, x0 + x, y0 + y, (big ? 1.9 : 1.3) * zs, false);
    }
  }
}

/** Снег по всему экрану: [хлопьев на 240×240, скорость, ветер]. Меняется весь кадр, поэтому частота — сколько успевает плата. */
const FT_ALL = { all: [45, 1, 0.1], heavy: [110, 1.15, 0.2], storm: [210, 1.6, 0.75] };
/** Хлопья от верха до низа экрана: дальние мелкие и медленные, ближние крупные и быстрые. part — за ёлкой (0) или перед ней (1). */
function ftFallAll(c, W, H, now, kind, part, tn, hue, z) {
  const [m, sp, wind] = FT_ALL[kind], k = Math.min(W, H) / 240, n = Math.round((m * W * H) / (tn ? 90000 : 57600)), zs = Math.pow(clamp(z, 0.6, 1.9), 0.6);
  for (let i = 0; i < n; i++) {
    const near = hash01(i + 8600);
    if ((near > 0.6 ? 1 : 0) !== part) continue;
    const v = (15 + 27 * near) * k * sp * (tn ? 0.8 : 1), T = ((H + 16) / v) * 1000, u0 = now / T + hash01(i + 8700), cyc = Math.floor(u0), u = u0 - cyc, span = W + 24;
    const x = (((hash01(i * 37 + (cyc % 100000) * 11 + 8800) * span + u * wind * H + Math.sin(u * 9 + i) * 6 * k) % span) + span) % span - 12, y = u * (H + 16) - 8;
    const col = part || i % 3 ? "#ffffff" : hue.mid[1];
    if (tn) { const s = Math.max(2, Math.round((2 + 2.4 * near) * zs)); c.fillStyle = exact565(col); c.fillRect(Math.round(x), Math.round(y), s, s); }
    else { c.fillStyle = rgba(col, 0.45 + 0.5 * near); ftDot(c, x, y, (0.8 + 1.3 * near) * k * zs, false); }
  }
}

/** Ёлочка вдали: те же огни, но неподвижные и одного-двух цветов. */
function ftFar(c, f, hue, tn, seed, z) {
  const [x, y, h, r] = f, n = Math.round((h * 0.62) / z);
  for (let i = 0; i < n; i++) {
    const t = 1 - Math.sqrt((i + 0.5) / n), a = i * 2.39996 + seed, rr = r * (1 - t) * (0.55 + 0.45 * lvRnd(i + seed * 91));
    const fr = Math.sin(a) > 0;
    c.fillStyle = exact565(fr || !hue.far ? hue.mid[i % hue.mid.length] : hue.far);
    const s = Math.max(2, Math.round((tn && fr ? 3 : 2) * z));
    c.fillRect(Math.round(x + Math.cos(a) * rr), Math.round(y - t * h + Math.sin(a) * rr * 0.16), s, s);
  }
  c.fillStyle = "#ffffff"; c.fillRect(Math.round(x) - 1, Math.round(y - h) - 4, 3, 3);
}

// Свет ёлки (настройка «Свет»): откуда он идёт и на что падает. Всё считается от точек раскладки L — звезда, горизонт, основание.
// a — цвет у источника, b — глубина; у сияния свои пары, чтобы спорило с огнями, а не повторяло их
const FTL_TONE = {
  ice: { a: "#1f7bff", b: "#1226b4", sky: ["#16ffa8", "#6a35ff"] },
  gold: { a: "#ff8a1c", b: "#a02800", sky: ["#14f0b4", "#1c5cff"] },
  green: { a: "#14d878", b: "#005c50", sky: ["#4cff6a", "#0a7cff"] },
  party: { a: "#4a6cff", b: "#5a1cc8", sky: ["#1cffb0", "#e02cff"] },
};
/** Цвета света: под цвет огней или свой; f — яркость 0…2. */
function ftlTone(p, hue) {
  const t = FTL_TONE[p.hue] ?? FTL_TONE.ice, own = p.halo === "theme" ? p.color : FT_HALO[p.halo];
  const f = p.halo === "no" ? 1 : clamp((Number.isFinite(+p.power) ? +p.power : 100) / 100, 0, 2);
  if (!own) return { ...t, f };
  const [r, g, b] = rgb(own), lum = (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255, a = mix("#000000", own, Math.min(1, 0.62 / Math.max(0.01, lum)));
  return { a, b: mix("#000000", a, 0.5), sky: [a, mix(a, "#3a20ff", 0.6)], f };
}
/** Спад света от 1 к 0 со степенью e. IPS — плавный, TN — n плоских ступеней с резкой границей. col(u) — цвет на расстоянии u. */
function ftlFade(tn, n, amp, col, e = 2) {
  const v = (u) => (1 - u) ** e * amp, out = [];
  if (!tn) { for (let i = 0; i <= 8; i++) out.push([i / 8, rgba(col(i / 8), Math.min(1, v(i / 8)))]); return out; }
  for (let i = 0; i < n; i++) { const s = rgba(col((i + 0.5) / n), Math.min(1, v((i + 0.35) / n))); out.push([i / n, s], [(i + 0.999) / n, s]); }
  return out.concat([[1, rgba(col(1), 0)]]);
}
/** Пятно света на снегу: сплюснуто перспективой и обрезано горизонтом. */
function ftlPool(c, g, rx, ry, amp) {
  const { W, H, L, tn, a, b } = g, y = L.base;
  if (L.hor >= H) return;
  c.save(); c.beginPath(); c.rect(0, Math.round(L.hor), W, H - Math.round(L.hor)); c.clip();
  c.translate(L.cx, y); c.scale(1, ry / rx);
  c.fillStyle = lvRadial(c, 0, 0, rx, ftlFade(tn, 4, amp, (u) => mix(a, b, u)), "rgba(0,0,0,0)");
  c.fillRect(-rx, -rx * 3, rx * 2, rx * 6); c.restore();
}
/** Пол (настройка «Пол»): snow — снежные волны, flat — ровный; amp — яркость 0…2. Цвет — от
 *  света. Неподвижен, виден на всю ширину и без света за ёлкой. IPS — мягкие склоны, TN — плоские ступени. */
function ftlFloor(c, g, kind, amp) {
  const { W, H, L, k, tn, a, b } = g, hor = Math.round(L.hor), D = H - hor, top = mix(a, "#ffffff", 0.22);
  if (D < 2 || amp <= 0) return;
  c.save(); c.beginPath(); c.rect(0, hor, W, D); c.clip(); c.globalCompositeOperation = tn ? "source-over" : "lighter";
  const n = kind === "flat" ? 1 : 4, wave = (i, x) => (i ? (Math.sin((x / W) * (5.2 + i * 1.3) + i * 2.1) * 0.62 + Math.sin((x / W) * (11 - i) + i * 4.4) * 0.38) * (1.5 + 2.2 * i) * k : 0);
  for (let i = 0; i < n; i++) {
    const y0 = hor + (D * i * (i + 2.2)) / (n * (n + 1.2)), h = kind === "flat" ? D : Math.max(10 * k, D * (0.34 + 0.14 * i)), v = amp * (0.5 - 0.06 * i);   // склоны к зрителю выше и спокойнее
    const path = (dy) => { c.beginPath(); c.moveTo(0, y0 + wave(i, 0) + dy); for (let x = 8; x < W + 8; x += 8) c.lineTo(x, y0 + wave(i, x) + dy); c.lineTo(W, H); c.lineTo(0, H); c.closePath(); c.fill(); };
    if (tn) {                                                               // ступени плотные: дальше — светлее, у каждой волны свой светлый гребень
      if (i) { c.fillStyle = exact565(mix("#000000", a, Math.min(1, amp * (0.62 - 0.08 * i)))); path(0); }
      c.fillStyle = exact565(mix("#000000", mix(a, b, i * 0.2), Math.min(1, amp * (0.34 - 0.055 * i)))); path(i ? 3 : 0);
      continue;
    }
    c.fillStyle = lvLinear(c, 0, y0 - 4 * k, 0, y0 + h, [[0, rgba(i ? top : a, Math.min(1, i ? v : v * 0.76))], [0.22, rgba(a, Math.min(1, v * 0.72))], [1, rgba(mix(a, b, 0.6), Math.min(1, kind === "flat" ? v * 0.22 : 0))]], "rgba(0,0,0,0)");
    path(0);
  }
  c.restore();
}
/** Отсвет от нижнего края экрана — когда сам пол уже не виден. */
function ftlLow(c, g, amp) {
  const { W, H, L, tn, a, b } = g, rx = W * 0.85;
  c.save(); c.translate(L.cx, H); c.scale(1, (H * 0.5) / rx);
  c.fillStyle = lvRadial(c, 0, 0, rx, ftlFade(tn, 5, amp, (u) => mix(a, b, u), 1.5), "rgba(0,0,0,0)"); c.fillRect(-rx, -rx, rx * 2, rx); c.restore();
}
/** Силуэт ели ярусами; o — на сколько он шире самой ёлки. */
function ftlFir(c, x, top, base, R, tiers, o = 0) {
  const pts = [[0, top - o * 1.5]], h = base - top;
  for (let i = 1; i <= tiers; i++) {
    const t = i / tiers, r = R * Math.pow(t, 0.95) + o, y = top + h * t + (i === tiers ? 0 : o * 0.25);
    pts.push([r, y]); if (i < tiers) pts.push([r * 0.66, y - h * 0.018]);
  }
  c.beginPath(); c.moveTo(x, pts[0][1]);
  for (const [px, y] of pts.slice(1)) c.lineTo(x + px, y);
  for (const [px, y] of pts.slice(1).reverse()) c.lineTo(x - px, y);
  c.closePath(); c.fill();
}

/** Ореол вокруг конуса ёлки: одинаковой толщины по всему контуру, углы скруглены. */
function ftlCone(c, x, top, base, R, o) {
  c.lineJoin = "round"; c.lineWidth = Math.max(0.1, o * 2);
  c.beginPath(); c.moveTo(x, top); c.lineTo(x + R, base); c.lineTo(x - R, base); c.closePath(); c.fill(); c.stroke();
}

const FTL = {
  /** Источник — звезда: лучи расходятся от неё шатром и гаснут вдали, на снегу лежит отсвет. Пока звезды нет — светит сам рой. */
  star(c, g) {
    const { W, H, L, k, tn, a, b, f, lv, swarm } = g, x = L.cx, y = swarm ? L.vis : L.star, hor = Math.min(H, Math.round(L.hor)), far = Math.hypot(Math.max(x, W - x), hor - y) * 1.1, n = tn ? 26 : 21;
    c.save(); c.beginPath(); c.rect(0, 0, W, hor); c.clip();
    if (!tn) { const r = far * 0.8; c.fillStyle = lvRadial(c, x, y, r, ftlFade(false, 4, (swarm ? 0.2 : 0.42) * f * lv, (u) => mix(a, b, u), 2.4), "rgba(0,0,0,0)"); c.fillRect(0, 0, W, hor); }
    for (let i = 0; i < n; i++) {
      const an = ((i + 0.5 + (lvRnd(i + 310) - 0.5) * 0.5) / n) * Math.PI * 2 + Math.PI / 2, dn = swarm ? (tn ? 0.72 : 1) : 0.5 + 0.5 * Math.sin(an), half = (tn ? 0.05 : 0.045) + 0.07 * lvRnd(i + 350);
      const len = far * (0.42 + 0.58 * dn) * (0.7 + 0.3 * lvRnd(i + 390)), amp = (0.2 + 0.5 * dn) * (0.55 + 0.45 * lvRnd(i + 430)) * f * lv;
      const wedge = (w, l) => { c.beginPath(); c.moveTo(x, y); c.lineTo(x + Math.cos(an - w) * l, y + Math.sin(an - w) * l); c.lineTo(x + Math.cos(an + w) * l, y + Math.sin(an + w) * l); c.closePath(); c.fill(); };
      if (tn && !swarm && dn > 0.977) continue;                                      // плоский луч прямо за ёлкой резал бы её полосами
      if (tn) {                                                            // на TN луч — игла из трёх вложенных плоских ступеней: сходит на нет, кругов и обрубков нет
        for (const [l, w, m, u] of [[1, 1, 0.22, 1], [0.7, 0.66, 0.2, 0.6], [0.42, 0.4, 0.3, 0.1]]) {
          const q = len * l * (i % 2 ? 0.66 : 1.05), h = half * 0.95 * w, r = q * 0.46;
          c.fillStyle = rgba(mix(a, b, u), Math.min(1, m * (0.45 + 0.75 * dn) * f * lv));
          c.beginPath(); c.moveTo(x, y); c.lineTo(x + Math.cos(an - h) * r, y + Math.sin(an - h) * r); c.lineTo(x + Math.cos(an) * q, y + Math.sin(an) * q); c.lineTo(x + Math.cos(an + h) * r, y + Math.sin(an + h) * r); c.closePath(); c.fill();
        }
      } else for (let j = 1; j <= 5; j++) {
        const u0 = Math.min(0.6, (L.sh * 0.95) / len), at = (u, v) => [u, rgba(mix(a, b, u), Math.min(1, (amp * v) / 1.9))];   // лучи роя выходят из-за шара: внутри него приглушены, иначе в середине узел
        c.fillStyle = lvRadial(c, x, y, len, swarm ? [at(0, 0), at(u0 * 0.5, 0.14), at(u0, 0.75), at((1 + u0) / 2, 0.3), at(1, 0)] : ftlFade(false, 4, amp / 2.6, (u) => mix(a, b, u), 1.35), "rgba(0,0,0,0)");
        wedge((half * 1.5 * j) / 5, len * 1.1);
      }
    }
    c.restore();
    ftlPool(c, g, W * 0.5, 36 * k * L.z, 0.7 * f * lv);
  },
  /** Источник — за горизонтом: зарево над дальним лесом, лес — чёрным силуэтом, по снегу стелется отсвет. */
  dawn(c, g) {
    const { W, H, L, k, tn, a, b, f, lv } = g, x = L.cx, hor = Math.min(Math.round(L.hor), H), z = Math.min(L.z, 1.4);   // пол за экраном — лес встаёт на нижний край
    c.save(); c.beginPath(); c.rect(0, 0, W, Math.min(H, hor)); c.clip();
    for (const [rx, ry, amp, n, e] of tn ? [[W * 1.15, H * 0.5, 0.72, 6, 1.5]] : [[W * 1.05, H * 0.74, 0.62, 6, 1.5], [W * 0.75, H * 0.26, 0.6, 3, 1.5]]) {
      c.save(); c.translate(x, hor); c.scale(1, ry / rx);
      c.fillStyle = lvRadial(c, 0, 0, rx, ftlFade(tn, n, amp * f * lv, (u) => mix(a, b, Math.min(1, u * 1.5)), e), "rgba(0,0,0,0)"); c.fillRect(-rx, -rx, rx * 2, rx); c.restore();
    }
    c.globalCompositeOperation = "source-over";
    for (const [layer, step, hh, col] of [[0, 12, 46, mix("#000000", b, 0.42 * Math.min(1, f) * lv)], [1, 15, 30, "#000000"]]) {
      c.fillStyle = tn ? exact565(col) : col;
      for (let i = 0, n = Math.ceil(W / (step * k * z)) + 2; i < n; i++) {
        const fx = (i - 0.5 + 0.7 * lvRnd(i + 510 + layer * 90)) * step * k * z, d = Math.min(1, Math.abs(fx - x) / (W * 0.5)), h = hh * k * z * (0.3 + 0.7 * d) * (0.6 + 0.6 * lvRnd(i + 550 + layer * 90));
        ftlFir(c, fx, hor - h, hor + 1, h * 0.25 + 1.5 * k, 4);
      }
      c.fillRect(0, hor - Math.round((layer ? 2 : 5) * k * z), W, 8 * k * z);
    }
    c.restore();
    ftlPool(c, g, W * 0.75, 34 * k * z, 0.55 * f * lv);
  },
  /** Полярное сияние: складчатые занавеси через всё небо, ёлка — перед ними. Новый рисунок — каждый цикл. */
  aurora(c, g) {
    const { W, H, L, k, tn, sky, f, lv, cyc } = g, hor = Math.min(H, Math.round(L.hor)), [lo, hi] = sky;
    c.save(); c.beginPath(); c.rect(0, 0, W, hor); c.clip();
    for (let s = 0; s < 2; s++) {
      const r = (i) => lvRnd((cyc % 1000) * 17 + s * 101 + i + 700), n = Math.round(tn ? W / 5 : W / 1.5), y0 = hor * (s ? 0.5 : 0.74), A0 = hor * (s ? 0.1 : 0.13), ph = r(1) * 6.28, ph2 = r(2) * 6.28, dir = r(3) > 0.5 ? 1 : -1;
      for (let i = 0; i <= n; i++) {
        const u = i / n, v = dir > 0 ? u : 1 - u, fold = tn ? 0 : Math.sin(v * 15 + ph2) * W * 0.035 + Math.sin(v * 31 + ph) * W * 0.012;
        const x = (u * 1.16 - 0.08) * W + fold, y = y0 + Math.sin(v * 4.6 + ph) * A0 + Math.sin(v * 11 + ph2) * A0 * 0.35 - v * hor * 0.16;
        const ray = 0.5 + 0.28 * Math.sin(v * 47 + ph) + 0.22 * Math.sin(v * 83 + ph2 * 2), env = Math.sin(Math.PI * clamp(u * 0.9 + 0.05)) ** 0.5 * (0.74 + 0.26 * Math.sin(v * 7 + ph2));
        const h = hor * (s ? 0.34 : 0.5) * (0.55 + 0.45 * ray), amp = (s ? 0.5 : 0.85) * env * (0.45 + 0.55 * ray) * f * lv;
        if (amp < 0.03) continue;
        if (tn) {                                                          // на TN — плоские полосы: низ полным цветом, выше — темнее и тоньше
          const X = Math.round(i * 5), B = Math.round(y / 2) * 2, q = Math.min(1, amp * 1.5);
          for (const [p0, p1, col, m] of [[0.3, 1, hi, 0.28], [0.1, 0.5, mix(lo, hi, 0.5), 0.45], [0, 0.16, lo, 0.8]]) { c.fillStyle = exact565(mix("#000000", col, m * q)); c.fillRect(X, Math.round(B - h * p1), 4, Math.round(h * (p1 - p0))); }
        } else {
          const w = 3.4 * k, m = amp * 0.72;
          c.fillStyle = lvLinear(c, 0, y + 7 * k, 0, y - h, [[0, rgba(lo, 0)], [0.1, rgba(lo, Math.min(1, m))], [0.3, rgba(mix(lo, hi, 0.3), m * 0.55)], [0.62, rgba(hi, m * 0.36)], [1, rgba(hi, 0)]], "rgba(0,0,0,0)");
          c.fillRect(x - w / 2, y - h, w, h + 7 * k);
        }
      }
    }
    c.restore();
    ftlPool(c, { ...g, a: lo, b: hi }, W * 0.7, 30 * k * L.z, 0.24 * f * lv);
  },
  /** Свет падает на лёд: небо чёрное, под ёлкой — пятно и вытянутое отражение её огней. */
  ice(c, g) {
    const { W, H, L, k, tn, a, f, lv, hue, swarm } = g, z = L.z, y0 = L.base, D = H - y0, n = tn ? 90 : 120;
    if (D < 20 * k) return ftlLow(c, g, 0.6 * f * lv);                         // крупная ёлка: льда не видно — только его отсвет снизу
    ftlPool(c, g, W * 0.56, 50 * k * z, 0.8 * f * lv);
    for (let i = 0; i < n; i++) {                                           // огонь на высоте t отражается на глубине t; чем дальше от ёлки, тем длиннее и бледнее
      const t = 1 - Math.sqrt((i + 0.5) / n), u = lvRnd(i + 610) * 2 - 1, w0 = swarm ? L.sh * Math.sqrt(1 - (1.7 * t - 0.85) ** 2) : L.R * (1 - t * 0.9), x = L.cx + u * w0, y = y0 + 3 * k * z + t * D * 1.02 + (1 - Math.abs(u)) * 4 * k, fade = (1 - t) ** 1.1;
      const col = lvRnd(i + 660) > 0.88 ? "#ffffff" : hue.mid[i % hue.mid.length], m = Math.min(1, fade * f * lv);
      if (tn) { c.fillStyle = exact565(mix("#000000", col, Math.min(1, 0.35 + 0.65 * fade) * Math.min(1, f * lv))); const w = 3 + Math.round(t * 9); c.fillRect(Math.round(x - w / 2), Math.round(y / 3) * 3, w, 2); }
      else { const h = (9 + 16 * t) * k, w = (1.8 + 1.8 * lvRnd(i + 690)) * k; c.fillStyle = lvLinear(c, 0, y - h * 0.3, 0, y + h, [[0, rgba(col, 0)], [0.25, rgba(col, m * 0.85)], [1, rgba(a, 0)]], "rgba(0,0,0,0)"); c.fillRect(x - w / 2, y - h * 0.3, w, h * 1.3); }
    }
  },
  /** Свет идёт от всего контура ёлки (или роя): ореол одной толщины вокруг огней, а не от точки. */
  shape(c, g) {
    const { W, H, L, k, tn, a, b, f, lv, swarm } = g, z = L.z, n = tn ? 5 : 26, max = 58 * k * Math.min(1.4, z);
    c.save(); c.beginPath(); c.rect(0, 0, W, Math.min(H, Math.round(L.hor))); c.clip();
    for (let i = 0; i < n; i++) {
      const u = 1 - (i + 0.5) / n;
      c.fillStyle = c.strokeStyle = exact565(mix("#000000", mix(a, b, u), Math.min(1, 0.62 * f * lv * (1 - u) ** 1.5)));
      c.globalCompositeOperation = "lighten";                               // слои вложены: виден самый светлый, ореолы роя и ёлки не спорят
      if (swarm) { c.save(); c.translate(L.cx, L.vis); c.scale(1, (L.sv / 2 + max * u) / (L.sh + max * u)); ftDot(c, 0, 0, L.sh + max * u, false); c.restore(); }
      else ftlCone(c, L.cx, L.top + 8 * k, L.base, L.R * 0.8, max * u + 1);
    }
    c.restore();
    ftlPool(c, g, L.R + max * 1.3, 30 * k * z, 0.8 * f * lv);
  },
};
const FTL_MIX = ["star", "aurora", "dawn", "ice", "shape"];                // «каждый раз другой»: по кругу, смена — когда ёлка рассыпается
const FTL_MS = 900;                                                      // один свет перетекает в другой

/** Что светит в момент t цикла n: [[вид, рой ли, номер рисунка, доля], …] и ключ — сменился ключ, значит, уходит весь экран.
 *  Свет горит всегда. Лучи, отражение и ореол у роя свои: лучи переходят к звезде, когда она загорается, остальное — на
 *  полпути сборки. Полярное сияние меняет рисунок раз в цикл, зарево неподвижно. steps — за сколько кадров перетекает. */
function ftlPlan(p, n, t, show, steps) {
  const kind = (i) => (p.light === "mix" ? FTL_MIX[((i % 5) + 5) % 5] : FTL[p.light] ? p.light : "star");
  const was = kind(n - 1), now = kind(n), in0 = now === "star" ? show : show - 3250, up = t >= in0;
  const x = clamp((t - (up ? in0 : was === "star" ? 0 : 750)) / FTL_MS), q = Math.ceil(x * steps) / steps;
  const a = up ? [now, true, n] : [was, false, n - 1], b = up ? [now, false, n] : [now, true, n];
  const id = ([v, swarm, i]) => v + (v === "aurora" ? i : v !== "dawn" && swarm ? "~" : "");
  const list = id(a) === id(b) || q >= 1 ? [[...b, 1]] : q <= 0 ? [[...a, 1]] : [[...a, 1 - q], [...b, q]].sort((m, o) => (o[0] === "dawn") - (m[0] === "dawn"));   // лес зарева чёрный — он ложится первым
  return { list, key: list.map((v) => `${id(v)} ${v[3].toFixed(2)}`).join() };
}

function ftDraw(c, st, p, th, W, H, mem) {
  const now = st.now, z = Math.max(0.5, Math.min(2.5, (+p.size || 100) / 100)), L = ftLayout(W, H, p.place === "center", z, +p.fps >= 30);
  const tn = Math.min(W, H) >= 320, k = Math.min(W, H) / 240, red = reduced(p), [fx, fy, fw, fh] = L.rect, all = !red && FT_ALL[p.snow] ? p.snow : null;
  const own = +p.fps || 0, fps = own ? lvFpsOf(p, own) : all ? (p.$share < 1 ? FT_FPS.find(([px]) => W * H * p.$share <= px)[1] : W * H > 80000 ? 5 : 10) : lvFpsOf(p, L.fps);   // авто: весь кадр успевает 10 раз в секунду на 240×240 и 5 — на 480×320; уменьшенный — чаще
  const zt = z < 1 ? 0.5 + 0.5 * z : z, zw = z < 1 ? zt : 1 + (tn ? 0.4 : 0.15) * (z - 1), zv = z < 1 ? zt : 1 + 0.5 * (z - 1);   // крупность огней на ёлке, в рое и звезды
  const hue = FT_HUES[p.hue] ?? FT_HUES.ice, { stops, glow, f: gf } = ftHalo(p, hue);
  const N = Math.round(Math.max(80, Math.min(360, +p.lights || 260)) * (tn ? 1.3 : 1));   // большому экрану — больше огней
  if (mem.ftN !== N) { mem.ftN = N; mem.ft = ftLights(N); }

  // ---- время: hold < 0 — дольше стоит ёлка, hold > 0 — дольше кружит рой; вторая половина цикла при этом не меняется
  const hold = Math.max(-60, Math.min(60, +p.hold || 0)) * 1000, tW = FT_HOLD + Math.max(0, hold), tT = FT_HOLD + Math.max(0, -hold);
  const show = FT_OUT + tW + FT_IN, C = show + FT_STAR + tT, t = now % C;   // цикл: рассыпалась → рой → собралась → звезда → стоит
  const gather = (d) => {                                                   // 1 — на ёлке, 0 — в рое; d — очередь огня
    if (t >= show) return 1;
    return t < FT_OUT + tW ? 1 - easeInOutCubic(clamp((t - d * 900) / (FT_OUT - 900))) : easeInOutCubic(clamp((t - FT_OUT - tW - d * 2200) / (FT_IN - 2200)));
  };
  // рой поворачивается на целое число оборотов за представление: в начале и в конце — плавно, стыка циклов не видно
  const ra = FT_OUT, turn = t >= show ? 0 : (t < ra ? (t * t) / (2 * ra) : t > show - ra ? show - ra - (show - t) ** 2 / (2 * ra) : t - ra / 2) / (show - ra);
  const whirl = turn * Math.PI * 2 * Math.max(1, Math.round(show / 20000));
  const tS = t - show, star = t < 500 ? 1 - t / 500 : clamp(tS / FT_STAR);   // звезда: гаснет сразу, загорается последней
  const flash = tS > 0 && tS < 1600 ? Math.sin((Math.PI * tS) / 1600) : 0;
  const body = gather(0.5), spin = (now / 1000) * 0.42 * ((+p.speed || 100) / 100);
  const wv = (now % 9000) / 2600 - 0.2;                              // волна блеска снизу вверх раз в 9 с

  // ---- статика: сияние, дальние ёлочки, снег
  c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
  // свет горит весь цикл. Ступенями: весь экран уходит пять раз, между ними — обычная рамка. На большом экране весь кадр
  // стоит плате 130 мс, поэтому ступень одна
  const round = p.light === "round", g = { W, H, L, k, tn, hue, ...ftlTone(p, hue) }, shine = !round && p.halo !== "no" && g.f > 0;
  const plan = shine ? ftlPlan(p, Math.floor(now / C), t, show, tn || red ? 1 : 5) : { list: [], key: "" }, flare = shine && mem.ftl !== undefined && mem.ftl !== plan.key;
  mem.ftl = plan.key;
  if (round && stops) {
    const [hx, hy, hw, hh] = L.halo;
    c.save(); c.translate(hx, hy); c.scale(1, hh / hw);                     // на TN ложится ступенями по 8 — это фон, не смысл
    c.fillStyle = lvRadial(c, 0, 0, hw, [[0, stops[0]], [0.35, stops[1]], [0.7, stops[2]], [1, "#000000"]], stops[2]);
    c.fillRect(-hw, -hw, hw * 2, hw * 2); c.restore();
  }
  if (p.floor !== "no") ftlFloor(c, g, p.floor, clamp((Number.isFinite(+p.fpower) ? +p.fpower : 100) / 100, 0, 2));   // до света: его пятно ложится на пол
  for (const [kind, swarm, cyc, lv] of plan.list) { c.save(); c.globalCompositeOperation = "lighter"; FTL[kind](c, { ...g, swarm, cyc, lv }); c.restore(); }
  for (let i = 0; i < L.far.length; i++) ftFar(c, L.far[i], hue, tn, i * 3 + 1, z);
  ftSnow(c, W, H, L, k, tn, hue);
  if (all) ftFallAll(c, W, H, now, all, 0, tn, hue, z);
  for (let i = 0; i < (all ? 0 : L.wide ? 34 : 16); i++) {                            // снежинки в воздухе — неподвижны, вне рамки
    const x = Math.round(lvRnd(i + 9100) * (W - 6)) + 2, y = Math.round(lvRnd(i + 9500) * Math.min(H, L.hor) * 0.9) + 4, s = Math.max(tn ? 2 : 1, Math.round((tn ? 2 + (i % 4 === 0) : 1 + (i % 3 === 0)) * Math.min(1.8, z)));
    if (x > fx - 4 && x < fx + fw && y > fy - 4 && y < fy + fh) continue;
    c.fillStyle = tn ? (i % 2 ? "#ffffff" : exact565(hue.mid[0])) : rgba("#ffffff", 0.35 + 0.4 * lvRnd(i + 9900));
    c.fillRect(x, y, s, s);
  }

  // ---- всё движущееся — строго внутри рамки
  c.save(); c.beginPath(); c.rect(fx, fy, fw, fh); c.clip();
  c.globalCompositeOperation = "lighter";
  const treeH = L.base - L.top, yS = L.vis + L.sv / 2 + 2 * k;
  if (round) {                                                                         // свет самой ёлки; к краю рамки — ноль
    const gy = L.vis + (L.end - L.star) * 0.05, gr = fw / 2, low = L.base > H ? Infinity : (fy + fh - gy) / gr;   // пол за экраном — свет идёт до низа
    const gb = z > 1 && !tn ? 0.8 : body;                                   // крупная ёлка на квадрате: свет ровный, иначе меняется больше половины плиток
    c.save(); c.translate(L.cx, gy); c.scale(1, Math.min(1.12, low, (gy - fy) / gr));
    c.fillStyle = lvRadial(c, 0, 0, gr, [[0, rgba(glow ?? hue.mid[0], Math.min(1, (0.2 + 0.28 * gb) * gf))], [0.45, rgba(glow ?? hue.far, Math.min(1, (0.1 + 0.14 * gb) * gf))], [1, rgba(glow ?? hue.far, 0)]], "rgba(0,0,0,0)");
    c.fillRect(-gr, -gr, gr * 2, gr * 2); c.restore();
  } else if (g.f > 0) {                                                      // то же для нового света: по силуэту ёлки, у роя — по его шару
    if (body < 1) {
      const ry = L.sv / 2, lit = (1 - body) * g.f;
      c.save(); c.translate(L.cx, L.vis); c.scale(1, ry / L.sh);
      c.fillStyle = lvRadial(c, 0, 0, L.sh, tn ? ftlFade(true, 3, 0.4 * lit, (u) => mix(g.a, g.b, u), 1) : [[0, rgba(g.a, Math.min(1, 0.3 * lit))], [0.6, rgba(g.a, Math.min(1, 0.2 * lit))], [1, rgba(g.b, 0)]], "rgba(0,0,0,0)");
      c.fillRect(-L.sh, -L.sh, L.sh * 2, L.sh * 2); c.restore();
    }
    const m = tn ? 3 : 9, bot = Math.min(L.base, fy + fh), o1 = Math.max(0, Math.min(fw / 2 - L.R - 1, 16 * k));
    c.save(); c.beginPath(); c.rect(fx, fy, fw, bot - fy); c.clip();
    for (let i = 0; i < m; i++) { const u = 1 - (i + 0.5) / m; c.fillStyle = rgba(mix(g.a, g.b, u * 0.8), Math.min(1, (tn ? 0.11 : 0.036) * g.f * body)); ftlFir(c, L.cx, L.top + 10 * k * (1 - u), L.base, L.R * (0.45 + 0.55 * u), 5, o1 * Math.max(0, u - 0.4)); }
    c.restore();
  }
  if (tn || (round && glow)) c.globalCompositeOperation = "source-over";               // огни на TN и поверх чужого цвета — без сложения

  const calm = clamp(body * 2.5 - 1.5), flakes = red ? 0 : { few: 14, many: 34 }[p.snow] ?? 0;
  ftFall(c, L, now, flakes, 0, tn, hue, calm);                                    // половина снега — за ёлкой, половина — перед ней
  const pts = [];
  for (let i = 0; i < N; i++) {
    if (red && i % 2) continue;
    const l = mem.ft[i], q = gather(l.d), w = 1 - q;
    const a = l.a + spin + whirl + w * (2.6 + 1.6 * l.d);
    const rT = L.R * Math.pow(1 - l.h, 1.06) * l.r, rC = L.sh * l.cr * Math.sqrt(1 - Math.pow(1.9 * l.ch - 0.95, 2));
    const r = rT * q + rC * w, zz = Math.sin(a);
    const yT = L.base - l.h * (treeH - 2 * k), yC = yS - l.ch * (L.sv - 8 * k) + Math.sin(now / 1300 + i) * 4 * k;
    const y = yT * q + yC * w + zz * r * 0.12;
    if (y < H + 12 * z) pts.push([L.cx + Math.cos(a) * r, y, zz, l, w, i]);
  }
  pts.sort((m, n) => m[2] - n[2]);                                          // дальняя сторона — первой
  for (const [x, y, zz, l, w, i] of pts) {
    const tw = 0.5 + 0.5 * Math.sin(now / (500 + 900 * l.tw) + l.tw * 40), wave = Math.max(0, 1 - Math.abs(l.h - wv) * 7) * (1 - w);
    const lit = clamp(0.3 + 0.16 * zz + 0.55 * tw * (1 - w * 0.5) + wave * 0.6);
    const own = l.c > 0.975 ? hue.odd : hue.mid[i % hue.mid.length], back = hue.far ?? own;
    const r = (1.55 + 0.35 * zz) * (tn ? 1.2 : k) * (zt + (zw - zt) * w) * l.s * (1 + w * (l.cs * (tn ? 0.8 : 1) - 0.2)) * (1 + wave * 0.35);
    if (tn) {
      c.fillStyle = exact565(zz < -0.25 ? back : lit > 0.78 && w < 0.6 ? hue.near : own);
      ftDot(c, x, y, Math.max(1.6, r * 0.95), true);
    } else {
      const al = (0.25 + 0.75 * lit) * (1 - w * 0.35);
      c.fillStyle = rgba(zz < -0.3 ? back : own, al * (0.3 - 0.1 * w)); ftDot(c, x, y, r * 2.1, false);
      c.fillStyle = rgba(zz < -0.3 ? back : own, al); ftDot(c, x, y, r, false);
      if (lit > 0.62 && w < 0.7) { c.fillStyle = rgba(hue.near, (lit - 0.4) * 1.4 * (1 - w)); ftDot(c, x, y, r * 0.72, false); }
    }
  }

  ftFall(c, L, now, flakes, 1, tn, hue, calm);

  // ---- звезда и лучи: гаснут к краю рамки
  if (star > 0) {
    const sx = L.cx, sy = L.star, R0 = Math.min(sy - fy, 30 * k * zv) * (0.86 + 0.06 * Math.sin(now / 700)) * star;
    const R1 = tn ? R0 : Math.min(fw / 2 - 6, 64 * k * zv) * star * (0.8 + 0.2 * flash);   // вбок: на IPS — мягкий длинный блик, на TN он читался бы палкой — все лучи равны
    const rays = tn ? 8 : 14;
    c.lineCap = "round";
    for (let i = 0; i < rays; i++) {
      const a = (i / rays) * Math.PI * 2 + Math.PI / 2, side = Math.abs(Math.cos(a));
      const len = (R0 + (R1 - R0) * side * side) * (0.72 + 0.28 * Math.sin(tn ? now / 1000 + (i % 2) * 2 : now / (900 + i * 70) + i * 2.1)) * (i % 2 ? 0.62 : 1);
      const ex = sx + Math.cos(a) * len, ey = sy + Math.sin(a) * len * (Math.sin(a) > 0 ? 0.9 : 1);
      if (tn) { c.strokeStyle = i % 2 ? exact565(hue.mid[1]) : "#ffffff"; c.lineWidth = 3; }
      else { c.strokeStyle = lvRadial(c, sx, sy, Math.max(1, len), [[0, rgba("#ffffff", 0.75 * star)], [0.3, rgba(hue.mid[1], 0.32 * star)], [1, rgba(hue.mid[0], 0)]], "rgba(0,0,0,0)"); c.lineWidth = i % 2 ? 2 : 3; }
      c.beginPath(); c.moveTo(sx, sy); c.lineTo(tn ? sx + (ex - sx) * 0.62 : ex, tn ? sy + (ey - sy) * 0.62 : ey); c.stroke();
    }
    if (!tn) {
      const g = Math.max(1, Math.min(sy - fy, (15 + 9 * flash) * k * zv) * star);
      c.fillStyle = lvRadial(c, sx, sy, g, [[0, rgba("#ffffff", 0.9)], [0.3, rgba(hue.mid[1], 0.45)], [1, rgba(hue.mid[0], 0)]], "rgba(0,0,0,0)");
      ftDot(c, sx, sy, g, false);
    }
    c.fillStyle = "#ffffff"; ftDot(c, sx, sy, (3.2 + 1.2 * flash) * k * zv * star, tn);
  }
  c.restore();
  if (all) ftFallAll(c, W, H, now, all, 1, tn, hue, z);
  return lvRet(1000 / fps, { until: Infinity, fps, rect: all || flare ? [0, 0, W, H] : L.rect, steady: true });   // неподвижный фон во весь экран: под нагрузкой — только реже
}

/** Умолчания скина (цвета — из темы): основа настроек, когда сохранённых нет. */
const lvSkinDefaults = (sk, th) => Object.fromEntries(sk.params.map((d) => [d.key, d.type === "color" ? th[d.theme] : d.def]));

// ---------- «Солнце» ----------
// Шар плазмы на большую часть экрана. Поверхность — трёхмерный шум, по которому едет сфера: рисунок и кипит, и
// вращается, без швов и полюсов. Имена — с приставкой su.
const SU_N = 64, SU_M = 63;           // объём шума 64³, замкнут по всем осям
const SU_FALL = 1100;                 // падающая звезда, мс: весь экран в движении — не дольше 1,5 с
let suVol = null;

/** Объём фрактального шума 0…1 (четыре октавы, замкнут). Строится один раз, ~30 мс. */
function suNoise() {
  if (suVol) return suVol;
  const N = SU_N, acc = new Float32Array(N * N * N);
  [[4, 1], [8, 0.6], [16, 0.38], [32, 0.24]].forEach(([n, amp], o) => {
    const g = new Float32Array(n * n * n), s = N / n, m = n - 1;
    for (let i = 0; i < g.length; i++) g[i] = hash01(i * 7 + o * 100003 + 11);
    const I = new Int32Array(N), F = new Float32Array(N);
    for (let i = 0; i < N; i++) { const x = i / s, f = x - Math.floor(x); I[i] = Math.floor(x); F[i] = f * f * (3 - 2 * f); }
    for (let z = 0, at = 0; z < N; z++) {
      const z0 = I[z] * n * n, z1 = ((I[z] + 1) & m) * n * n, fz = F[z];
      for (let y = 0; y < N; y++) {
        const y0 = I[y] * n, y1 = ((I[y] + 1) & m) * n, fy = F[y], a = z0 + y0, b = z0 + y1, c = z1 + y0, d = z1 + y1;
        for (let x = 0; x < N; x++, at++) {
          const x0 = I[x], x1 = (x0 + 1) & m, fx = F[x];
          const p = g[a + x0] + (g[a + x1] - g[a + x0]) * fx, q = g[b + x0] + (g[b + x1] - g[b + x0]) * fx;
          const r = g[c + x0] + (g[c + x1] - g[c + x0]) * fx, t = g[d + x0] + (g[d + x1] - g[d + x0]) * fx;
          const u = p + (q - p) * fy, v = r + (t - r) * fy;
          acc[at] += amp * (u + (v - u) * fz);
        }
      }
    }
  });
  let sum = 0, sq = 0;
  for (const v of acc) { sum += v; sq += v * v; }
  const mean = sum / acc.length, dev = Math.sqrt(sq / acc.length - mean * mean);
  for (let i = 0; i < acc.length; i++) acc[i] = Math.max(0, Math.min(1, 0.5 + ((acc[i] - mean) / dev) * 0.21));
  return (suVol = acc);
}
/** Шум в точке: координаты в клетках объёма, любые больше −4096. */
function suV(v, x, y, z) {
  x += 4096; y += 4096; z += 4096;
  const xi = x | 0, yi = y | 0, zi = z | 0, fx = x - xi, fy = y - yi, fz = z - zi;
  const x0 = xi & SU_M, x1 = (xi + 1) & SU_M, y0 = (yi & SU_M) << 6, y1 = ((yi + 1) & SU_M) << 6, z0 = (zi & SU_M) << 12, z1 = ((zi + 1) & SU_M) << 12;
  const a = v[z0 + y0 + x0], b = v[z0 + y1 + x0], c = v[z1 + y0 + x0], d = v[z1 + y1 + x0];
  const p = a + (v[z0 + y0 + x1] - a) * fx, q = b + (v[z0 + y1 + x1] - b) * fx, r = c + (v[z1 + y0 + x1] - c) * fx, t = d + (v[z1 + y1 + x1] - d) * fx;
  const u = p + (q - p) * fy, w = r + (t - r) * fy;
  return u + (w - u) * fz;
}
const suStep = (a, b, x) => { const t = x <= a ? 0 : x >= b ? 1 : (x - a) / (b - a); return t * t * (3 - 2 * t); };

// ---------- цвет ----------
const SU_HUES = {
  gold: [[0, "#360700"], [0.16, "#7c1a00"], [0.32, "#c43e06"], [0.48, "#f58a1c"], [0.64, "#ffc654"], [0.8, "#ffeea0"], [1, "#fffdf0"]],
  amber: [[0, "#000000"], [0.16, "#2c0e00"], [0.34, "#8a3c00"], [0.52, "#d87808"], [0.7, "#ffab38"], [0.86, "#ffe4b0"], [1, "#ffffff"]],
  lava: [[0, "#120000"], [0.18, "#5a0400"], [0.38, "#b81400"], [0.58, "#f54808"], [0.76, "#ff9428"], [0.9, "#ffd878"], [1, "#fff6d8"]],
  blue: [[0, "#00041c"], [0.18, "#06206a"], [0.36, "#0c4cc8"], [0.54, "#2c8cff"], [0.72, "#86c8ff"], [0.88, "#d4eeff"], [1, "#ffffff"]],
};
function suStops(p) {
  if (p.hue !== "own") return SU_HUES[p.hue] ?? SU_HUES.gold;
  const v = vivid(p.color);
  return [[0, mix("#000000", v, 0.07)], [0.2, mix("#000000", v, 0.36)], [0.5, mix("#000000", v, 0.85)], [0.68, v], [0.86, mix(v, "#ffffff", 0.6)], [1, "#ffffff"]];
}
/** Таблицы 256 цветов: disc — поверхность, glow — плазма вокруг (0 — чёрный, ложится сложением света).
 *  TN: на поверхности один канал всегда 255, плазма — четырьмя плоскими ступенями по форме языков. */
function suTables(p, tn) {
  const stops = suStops(p), b = Math.max(0.1, Math.min(2, (p.bright ?? 100) / 100)), low = Math.min(1, b), dim = low ** 0.45, cool = Math.max(0.34, low ** 0.75), up = Math.max(0, b - 1);   // тусклое солнце остывает в оранжевый, а не сереет
  const at = (h) => { let i = 1; while (i < stops.length - 1 && h > stops[i][0]) i++; const [x, a] = stops[i - 1], [y, c] = stops[i]; return mix(a, c, clamp((h - x) / (y - x))); };
  const disc = new Uint8Array(1024), glow = new Uint8Array(1024);
  const put = (t, i, col, k) => { const [r, g, u] = rgb(col); t[i * 4] = r * k; t[i * 4 + 1] = g * k; t[i * 4 + 2] = u * k; };
  for (let i = 0; i < 256; i++) {
    const h = i / 255, s = Math.min(1, h * cool + up * 0.3);
    let d = at(s);
    if (tn) d = mix(d, vivid(d), suStep(0.02, 0.2, s));
    put(disc, i, d, dim);
    let g = Math.min(1, h * (1 + up * 0.7) * cool);
    if (tn) { const q = g < 0.24 ? 0 : g < 0.42 ? 0.34 : g < 0.62 ? 0.5 : g < 0.84 ? 0.68 : 1; put(glow, i, q ? vivid(at(q)) : "#000000", dim); }
    else put(glow, i, at(0.2 + 0.8 * g), dim * suStep(0, 0.5, g));
  }
  return { disc, glow };
}

// ---------- раскладка, рамка, частота ----------
const suMs = (px) => 1.5 + px * 0.00085;                                  // кадр на плате, мс (DESIGN.md, раздел 3)
/** Где солнце и что движется. Диск по центру, пока вокруг есть место; ближе — уходит вниз, и над краем остаётся небо. */
function suLayout(W, H, p) {
  const m = Math.min(W, H), k = m / 240, z = Math.max(0.5, Math.min(2.5, (p.size ?? 100) / 100)), f = Math.max(0, Math.min(3, (p.flares ?? 100) / 100));
  const R = Math.round(0.325 * m * z), wide = W > H * 1.2, gap = m * (0.09 + 0.12 * clamp((z - 1.25) / 0.75));
  let cx = wide && p.place === "left" ? Math.round(Math.max(W * 0.34, Math.min(R + 0.12 * m, W * 0.42))) : W / 2, cy = Math.max(H / 2, Math.round(R + gap));
  const ext = R + (0.06 + 0.24 * Math.max(0.35, f)) * Math.min(R, 0.4 * m) + 6 * k, near = (v, hi) => Math.max(0, Math.min(hi, Math.round(v / 16) * 16));
  let x0 = near(cx - ext, W), x1 = near(cx + ext, W), y0 = near(cy - ext, H), y1 = near(cy + ext, H);
  const share = p.$share > 0 ? p.$share : 1, ok = (a, b) => (x1 - x0) * (b - a) <= Math.min(0.7 * W * H, 70000);
  if (!ok(y0, y1) && y1 < H) {                                             // чуть выше рамкой — уже весь экран или меньше 10 кадров/с: подрезать по сетке
    if (ok(y0, y1 - 16) && y1 - 16 - cy + 4 > R + 5 * k) { y1 -= 16; cy -= 4; }
    else if ((x1 - x0) * (y1 - y0 - 32) <= 80000 && cy - y0 - 16 > R + 10 * k) {
      y0 += 16; y1 -= 16;
      if (!ok(y0, y1) && cx - x0 - 16 > R + 10 * k) { x0 += 16; x1 -= 16; }   // TN: время платы нужнее небу, чем бокам рамки
    }
  }
  const all = p.area === "all" || (x1 - x0) * (y1 - y0) > 0.7 * W * H;
  if (all) { x0 = y0 = 0; x1 = W; y1 = H; }
  const px = (x1 - x0) * (y1 - y0) * share, one = suMs(px), red = reduced(p), own = +p.fps || 0;
  let fps = own || [20, 15, 10].find((v) => v * one <= 645) || Math.max(2, Math.floor(680 / one));
  if (!own && !all && fps > 10 && suMs(W * H * share) * fps > 1400) fps = 10;   // полный кадр неба не должен съедать два кадра солнца
  if (red) fps = Math.max(2, Math.round(fps / 2));
  // небо вне рамки: редкими полными кадрами — на них остаётся то, что не съела рамка
  const spare = Math.max(0.015, 0.685 - (fps * one) / 1000), extra = suMs(W * H * share) - one + (W * H * share - px) * 0.0006;   // полный кадр и досылка фона без потерь
  const tick = all ? 0 : Math.max(400, 6500 / fps, Math.min(4000, extra / spare)) * (red ? 2 : 1);
  return { R, cx, cy, k, z, f, wide, all, tn: m >= 320, fps, tick, rect: [x0, y0, x1 - x0, y1 - y0], edge: [x0 > 0, y0 > 0, x1 < W, y1 < H] };
}

/** Постоянное для каждого пикселя рамки: нормаль сферы внутри диска, высота и направление снаружи. */
function suGeo(L, tilt) {
  const [X, Y, w, h] = L.rect, n = w * h, a = new Float32Array(n), b = new Float32Array(n), d = new Float32Array(n), e = new Float32Array(n), g = new Float32Array(n);
  const ct = Math.cos(tilt), st = Math.sin(tilt), fade = 11 * L.k;
  for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) {
    const dx = (X + x + 0.5 - L.cx) / L.R, dy = (Y + y + 0.5 - L.cy) / L.R, r = Math.hypot(dx, dy);
    if (r <= 1) { a[i] = dx * ct + dy * st; b[i] = dy * ct - dx * st; d[i] = Math.sqrt(1 - r * r); e[i] = -r; continue; }
    const q = Math.min(L.edge[0] ? x + 1 : 1e9, L.edge[1] ? y + 1 : 1e9, L.edge[2] ? w - x : 1e9, L.edge[3] ? h - y : 1e9);
    const ux = dx / r, uy = dy / r;
    const rx = ux > 0 ? (L.edge[2] ? (X + w - L.cx) / L.R / ux : 1e9) : ux < 0 && L.edge[0] ? (X - L.cx) / L.R / ux : 1e9, ry = uy > 0 ? (L.edge[3] ? (Y + h - L.cy) / L.R / uy : 1e9) : uy < 0 && L.edge[1] ? (Y - L.cy) / L.R / uy : 1e9;
    a[i] = ux; b[i] = uy; d[i] = r - 1; e[i] = suStep(0, fade, q);         // e > 0 — снаружи: у края рамки плазма гаснет плавно
    g[i] = Math.max(0.02, Math.min(rx, ry) - 1);                          // место до края рамки: языки там ниже, а не срезаны
  }
  return { a, b, d, e, g };
}

// ---------- протуберанцы ----------
/** Сколько места (в радиусах) над краем диска в направлении t до края рамки; −1 — край диска не виден. */
function suRoom(L, t) {
  const c = Math.cos(t), s = Math.sin(t), [X, Y, w, h] = L.rect, x = L.cx + c * L.R, y = L.cy + s * L.R;
  if (x < X + 4 || y < Y + 4 || x > X + w - 4 || y > Y + h - 4) return -1;
  const tx = c > 0 ? (X + w - x) / c : c < 0 ? (X - x) / c : 1e9, ty = s > 0 ? (Y + h - y) / s : s < 0 ? (Y - y) / s : 1e9;
  return Math.min(tx, ty) / L.R;
}
/** Место вспышки шириной ±w: из tries случайных — где больше простора (в углах рамки). */
function suPlace(L, seed, tries, w) {
  let best = -2, at = 0;
  for (let i = 0; i < tries; i++) { const t = hash01(seed + i * 131) * Math.PI * 2, r = Math.min(suRoom(L, t), suRoom(L, t - w), suRoom(L, t + w)); if (r > best) { best = r; at = t; } }
  return { at, room: best };
}
/** Что сейчас поднято над краем: петли (малые, по очереди в пяти местах) и большая вспышка раз в every секунд. */
function suEvents(L, p, now, speed) {
  const out = [], f = L.f, unit = Math.min(1, (0.4 * Math.min(L.rect[2], L.rect[3])) / L.R);
  if (f <= 0) return out;
  const n = Math.max(0, Math.min(8, +(p.loops ?? 4))), P = 15000 / speed;
  for (let i = 0; i < n; i++) {
    const c = Math.floor(now / P + i / n), t = now / P + i / n - c, s = (c % 1e6) * 17 + i * 7919 + 5, { at, room } = suPlace(L, s, 4, 0.12 * unit);
    if (room <= 0) continue;
    const hh = Math.min(room * 0.92, (0.16 + 0.2 * hash01(s + 3)) * f * unit);
    out.push({ kind: 0, at: at + (hash01(s + 4) - 0.5) * 0.2 * t, w: (0.09 + 0.13 * hash01(s + 5)) * unit * Math.min(1.5, 0.6 + 0.4 * f), h: hh * (0.35 + 0.65 * suStep(0, 0.4, t)) * (1 + 0.25 * suStep(0.6, 1, t)),
      amp: suStep(0, 0.16, t) * (1 - suStep(0.66, 1, t)) * 0.95, age: t, s });
  }
  const every = Math.max(5, +(p.every ?? 18)) * 1000;
  if (p.big !== false) {
    const dur = Math.min(every * 0.92, Math.max(3000, 8000 / speed)), c = Math.floor(now / every), t = (now - c * every) / dur, s = (c % 1e6) * 31 + 900001;
    if (t < 1) {
      const { at, room } = suPlace(L, s, 9, 0.2 * unit), hh = Math.min(room * 0.95, 0.62 * f * unit);
      if (room > 0) out.push({ kind: 1, at, w: 0.3 * unit * Math.min(1.6, 0.5 + 0.5 * f), h: hh, amp: suStep(0, 0.1, t) * (1 - suStep(0.55, 1, t)) * 1.25, age: t, s });
    }
  }
  return out;
}

// ---------- солнце: рамка целиком, попиксельно ----------
function suSun(img, L, G, T, p, now) {
  const v = suNoise(), { a, b, d, e, g: room } = G, out = img.data, { disc, glow } = T, n = a.length;
  const speed = Math.max(0.05, (p.speed ?? 100) / 100), s = (now / 1000) * speed, per = (q) => (s * q) % SU_N;
  const turn = ((s * (p.spin ?? 100)) / 100 / 95) * Math.PI * 2, ct = Math.cos(turn), st = Math.sin(turn);
  const Rv = (24 * Math.sqrt(Math.max(1, L.z))) / Math.max(0.4, (p.grain ?? 100) / 100), spots = (p.spots ?? 100) / 100, rim = Math.min(1.25, (p.rim ?? 100) / 100), cor = (p.glow ?? 100) / 100;
  const t1 = per(0.9), t2 = per(0.62), t3 = per(1.5), t4 = per(0.16), t5 = per(3.4), t6 = per(0.8), f = L.f, ev = suEvents(L, p, now, speed), ne = ev.length;
  const soft = L.tn ? 0.16 : 0.34, burst = L.tn ? 0.72 : 1;                  // TN: меньше ровного сияния, чтобы ступени шли по языкам, а не кольцом
  const near = Math.min(1, (0.4 * Math.min(L.rect[2], L.rect[3])) / L.R), Hf = 0.2 * f * near, A = 26.5 / near, B = 24 / near, r0 = 1 - 0.12 * near, r1 = 1 - 0.015 * near, g1 = 0.018 * near, g2 = 0.085 * near;
  for (let i = 0, o = 0; i < n; i++, o += 4) {
    const k = e[i];
    let h, t = disc;
    if (k <= 0) {                                                           // поверхность
      const r = -k, x0 = a[i], z0 = d[i], x = (x0 * ct + z0 * st) * Rv, y = b[i] * Rv, z = (z0 * ct - x0 * st) * Rv;
      const w1 = suV(v, x * 0.8 + t1, y * 0.8, z * 0.8) - 0.5, w2 = suV(v, x * 0.8 + 19, y * 0.8 - t1, z * 0.8 + 7) - 0.5;
      const m1 = suV(v, x * 1.25 + w1 * 9, y * 1.25 + w2 * 9 + t2, z * 1.25), m2 = suV(v, x * 3.4 + w2 * 20 + 5, y * 3.4 + w1 * 20, z * 3.4 - t3);
      const m3 = suV(v, x * 7.3 + w1 * 26, y * 7.3 + 31 + t3, z * 7.3 + w2 * 26), cl = suV(v, x * 0.36 + 40, y * 0.5 + w1 * 2 + 9, z * 0.36 + t4), vein = 1 - Math.abs(2 * m2 - 1);
      h = 0.65 + 0.42 * (m1 - 0.5) + 0.62 * (m2 - 0.5) + 0.46 * (m3 - 0.5) + 0.1 * (1 - r * r) + 0.1 * vein * vein * m1;
      h -= spots * suStep(0.36, 0.7, cl) * (0.1 + 0.46 * suStep(0.46, 0.76, 1 - m1 * 0.25 - m2 * 0.45 - m3 * 0.3)) * (0.75 + 0.35 * suStep(0.2, 0.7, r));
      if (h < 0.22) h = 0.22 - (0.22 - h) * 0.5;                            // тень пятна не проваливается в ровную заливку
      const l = suStep(r0, r1, r) * rim;
      h += (1.02 - h) * (l > 1 ? 1 : l);
    } else {                                                                // плазма над краем
      t = glow;
      const q0 = d[i], ux = a[i], uy = b[i], q = q0 * Math.max(1, (Hf * 1.45) / room[i]);
      const w = suV(v, ux * A * 0.5 + 3, uy * A * 0.5, q * B - t6) - 0.5, lean = w * (5 + q * 60), m = suV(v, ux * A - uy * lean, uy * A + ux * lean, q * B - t5), vein = 1 - Math.abs(2 * m - 1);
      h = cor * (0.64 * Math.exp(-q / g1) + soft * Math.exp(-q / g2));
      if (Hf > 0) {
        const top = Hf * (0.35 + 1.5 * suV(v, ux * 5 + 11, uy * 5, t6)), u = q / top;
        if (u < 2.1) h += (u < 1 ? (1 - u) * (0.1 + 0.95 * vein * vein * vein) : 0) * (0.5 + 0.5 * cor) + 0.5 * vein ** 5 * suStep(2.1, 0.5, u) * suStep(0.42, 0.7, m);
      }
      for (let j = 0; j < ne; j++) {
        const E = ev[j];
        if (q0 > E.h * 1.7) continue;
        let da = Math.atan2(uy, ux) - E.at; da -= Math.round(da / 6.283185307) * 6.283185307;
        let u = da * (1 + q0);
        if (u > E.w * 2.6 || u < -E.w * 2.6) continue;
        u += w * E.w * 0.75;
        const y = q0 + (m - 0.5) * E.h * 0.28;
        if (E.kind === 0) {                                                 // петля магнитного поля: два вложенных свода
          const c = Math.sqrt((u * u) / (E.w * E.w) + (y * y) / (E.h * E.h)) + w * 0.22, c1 = (c - 0.95) / 0.1, c2 = (c - 0.72) / 0.07, c3 = (c - 0.5) / 0.08;
          h += E.amp * (0.8 * Math.exp(-c1 * c1) + 0.5 * Math.exp(-c2 * c2) + 0.4 * Math.exp(-c3 * c3) + (c < 1 ? 0.12 : 0)) * (0.16 + 0.95 * vein * vein);
        } else {                                                            // выброс: облако отрывается от края и рвётся
          const g = E.age, up = E.h * (0.12 + 0.62 * Math.sqrt(g)), sx = E.w * (0.45 + 0.75 * g), sy = E.h * (0.2 + 0.24 * g), dy = (y - up) / sy, dx = u / sx;
          const body = Math.exp(-(dx * dx + dy * dy) * 0.9), torn = 0.3 + 1.25 * vein * m - 0.5 * g * (1 - m);
          const leg = Math.abs(u) / E.w - 0.42 * (1 - q0 / (E.h * 1.1)), stem = Math.exp(-leg * leg * 40) * (1 - 0.75 * g) * (1 - suStep(up * 0.55, up * 1.15, y));
          h += burst * E.amp * (Math.max(0, body * torn * 1.25) + stem * (0.22 + 0.7 * vein)) * (1 - suStep(E.h * 1.25, E.h * 1.65, q0));
        }
      }
      h *= k;
    }
    const c = h <= 0 ? 0 : h >= 1 ? 1020 : ((h * 255) | 0) << 2;
    out[o] = t[c]; out[o + 1] = t[c + 1]; out[o + 2] = t[c + 2]; out[o + 3] = 255;
  }
}

// ---------- небо ----------
/** Звёзды — в квадрате со стороной S с замкнутыми краями, в центре которого солнце: годится и для дрейфа, и для поворота. */
function suStars(count, W, H, S) {
  const list = [], n = Math.round((count * S * S) / (W * H)), dust = Math.round(n * (Math.min(W, H) >= 320 ? 6 : 2.4));
  for (let i = 0; i < n + dust; i++) {
    const h = (j) => hash01(i * 13 + j * 4001 + 77), tiny = i >= n, band = h(1) < (tiny ? 0.8 : 0.3);
    let x = h(2), y = h(3);
    if (band) { const g = (h(4) + h(5) + h(6) - 1.5) * 0.2; y = x + g; }     // Млечный путь: диагональ квадрата
    list.push({ x, y: y - Math.floor(y), tiny, big: !tiny && h(7) > 0.965, deep: tiny ? 0.22 : 0.3 + 0.7 * h(8) ** 2, col: h(9), ph: h(10), hz: 0.12 + 0.5 * h(11) });
  }
  return list;
}
function suSky(c, W, H, L, p, t, tn, mem) {
  const bb = Math.max(0, Math.min(2, (p.bgbright ?? 100) / 100)), dust = (p.dust ?? 100) / 100, S = Math.ceil(2 * Math.hypot(Math.max(L.cx, W - L.cx), Math.max(L.cy, H - L.cy)));
  const key = `${p.stars}/${W}/${H}/${S}`, k = L.k, turn = p.sky === "turn", still = p.sky === "still";
  if (mem.suSk !== key) { mem.suSk = key; mem.suSt = suStars(Math.max(0, +(p.stars ?? 130)), W, H, S); }
  c.globalAlpha = 1; c.globalCompositeOperation = "source-over";
  c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
  if (bb <= 0) return;
  const ang = turn ? (t / 900) * Math.PI * 2 : 0, ca = Math.cos(ang), sa = Math.sin(ang), dr = turn || still ? 0 : t * k;
  // туманность Млечного пути: мягкая на IPS; на TN тёмное не читается — там её рисует только звёздная пыль
  if (!tn && dust > 0 && c.createImageData) {
    const q = 3, w = Math.ceil(W / q), h = Math.ceil(H / q), im = (mem.suNb ??= {}), v = suNoise();
    if (im.w !== w || im.h !== h) { im.w = w; im.h = h; im.cv = new OffscreenCanvas(w, h); im.c = im.cv.getContext("2d"); im.d = im.c.createImageData(w, h); }
    const D = im.d.data, u = 128 / S, sh = dr * 0.22;
    for (let y = 0, o = 0; y < h; y++) for (let x = 0; x < w; x++, o += 4) {
      const X = x * q - L.cx, Y = y * q - L.cy, wx = X * ca + Y * sa + S / 2 + sh, wy = Y * ca - X * sa + S / 2 + sh * 0.3;
      const n1 = suV(v, wx * u, wy * u, 8), n2 = suV(v, wx * u * 2 + 17, wy * u * 2, 33);
      let g = (wy - wx) / S; g -= Math.round(g);
      const l = Math.exp(-(g * g) / 0.011) * (0.2 + 1.5 * n1 * n2) * (1 - 0.75 * Math.exp(-((g + (n1 - 0.5) * 0.14) ** 2) / 0.0006)) * dust * bb;
      D[o] = 46 * l + 46 * l * n2; D[o + 1] = 58 * l; D[o + 2] = 128 * l; D[o + 3] = 255;
    }
    im.c.putImageData(im.d, 0, 0);
    c.imageSmoothingEnabled = true; c.drawImage(im.cv, 0, 0, w, h, 0, 0, w * q, h * q);
  }
  c.fillStyle = "#000000"; lvCircle(c, L.cx, L.cy, L.R + 0.5); c.fill();   // диск непрозрачен: сквозь пятна небо не видно
  const R2 = (L.R + 1) ** 2;
  for (const s of mem.suSt) {
    let x = s.x * S, y = s.y * S;
    if (turn) { const X = x - S / 2, Y = y - S / 2, e = ang * (s.tiny ? 1 : 0.7 + s.deep); x = X * Math.cos(e) - Y * Math.sin(e) + L.cx; y = X * Math.sin(e) + Y * Math.cos(e) + L.cy; }
    else { x = (((x + dr * -s.deep) % S) + S) % S + L.cx - S / 2; y = (((y - dr * 0.3 * s.deep) % S) + S) % S + L.cy - S / 2; }
    if (x < -4 || y < -4 || x > W + 4 || y > H + 4 || (x - L.cx) ** 2 + (y - L.cy) ** 2 < R2) continue;
    const tw = 0.5 + 0.5 * Math.sin(Math.PI * 2 * (s.ph + t * s.hz * 0.5));      // мерцание: у каждой звезды своё
    if (s.tiny) {
      const al = (tn ? 0.9 : 0.5) * Math.min(1, dust) * bb * (0.45 + 0.55 * s.ph);
      if (al <= 0.03 || s.col > 0.5 + 0.25 * dust) continue;
      c.globalAlpha = Math.min(1, al); c.fillStyle = tn ? (s.col < 0.3 ? "#4c7cff" : "#8cb4ff") : s.col < 0.35 ? "#8ea6ff" : "#c8d4ff";
      const z = tn && s.hz < 0.27 ? 2 : 1;                                  // на TN пыль рисует Млечный путь одна, без туманности
      c.fillRect(Math.round(x), Math.round(y), z, z);
      continue;
    }
    const base = s.col < 0.6 ? "#ffffff" : s.col < 0.86 ? (tn ? "#4cc2ff" : "#9ccaff") : tn ? "#ffb000" : "#ffd29a", al = bb * (tn ? 0.75 + 0.5 * tw : (0.35 + 0.65 * s.deep) * (0.45 + 0.55 * tw));
    c.globalAlpha = Math.min(1, al); c.fillStyle = base;
    const sz = (tn ? 1.5 : 1) + (s.deep > 0.75 ? 1 : 0.35) * Math.max(0.8, k * 0.9) * (bb > 1 ? 1 + 0.35 * (bb - 1) : 1);
    if (tn) c.fillRect(Math.round(x), Math.round(y), Math.round(sz), Math.round(sz)); else { lvCircle(c, x, y, sz * 0.62); c.fill(); }
    if (s.big) {                                                            // несколько ярких — с крестом, он дышит
      const l = (4 + 3.5 * tw) * k, t2 = tn ? 2 : 1;
      c.globalAlpha = Math.min(1, al * (tn ? 1 : 0.75));
      c.fillStyle = tn ? "#4cc2ff" : "#a8ccff";
      c.fillRect(Math.round(x - l), Math.round(y), Math.round(l * 2), t2); c.fillRect(Math.round(x), Math.round(y - l), t2, Math.round(l * 2));
      c.globalAlpha = Math.min(1, al * 1.4); c.fillStyle = "#ffffff"; c.fillRect(Math.round(x) - 1, Math.round(y) - 1, tn ? 4 : 3, tn ? 4 : 3);
    }
  }
  c.globalAlpha = 1;
}

// ---------- гости: планета перед диском и падающая звезда ----------
/** Планета: раз в pevery секунд проходит по своей хорде. Движется только внутри рамки солнца, поэтому ничего не стоит плате. */
function suPlanet(c, L, p, now, tn) {
  if (p.planet === "no") return;
  const every = Math.max(20, +(p.pevery ?? 90)) * 1000, dur = Math.min(every * 0.9, Math.max(4, +(p.pdur ?? 24)) * 1000), n = Math.floor(now / every), s = (n % 1e6) * 53 + 400009;
  const t = (now - n * every - hash01(s) * (every - dur)) / dur;
  if (t <= 0 || t >= 1) return;
  const [X, Y, w, h] = L.rect, r = Math.max(4 * L.k, (0.085 * L.R * (p.psize ?? 100)) / 100), dir = hash01(s + 1) < 0.5 ? -1 : 1, a = (hash01(s + 2) - 0.5) * 0.7;
  const lo = Math.max(Y + 2 * r, L.cy - 0.55 * L.R), hi = Math.max(lo, Math.min(Y + h - 2 * r, L.cy + 0.55 * L.R)), y0 = lo + (hi - lo) * hash01(s + 3), half = w / 2 + r, mx = X + w / 2;
  const x = mx + dir * (2 * t - 1) * half, y = y0 + dir * (2 * t - 1) * half * Math.tan(a) * 0.6;
  c.save();
  c.beginPath(); c.rect(X, Y, w, h); c.clip();
  const side = Math.min(L.edge[0] ? x - X : 1e9, L.edge[2] ? X + w - x : 1e9, L.edge[1] ? y - Y : 1e9, L.edge[3] ? Y + h - y : 1e9);
  c.globalAlpha = suStep(0, r * 1.6, side);
  const body = (bx, by, br) => {
    const dx = L.cx - bx, dy = L.cy - by, out = suStep(0.92, 1.12, Math.hypot(dx, dy) / L.R), to = Math.atan2(dy, dx);   // out: 0 — на фоне диска, 1 — на фоне неба
    c.fillStyle = tn ? "#000000" : lvRadial(c, bx - br * 0.2, by - br * 0.3, br * 1.2, [[0, "#1d2634"], [1, "#04060a"]], "#04060a");
    lvCircle(c, bx, by, br); c.fill();
    c.lineWidth = Math.min(tn ? 3 : 1.6 * L.k, Math.max(tn ? 2 : 1, br * 0.1));
    c.strokeStyle = tn ? "#4cc2ff" : `rgba(120,184,255,${(0.6 - 0.4 * out).toFixed(2)})`;                           // воздух планеты
    if (!tn || out < 0.5) { lvCircle(c, bx, by, br - c.lineWidth / 2); c.stroke(); }
    if (out > 0.05) {                                                       // над небом её выдаёт серп, освещённый солнцем
      c.strokeStyle = tn ? "#ffffff" : `rgba(255,240,214,${out.toFixed(2)})`; c.lineWidth *= 1.5;
      c.beginPath(); c.arc(bx, by, br - c.lineWidth / 2, to - 1.1, to + 1.1); c.stroke();
    }
  };
  const ma = t * Math.PI * 3 + hash01(s + 4) * 6.28, mx1 = x + Math.cos(ma) * r * 2.3, my1 = y + Math.sin(ma) * r * 0.7, mr = Math.max(tn ? 3 : 1.8, r * 0.27), moon = p.planet === "moon";
  const tiny = () => { c.fillStyle = tn ? "#000000" : "#0a0d14"; lvCircle(c, mx1, my1, mr); c.fill(); };
  if (moon && Math.sin(ma) < 0) tiny();                                   // луна то за планетой, то перед ней
  body(x, y, r);
  if (moon && Math.sin(ma) >= 0) tiny();
  c.restore();
}
/** Падающая звезда: доля пути 0…1 и отрезок, или null. Из двадцати путей — тот, что дольше виден мимо солнца. */
function suMeteor(W, H, L, p, now) {
  if (p.meteor === false || (p.bgbright ?? 100) <= 0) return null;
  const every = Math.max(8, +(p.mevery ?? 45)) * 1000, n = Math.floor(now / every), s = (n % 1e6) * 71 + 700001, t = (now - n * every - hash01(s) * (every - SU_FALL)) / SU_FALL;
  if (t <= 0 || t >= 1) return null;
  let best = null, top = -1;
  for (let i = 0; i < 20; i++) {
    const q = s + 10 + i * 5, d = hash01(q) < 0.5 ? -1 : 1, a = 0.3 + 0.55 * hash01(q + 1), len = (0.5 + 0.25 * hash01(q + 2)) * Math.min(W, H) * 1.15, x = W * (0.02 + 0.96 * hash01(q + 3)), y = H * (0.02 + 0.5 * hash01(q + 4));
    const dx = d * Math.cos(a) * len, dy = Math.sin(a) * len;
    let see = 0;
    for (let j = 0; j <= 10; j++) { const X = x + (dx * j) / 10, Y = y + (dy * j) / 10; if (X > 4 && X < W - 4 && Y > 4 && Y < H - 4 && Math.hypot(X - L.cx, Y - L.cy) > L.R * 1.12) see++; }
    if (see > top) { top = see; best = { t, x, y, dx, dy, len }; }
  }
  return best;
}
function suFall(c, L, m, p, tn) {
  const b = Math.min(1, Math.sqrt((p.bgbright ?? 100) / 100)), k = L.k, u = 1 - (1 - m.t) ** 1.6, al = suStep(0, 0.12, m.t) * (1 - suStep(0.72, 1, m.t)) * b, tail = (0.5 * (p.mlen ?? 100)) / 100;
  const at = (q) => [m.x + m.dx * q, m.y + m.dy * q], from = Math.max(0, u - tail), [hx, hy] = at(u), [tx, ty] = at(from);
  c.save(); c.lineCap = "round"; c.globalAlpha = al;
  const line = (a, z, col, w) => { const [x0, y0] = at(a), [x1, y1] = at(z); c.strokeStyle = col; c.lineWidth = w; c.beginPath(); c.moveTo(x0, y0); c.lineTo(x1, y1); c.stroke(); };
  if (tn) {                                                                 // три плоские ступени полного цвета
    c.globalAlpha = al > 0.15 ? 1 : 0;
    line(from, u, "#4c7cff", 2); line(from + (u - from) * 0.4, u, "#4cc2ff", 3); line(from + (u - from) * 0.78, u, "#ffffff", 4);
  } else {
    line(from, u, lvLinear(c, tx, ty, hx, hy, [[0, "rgba(90,130,255,0)"], [0.5, "rgba(140,186,255,0.6)"], [1, "rgba(255,255,255,1)"]], "#ffffff"), 2.5 * k);
    c.fillStyle = lvRadial(c, hx, hy, 7 * k, [[0, "rgba(255,255,255,1)"], [0.25, "rgba(200,225,255,0.7)"], [1, "rgba(120,170,255,0)"]], "#ffffff"); lvCircle(c, hx, hy, 7 * k); c.fill();
  }
  c.globalAlpha = 1; c.fillStyle = "#000000"; lvCircle(c, L.cx, L.cy, L.R + 0.5); c.fill();   // летит позади солнца
  c.restore();
}

// ---------- заставка «Фонарь: снегопад» ----------
// Чёрная ночь, один фонарь и очень густой снег: свет виден только тем, что он освещает снежинки.
// Заставка «Фонарь: снегопад». Герой — сам снегопад: чёрное небо, один фонарь, свет виден только тем, что освещает снежинки.
// Предмет: снег; самое светлое — плафон. Свет: из плафона вниз и в стороны, колпак затеняет верх. Поверхность: сугроб у нижнего
// края. Состояния: спокойный снегопад, порыв, белая мгла, затишье с крупными хлопьями, моргание, снег падает с колпака.
// Всё — функция st.now: в mem лежат только холсты статики и постоянные снежинок.
const LA_T0 = 1.75e12;                                                    // вычитается первым: дальше числа малы и точны
const LA_DAY = 86400000;
const LA_HUES = { warm: "#ffb252", sodium: "#ff8416", white: "#fff0d6", mercury: "#9fe6ff" };
const LA_COLD = { blue: "#86a9e8", white: "#c3cbd8", violet: "#a391ee" };
const LA_FPS = [[39400, 20], [53100, 15], [Infinity, 10]];
const LA_LV = 9;                                                          // ступеней яркости снежинок
// слои снега: густота на 240×240, толщина, px; падение, px/с; удаление от фонаря по глубине; ветер и порыв слоя; доля перед фонарём
const LA_SNOW = [
  { id: "far",  n: 2800, w: 0.95, v: 32,  dz: 46, wind: 0.75, m: 1, front: 0,    ease: 0.9 },
  { id: "mid",  n: 480,  w: 1.5,  v: 50,  dz: 6,  wind: 1,    m: 1, front: 0.45, ease: 0.8 },
  { id: "near", n: 58,   w: 2.7,  v: 78,  dz: 64, wind: 1.35, m: 2, front: 1,    ease: 0.8 },
  { id: "big",  n: 74,   w: 4.2,  v: 22,  dz: 14, wind: 0.5,  m: 1, front: 0.6,  ease: 0.9 },   // крупные хлопья затишья
];
const laNum = (v, d) => (v === null || v === undefined || v === "" || !Number.isFinite(+v) ? d : +v);
const laSm = (u) => { u = clamp(u); return u * u * (3 - 2 * u); };
const laMod = (a, b) => ((a % b) + b) % b;
/** Путь порыва 0…1 и его скорость: разгон и спад плавные, пик раньше середины. Скорость — производная пути. */
const laS = (u) => { u = clamp(u); return u * u * u * (20 + u * (-45 + u * (36 - 10 * u))); };
const laV = (u) => (u <= 0 || u >= 1 ? 0 : (60 * u * u * (1 - u) ** 3) / 2.0736);   // наибольшая — 1

// ---------- события ----------
/** Слот дорожки: номер, начало, вид. Виды идут перетасованными группами, поэтому ни один не пропадает надолго.
 *  Случай берётся от времени суток: одна и та же секунда дня всегда одинакова. */
function laSlot(now, every, kinds, seed, back = 0) {
  if (!kinds.length || !(every > 0)) return null;
  const n = Math.floor((now % LA_DAY) / every) - back, m = kinds.length, g = Math.floor(n / m), h = (i) => hash01((seed + n * 13 + i) | 0);
  const step = m > 2 ? 1 + Math.floor(hash01(seed + g * 7 + 1) * (m - 1)) : 1, kind = kinds[laMod(Math.floor(hash01(seed + g * 7) * m) + laMod(n, m) * (m === 4 && step === 2 ? 1 : step), m)];
  return { n, kind, h, t: (now % LA_DAY) - n * every, every };
}
/** Моргание: [длительность мс, свет 0…1]. Каждая ступень не короче 230 мс — не чаще двух вспышек в секунду. */
const LA_BLINKS = [
  [[260, 0.3], [420, 1], [240, 0.12], [300, 0.85], [260, 0.35]],                                       // плохой контакт
  [[240, 0.45], [700, 1], [260, 0.1], [520, 0.7], [240, 0.2], [330, 1], [240, 0.5]],                    // долго дрожит
  [[260, 0.35], [380, 0.95], [280, 0.1], [300, 0.6], [2300, 0], [260, 0.4], [420, 0.06], [300, 0.5], [500, 0.22], [1700, -1]],   // погас и разгорелся
];
function laBlink(ms, list) {
  let was = 1;
  for (const [d, v] of list) {
    if (ms < d) { const to = v < 0 ? 0.22 + 0.78 * laSm(ms / d) : v; return was + (to - was) * clamp(ms / 70); }
    ms -= d; was = v < 0 ? 1 : v;
  }
  return was + (1 - was) * clamp(ms / 90);
}
/** Что происходит сейчас: погода (порыв, мгла, затишье) и лампа (моргание, снег с колпака) — две независимые дорожки. */
function laEvents(now, p) {
  const ev = clamp(laNum(p.events, 100) / 100, 0, 4), sp = clamp(laNum(p.speed, 100) / 100, 0.05, 3);
  const o = { gust: null, gv: 0, squall: 0, lull: 0, lamp: 1, drop: -1, cap: 1, dseed: 0 };
  if (!ev) return o;
  const sky = [p.eGust !== false && "gust", p.eSquall !== false && "squall", p.eLull !== false && "lull"].filter(Boolean);
  const w = laSlot(now, 24000 / ev, sky, 7262);
  if (w) {
    const force = clamp(laNum(p.gust, 100) / 100, 0, 3), full = w.every * 0.92, slow = sp < 1 ? Math.sqrt(sp) : 1;
    const at = (d) => (w.every * 0.97 - d) * w.h(2) * 0.6 + w.every * 0.02;
    if (w.kind === "lull") {
      const d = Math.min(full, 17000), u = (w.t - at(d)) / d;
      o.lull = laSm(u / 0.22) * laSm((1 - u) / 0.22); o.slow = { u: (ms) => (w.t - ms - at(d)) / d, dur: d };
    } else {
      const sq = w.kind === "squall", d = Math.min(full, (sq ? 13000 : 7200) / slow), u = (w.t - at(d)) / d;
      if (sq) o.squall = laSm(u / 0.3) * laSm((1 - u) / 0.35);
      // порыв чаще идёт по ветру, но бывает и встречным; почти остановленный снег (скорость меньше 35 %) он не сносит
      const base = laNum(p.wind, -35) < 0 ? -1 : 1, sgn = w.h(3) < (sq ? 0.9 : 0.72) ? base : -base;
      if ((force > 0 || sq) && sp >= 0.35) { o.gust = { u: (ms) => (w.t - ms - at(d)) / d, sgn, force: sq ? 0.4 : force * (0.85 + 0.3 * w.h(4)), dur: d, sq }; o.gv = laV(u) * (sq ? 0.15 : Math.min(1.5, force)); }
    }
  }
  const kinds = [p.eBlink !== false && "blink", p.eDrop !== false && "drop"].filter(Boolean), l = laSlot(now, 32000 / ev, kinds, 9912);
  if (l) {
    const at = l.every * (0.05 + 0.3 * l.h(2));
    if (l.kind === "blink") {
      const r = l.h(5), list = LA_BLINKS[r < 0.36 ? 0 : r < 0.6 ? 1 : 2], long = list.reduce((s, v) => s + v[0], 0);
      const t0 = Math.min(at, Math.max(0, l.every - long - 400));
      if (l.t >= t0) o.lamp = laBlink(l.t - t0, list);
    }
    if (p.eDrop !== false) {                                              // шапка растёт от прошлого падения до следующего
      for (let b = 0; b < 4; b++) {
        const s = b ? laSlot(now, l.every, kinds, 9912, b) : l, d = s.t - l.every * (0.05 + 0.3 * s.h(2));
        if (s.kind !== "drop" || d < 0) continue;
        if (d < 3400) { o.drop = d; o.dseed = s.n; }
        o.cap = d < 350 ? 1 - 0.72 * laSm(d / 350) : 0.28 + 0.72 * clamp((d - 350) / (l.every * 1.45));
        break;
      }
    }
  }
  return o;
}

// ---------- раскладка и свет ----------
function laLayout(W, H, p) {
  const wide = W > H * 1.2, k = Math.min(W, H) / 240, z = clamp(laNum(p.size, 100) / 100, 0.5, 2.5), tall = H > W * 1.2;
  const place = wide ? p.place : "sq";
  const cx0 = place === "left" ? 0.3 : place === "center" ? 0.5 : wide ? 0.69 : 0.585, s = k * z;
  const hill = clamp(laNum(p.bank, 100) / 100, 0.3, 2), ly1 = (tall ? 0.36 : wide ? 0.315 : 0.335) * H, y1 = H - 33 * k * hill;   // как задумано при 100 %
  const pole = (y1 - ly1) * z, cx = Math.round(W * (cx0 + (z > 1 ? (0.5 - cx0) * Math.min(1, (z - 1) / 1.5) * 0.6 : 0)));
  // мельче — горизонт остаётся внизу, фонарь опускается; крупнее — фонарь у своего места, земля уходит за край
  const base = z <= 1 ? y1 - 10 * k * (1 - z) * 2 : ly1 + (H * 0.06) * (z - 1) + pole, ly = Math.round(base - pole);
  return { wide, k, z, s, cx, ly, base, pole, tn: Math.min(W, H) >= 320, ds: 0.5 + 0.5 * z, W, H };
}
/** Гребень сугроба: высота снега в точке x для планов 0 (дальний) … 2 (ближний). */
function laCrest(L, x, j = 0) {
  const u = (x - L.cx) / (L.k * (0.55 + 0.45 * L.z)), k = L.k;
  if (j === 0) return L.base - k * (3.2 * Math.exp(-((u / 26) ** 2)) + 3.4 * Math.sin(u * 0.021 + 0.5) + 1.5 * Math.sin(u * 0.055 + 2)) + k * 1.2;
  if (j === 1) return L.base + k * (12.5 - 5 * Math.sin(u * 0.0165 + 2.5) - 1.8 * Math.sin(u * 0.043));
  return L.base + k * (24 - 6.5 * Math.sin(u * 0.0135 - 1.4) - 1.6 * Math.sin(u * 0.037 + 1));
}
/** Освещённость точки снежинкой 0…1: спад с расстоянием, тень колпака сверху, у «дуги» — раструб вниз. */
function laLight(g, x, y, dz) {
  const { L } = g, dx = x - L.cx, dy = y - L.ly, z = dz * L.k, d2 = dx * dx + dy * dy + z * z, d = Math.sqrt(d2) + 0.01;
  const a = 1 / (1 + d2 / g.R2), up = -dy / d;
  const cap = g.kind === "arc" ? 1 - 0.8 * laSm((up + 0.28) / 0.5) : 1 - 0.55 * laSm((up - 0.3) / 0.55);
  return 1.65 * a * cap * g.pow;
}
/** Плавный шум 0…1 (решётка hash01) — клочковатость снежного воздуха и наст. */
function laNoise(x, y, seed) {
  const ix = Math.floor(x), iy = Math.floor(y), fx = laSm(x - ix), fy = laSm(y - iy), h = (a, b) => hash01((seed + a * 157 + b * 7919) | 0);
  return (h(ix, iy) * (1 - fx) + h(ix + 1, iy) * fx) * (1 - fy) + (h(ix, iy + 1) * (1 - fx) + h(ix + 1, iy + 1) * fx) * fy;
}

const LA_BAYER = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5].map((v) => (v + 0.5) / 2);   // 0…8 — один уровень RGB555
/** Статика по пикселям: небо с дымкой и сугробы. lit = false — только ночь, true — с лампой. Кадр — смесь этих двух. */
function laBack(cv, g, p, lit) {
  const { L, tn } = g, { W, H, k } = L, x2 = cv.getContext("2d"), im = x2.createImageData(W, H), D = im.data;
  const f0 = clamp(laNum(p.fpower, 100) / 100, 0, 2), fp = f0 > 1 ? 1 + (f0 - 1) * 0.5 : f0, fit = (v) => { const m = Math.max(...v, 1); return m > 255 ? v.map((x) => (x * 255) / m) : v; }, haze = tn ? 0 : clamp(laNum(p.haze, 100) / 100, 0, 3), no = p.floor === "no", flat = p.floor === "flat", bands = tn && p.tone === "flat";
  const N = rgb(mix(g.cold, "#8fa6cc", 0.35)), B = rgb(mix("#000000", mix(vivid(g.cold), g.cold, 0.75), 0.45)).map((v, c) => v * (c === 2 || p.cold === "lamp" || p.cold === "white" ? 1 : c ? 0.92 : 0.74)), A = rgb(g.lamp), hot = rgb(mix(g.lamp, "#ffffff", 0.45));
  // снег — плавно, на TN мелким узором 4×4; по настройке на TN — плоские ступени точных цветов в форме самого света
  const opp = clamp((A[0] - A[2]) / 200) / Math.max(1, fp) ** 2, tint = (t) => 1 - 0.2 * opp * Math.sin(Math.PI * Math.min(1, t)) ** 2;   // синее с рыжим даёт серую грязь: переход ведём через сиреневое
  const steps = 6, pal = tn ? [0, 0.2, 0.42, 0.66, 0.86, 1].map((t) => rgb(exact565(hex(fit([0, 1, 2].map((c) => (B[c] * (1 - t) + (A[c] * (1 - t) + hot[c] * t) * t) * (c === 1 ? tint(t) : 1) * fp)))))) : null;
  const dark = tn ? [0.72, 1, 1.3].map((v) => rgb(exact565(hex(B.map((b) => b * v * fp))))) : null;
  const c0 = [], c1 = [], c2 = [];
  for (let x = 0; x < W; x++) { c0[x] = flat ? L.base : laCrest(L, x, 0); c1[x] = flat ? 1e9 : laCrest(L, x, 1); c2[x] = flat ? 1e9 : laCrest(L, x, 2); }
  for (let y = 0, i = 0; y < H; y++) {
    for (let x = 0; x < W; x++, i += 4) {
      let r = 0, G = 0, b = 0;
      const j = no || y < c0[x] ? -1 : y >= c2[x] ? 2 : y >= c1[x] ? 1 : 0;
      if (j < 0) {
        if (!tn) {                                                        // небо: у земли чуть светлее; вокруг лампы — клочковатый снежный воздух
          const low = clamp((y - H * 0.35) / (H * 0.65)) ** 2 * 0.085; r = N[0] * low; G = N[1] * low; b = N[2] * low;
          if (lit && haze) {
            const n = 0.62 * laNoise(x / (30 * k) + y / (60 * k), y / (24 * k), 71) + 0.38 * laNoise(x / (12 * k) + y / (20 * k), y / (9 * k), 72);
            const a = laLight(g, x, y, 34), v = 0.46 * (1 - Math.exp(-(Math.min(1.4, a) ** 1.6 * 0.3 * haze * (0.3 + 1.3 * n)) / 0.46));
            r += A[0] * v; G += A[1] * v; b += A[2] * v;
          }
        }
      } else {
        const top = [c0, c1, c2][j][x], dy = y - top, gx = (x - L.cx) / k, gz = (y - L.base - 3 * k) / k * 3.1;
        const wob = laNoise(x / (22 * k), y / (5 * k), 80 + j) - 0.5;
        let v = 0;
        if (lit) {
          const R = (tn ? 62 : 54) * (0.4 + 0.6 * L.z) * Math.sqrt(Math.max(0.2, g.pow));
          v = 1 / (1 + (gx * gx + gz * gz * 0.8) / (R * R)) ** 0.9 * [1, 0.86, 0.66][j] * Math.min(1.25, g.pow);
        }
        const rim = Math.exp(-dy / (5 * k)), shade = flat ? 1 : 0.74 + (bands ? 0.26 : 0.4) * rim + (bands ? 0.07 : 0.22) * wob;   // гребень ловит свет, под гребнем — тень
        v = clamp(v * shade);
        if (bands) { const s = Math.min(steps - 1, Math.round(clamp(v * 1.12) * (steps - 1))), q = s ? pal[s] : dark[flat ? 1 : rim > 0.42 ? 2 : j === 2 || rim > 0.12 ? 1 : 0]; r = q[0]; G = q[1]; b = q[2]; }
        else {
          const n = 0.5 * (0.72 + 0.42 * rim + 0.2 * wob) * fp, u = v * v, w = v * 0.98 * fp, f = n * (1 - v) ** 1.5;
          r = N[0] * f + (A[0] * (1 - u) + hot[0] * u) * w; G = (N[1] * f + (A[1] * (1 - u) + hot[1] * u) * w) * (lit ? 0.5 + 0.5 * tint(v * 1.2) : 1); b = N[2] * f + (A[2] * (1 - u) + hot[2] * u) * w; const m = Math.max(r, G, b); if (m > 250) { r *= 250 / m; G *= 250 / m; b *= 250 / m; }
          if (tn) { const t = LA_BAYER[(y & 3) * 4 + (x & 3)]; r = Math.min(255, r + t) & 0xf8; G = Math.min(255, G + t) & 0xf8; b = Math.min(255, b + t) & 0xf8; }
        }
      }
      D[i] = r; D[i + 1] = G; D[i + 2] = b; D[i + 3] = 255;
    }
  }
  if (no || L.base > H - 4 * k) {                                         // земли в кадре нет: снизу — отсвет снега под фонарём
    for (let y = Math.round(H - 26 * k); y < H; y++) for (let x = 0; x < W; x++) {
      const i = (y * W + x) * 4, e = clamp((y - H + 26 * k) / (26 * k)) ** 2 * (lit ? 0.3 * Math.min(1.3, g.pow) : 0.1) * fp / (1 + ((x - L.cx) / (120 * k)) ** 2), C = lit ? A : N;
      if (tn || D[i] + D[i + 1] + D[i + 2] > 300) continue;
      D[i] += C[0] * e; D[i + 1] += C[1] * e; D[i + 2] += C[2] * e;
    }
  }
  x2.putImageData(im, 0, 0);
}

/** Мгла (только IPS): снежный воздух сам светится, столб и земля в нём бледнеют. Клочками, без круга. */
function laVeil(cv, g) {
  if (g.tn) return;
  const { L } = g, { W, H, k } = L, x2 = cv.getContext("2d"), im = x2.createImageData(W, H), D = im.data, A = rgb(mix(g.lamp, "#ffffff", 0.3)), N = rgb(mix(g.cold, "#ffffff", 0.2)), pw = Math.min(1, g.pow);
  for (let y = 0, i = 0; y < H; y++) for (let x = 0; x < W; x++, i += 4) {
    const n = 0.6 * laNoise(x / (44 * k) + y / (70 * k), y / (30 * k), 91) + 0.4 * laNoise(x / (17 * k) + y / (24 * k), y / (12 * k), 92), a = Math.min(0.46, laLight(g, x, y, 40) ** 0.9 * 0.44) * (0.5 + 0.8 * n) * pw, e = 0.1 + 0.1 * n;
    for (let c = 0; c < 3; c++) D[i + c] = A[c] * a + N[c] * e; D[i + 3] = 255;
  }
  x2.putImageData(im, 0, 0);
}

// ---------- фонарь ----------
/** Фонарь в прозрачный холст (или прямо на экран). lit — горит; снеговая шапка рисуется отдельно, она растёт. */
function laPost(c, g, lit) {
  let mute = lit === "dim";                                               // «вполнакала» — накладка: только стекло и то, что перед ним
  const { L, tn, kind } = g, { cx, ly, s, base } = L, lv = mute ? 0.4 : lit ? 1 - (1 - Math.min(1, g.pow)) ** 2 : 0, q = (v) => (tn ? exact565(v) : v);
  const metal = (u) => q(mix(mix("#05070c", g.cold, tn ? 0.3 : 0.2), g.lamp, lv * u));      // металл: холодный отсвет неба + лампа
  const X = (v) => cx + v * s, Y = (v) => ly + v * s, off = kind === "arc" ? 37 : 0;
  const poly = (pts, col) => { if (mute) return; c.fillStyle = col; c.beginPath(); pts.forEach(([x, y], i) => (i ? c.lineTo(X(x), Y(y)) : c.moveTo(X(x), Y(y)))); c.closePath(); c.fill(); };
  const bot = ((g.ground ? Math.min(L.H + 4, base + 1.5 * L.k) : L.H + 4) - ly) / s, y0 = kind === "arc" ? -26 : 17;
  // столб: взгляд снизу — к земле он толще; свет скользит сверху вниз
  const wT = 2.3, wB = 3.7, fade = (y) => 0.16 + 0.72 / (1 + ((y - y0) / 62) ** 2), half = (y) => wT + ((wB - wT) * (y - y0)) / Math.max(1, L.pole / s - y0);
  const n = tn ? 5 : Math.max(8, Math.ceil((bot - y0) * s / 3));
  for (let i = 0; i < n; i++) {
    const a = y0 + ((bot - y0) * i) / n, b = y0 + ((bot - y0) * (i + 1)) / n + 0.6 / s, u = kind === "arc" ? 0.12 + 0.5 * fade(a) : fade((a + b) / 2);
    poly([[off - half(a), a], [off + half(a), a], [off + half(b), b], [off - half(b), b]], metal(u * 0.42));
    poly([[off - half(a) * 0.62, a], [off + half(a) * 0.28, a], [off + half(b) * 0.28, b], [off - half(b) * 0.62, b]], metal(u));
  }
  // наросший снег у подножия закрывает стык со снегом — это делает гребень сугроба; муфта на столбе
  const ring = (y, h, w, u) => { poly([[off - w, y], [off + w, y], [off + w, y + h], [off - w, y + h]], metal(u * 0.5)); poly([[off - w, y], [off + w, y], [off + w, y + h * 0.45], [off - w, y + h * 0.45]], metal(u)); };
  if (bot > 78) ring(70, 4, half(70) + 1.6, 0.55);
  if (kind === "arc") {
    c.lineCap = "round";
    for (const [w, u, d] of mute ? [] : [[4.6, 0.12, 0], [2, 0.4, 0.7]]) {
      c.strokeStyle = metal(u); c.lineWidth = w * s; c.beginPath(); c.moveTo(X(off), Y(-24));
      for (let i = 1; i <= 16; i++) { const a = (i / 16) * Math.PI; c.lineTo(X(off / 2 + (off / 2) * Math.cos(a)), Y(-24 - 20 * Math.sin(a) + d)); }
      c.stroke();
    }
    poly([[-4, -27], [4, -27], [5.6, -17], [-5.6, -17]], metal(0.3));
    poly([[-5.6, -18], [5.6, -18], [8, -14], [15, -9], [24, 1], [-24, 1], [-15, -9], [-8, -14]], metal(0.07));   // раструб снаружи — тёмный
    poly([[-24, -1], [24, -1], [24, 1.6], [-24, 1.6]], metal(0.55));
    laGlass(c, g, lit, () => { c.beginPath(); c.save(); c.translate(X(0), Y(1.8)); c.scale(1, 0.3); c.arc(0, 0, 22.4 * s, 0, LV_TAU); c.restore(); }, 22, 0, 4);
    laGlass(c, g, lit, () => lvCircle(c, X(0), Y(5), 7.6 * s), 7, 5, 6, true);
    return;
  }
  const old = kind === "old";
  if (old) {                                                              // перекладина для лестницы фонарщика
    poly([[-15, 31], [15, 31], [15, 33.6], [-15, 33.6]], metal(0.6)); for (const e of mute ? [] : [-15, 15]) { c.fillStyle = metal(0.7); lvCircle(c, X(e), Y(32.3), 2.3 * s); c.fill(); }
  }
  poly([[-9.5, 14.5], [9.5, 14.5], [5.5, 19], [3.6, 25], [-3.6, 25], [-5.5, 19]], metal(0.34));
  poly([[-9.5, 14.5], [9.5, 14.5], [8.6, 16.8], [-8.6, 16.8]], metal(0.95));
  mute = false;
  const tw = old ? 17.5 : 16, bw = old ? 10 : 10.5, r = old ? 0.6 : 5;
  laGlass(c, g, lit, () => {                                              // плафон: кверху шире, углы мягкие
    const P = [[-tw, -14], [tw, -14], [bw, 14.5], [-bw, 14.5]]; c.beginPath();
    for (let i = 0; i < 4; i++) {
      const [ax, ay] = P[i], [bx, by] = P[(i + 1) % 4], [nx, ny] = P[(i + 2) % 4], d1 = Math.hypot(bx - ax, by - ay), d2 = Math.hypot(nx - bx, ny - by), ux = bx - ((bx - ax) * r) / d1, uy = by - ((by - ay) * r) / d1, vx = bx + ((nx - bx) * r) / d2, vy = by + ((ny - by) * r) / d2;
      if (!i) c.moveTo(X(ax + ((bx - ax) * r) / d1), Y(ay)); c.lineTo(X(ux), Y(uy));
      for (let e = 1; e <= 4; e++) { const t = e / 4; c.lineTo(X((1 - t) ** 2 * ux + 2 * t * (1 - t) * bx + t * t * vx), Y((1 - t) ** 2 * uy + 2 * t * (1 - t) * by + t * t * vy)); }
    }
    c.closePath();
  }, 16, 1, 0);
  if (old) {                                                              // переплёт стекла
    for (const [a, b, w] of [[-17.5, -10, 1.3], [17.5, 10, 1.3], [-5.6, -3.4, 0.85], [5.6, 3.4, 0.85]]) poly([[a - w, -14], [a + w, -14], [b + w, 14.5], [b - w, 14.5]], metal(0.12));
    poly([[-21, -17], [21, -17], [19, -13], [-19, -13]], metal(0.3)); poly([[-20, -17], [20, -17], [9, -27], [5, -32], [-5, -32], [-9, -27]], metal(0.1));
    poly([[-5.5, -32], [5.5, -32], [4, -36], [-4, -36]], metal(0.14)); c.fillStyle = metal(0.2); lvCircle(c, X(0), Y(-39), 2.6 * s); c.fill();
  } else {                                                                // колпак тарелкой: край снизу подсвечен
    poly([[-22, -17.2], [22, -17.2], [20.5, -13.6], [-20.5, -13.6]], metal(0.75));
    poly([[-22.5, -18.4], [22.5, -18.4], [22, -16.4], [-22, -16.4]], metal(0.16)); poly([[-21, -18], [21, -18], [15, -23.5], [6, -26.5], [-6, -26.5], [-15, -23.5]], metal(0.08));
  }
}
/** Светящееся стекло: белое ядро, цвет лампы к краям; погашено — тёмное с тлеющей нитью. */
function laGlass(c, g, lit, path, r, oy, dy, bulb) {
  const { L, tn } = g, { cx, ly, s } = L, hot = mix(g.lamp, "#ffffff", 0.86), x = cx, y = ly + (oy + dy * 0.4) * s, pw = Math.min(1, 0.25 + g.pow);
  path();
  if (lit && g.pow > 0) {
    if (lit === "dim") { c.fillStyle = tn ? exact565(g.lamp) : lvRadial(c, x, y, (r + 3) * s, [[0, mix(g.lamp, "#ffffff", 0.35)], [0.4, g.lamp], [1, mix(g.lamp, "#602000", 0.45)]], g.lamp); c.fill(); return; }   // вполнакала — густой цвет лампы, а не серое стекло
    const edge = mix(g.lamp, "#ffffff", tn ? 0.12 : 0.3), dim = (h) => (g.pow < 1 ? mix(mix("#0c0e14", g.lamp, Math.min(1, pw * 1.25)), h, g.pow ** 1.3) : h);   // слабая лампа — рыжее, а не серая
    if (tn) { c.fillStyle = exact565(dim(bulb ? "#ffffff" : edge)); c.fill(); if (!bulb) { c.fillStyle = exact565(dim("#ffffff")); c.save(); c.translate(x, y); c.scale(0.8, 0.84); c.translate(-x, -y); path(); c.fill(); c.restore(); } }
    else { c.fillStyle = lvRadial(c, x, y, (r + 3) * s, [[0, dim("#ffffff")], [0.5, dim(hot)], [1, dim(edge)]], hot); c.fill(); }
  } else {
    c.fillStyle = tn ? exact565(mix("#000000", g.cold, 0.22)) : mix("#000000", g.cold, 0.2); c.fill();
    c.fillStyle = tn ? exact565(mix(g.lamp, "#ff3000", 0.45)) : mix(g.lamp, "#ff3000", 0.5); lvCircle(c, x, y, (tn ? 2 : 1.8) * s); c.fill();   // нить ещё тлеет
  }
}
/** Снеговая шапка: h 0…1 — сколько намело. Сверху холодная, по нижнему краю её подсвечивает лампа. */
function laCap(c, g, h, q) {
  const size = clamp(laNum(g.p.cap, 100) / 100, 0, 2); if (!size || h <= 0) return;
  const { L, tn, kind } = g, { cx, ly, s } = L, t = h * size, [w, y0, dome] = kind === "arc" ? [15, -14, 4] : kind === "old" ? [19.5, -17.5, 11] : [21.5, -18.5, 6.5];
  const e = tn ? exact565 : (v) => v, X = (v) => cx + v * s, Y = (v) => ly + v * s, cold = tn ? mix(vivid(g.cold), "#ffffff", 0.6) : mix(g.cold, "#ffffff", 0.25), top = tn ? cold : mix("#000000", mix(cold, g.lamp, 0.12 * q), 0.66 + 0.2 * q), low = mix(tn ? mix("#000000", vivid(g.cold), 0.7) : mix("#000000", cold, 0.5), mix(g.lamp, "#ffffff", 0.15), 0.8 * q);
  const body = (a, b) => {                                                // a — насколько свисает край, b — толщина
    c.beginPath(); c.moveTo(X(-w - 0.6), Y(y0 + a * 0.4));
    for (let i = 0; i <= 22; i++) { const u = -1 + i / 11, r = Math.sqrt(Math.max(0, 1 - u ** 4)); c.lineTo(X(u * (w + 1)), Y(y0 - (dome * (1 - u * u) * 0.8 + b * r * (0.82 + 0.2 * Math.sin(u * 2.3 + 2.2)) + b * 0.1 * Math.sin(u * 7 + 1)))); }
    for (let i = 0; i <= 16; i++) { const u = 1 - i / 8; c.lineTo(X(u * (w + 0.6)), Y(y0 + a * (0.72 + 0.28 * Math.sin(u * 8.3 + 0.7)))); }
    c.closePath(); c.fill();
  };
  c.fillStyle = e(low); body(1.6 * Math.min(1, t) + 0.6, 8 * t + 1); c.fillRect(X(-w + 1), Y(y0 - dome * 0.3), (2 * w - 2) * s, dome * 0.3 * s);
  c.fillStyle = e(top); c.save(); c.translate(0, -1.7 * s * Math.min(1, t)); body(0.2, 7.2 * t + 0.6); c.restore();
  if (!tn) { c.fillStyle = rgba(mix(cold, "#ffffff", 0.5), 0.4); c.save(); c.translate(-3 * s, -3.6 * s * Math.min(1, t)); c.translate(X(0), 0); c.scale(0.72, 1); c.translate(-X(0), 0); body(-3.5 * t, 5.2 * t); c.restore(); }
  if (kind === "old") { c.fillStyle = e(top); lvCircle(c, X(0), Y(-41 - 1.5 * t), (1.6 + 1.6 * Math.min(1, t)) * s); c.fill(); for (const d of [-9.5, 9.5]) { c.beginPath(); c.moveTo(X(d - 4.6), Y(31.2)); c.lineTo(X(d - 3), Y(31.2 - 1.2 - 2 * t)); c.lineTo(X(d + 3), Y(31.2 - 1.4 - 2 * t)); c.lineTo(X(d + 4.6), Y(31.2)); c.fill(); } }
}

// ---------- снег ----------
/** Постоянные снежинок слоя: место, скорость, ширина заворота, очередь появления, размер. */
function laFlakes(mem, l, i, n) {
  const key = `la${i}`;
  if (mem[key]?.length === n * 8) return mem[key];
  const f = new Float64Array(n * 8);
  for (let a = 0; a < n; a++) for (let b = 0; b < 8; b++) f[a * 8 + b] = hash01(((i + 1) * 1000003 + a * 8 + b) | 0);
  return (mem[key] = f);
}
/** Весь снег этого кадра, разложенный по [перед или за фонарём][толщина][яркость]: рисуется десятками path, а не тысячами. */
function laSnow(g, mem, now, ev, fps) {
  const { L, p, tn } = g, { W, H, k, ds } = L, sp = clamp(laNum(p.speed, 100) / 100, 0.05, 3), amount = clamp(laNum(p.amount, 100) / 100, 0, 3), fs = clamp(laNum(p.flake, 100) / 100, 0.4, 3);
  const tau = (now - LA_T0) / 1000, dt = (clamp(laNum(p.streak, 100) / 100, 0, 3) * (tn ? 0.5 : 0.72)) / Math.max(5, Math.min(fps, 20)), wind = clamp(laNum(p.wind, -35), -150, 150) / 100;
  const sw = clamp(laNum(p.swirl, 100) / 100, 0, 3) * 6.5 * k, out = new Map(), [fx, fy, fw, fh] = g.rect, part = g.part;
  const put = (front, w, b, x0, y0, x1, y1) => { const id = front * 10000 + Math.round(w * 2) * 20 + b; let a = out.get(id); if (!a) out.set(id, (a = [])); a.push(x0, y0, x1, y1); };
  const eddy = (x, y, t, o) => {                                          // завихрения воздуха: сдвиг, общий для соседних снежинок
    const X = x / k, Y = y / k;
    o[0] = sw * (Math.sin(Y * 0.021 + t * 0.55) + 0.6 * Math.sin(Y * 0.047 - t * 0.83 + X * 0.018)); o[1] = sw * 0.45 * Math.sin(X * 0.026 + t * 0.7 + Y * 0.012);
    return o;
  };
  const ts = Math.min(1.6, sp), te = tau * ts;                             // медленный снег — и воздух спокойнее
  const A = [0, 0], B = [0, 0], gu = ev.gust, u0 = gu ? gu.u(0) : 0, u1 = gu ? gu.u(dt * 1000) : 0, s0 = laS(u0), dS = s0 - laS(u1);
  const l0 = ev.slow ? laS(ev.slow.u(0)) : 0, dL = ev.slow ? l0 - laS(ev.slow.u(dt * 1000)) : 0;
  for (let i = 0; i < LA_SNOW.length; i++) {
    const l = LA_SNOW[i], big = l.id === "big"; if (big && ev.lull < 0.02) continue;
    const rw = Math.min(W * 1.12, 290 * k) + 24 * k, rh = Math.min(H * 1.1, 190 * k);             // область заворота меньше экрана: копии одной снежинки далеко друг от друга
    const n = Math.round(Math.min(3, Math.max(big ? 0.5 : 0, amount)) * l.n * ((rw * 1.1 * rh * 1.1) / (k * k * 57600)) * 1.45), F = laFlakes(mem, l, i, n), V = l.v * k * sp * (0.6 + 0.4 * ds);
    // порыв: целое число ширин заворота, поэтому после него картина продолжается без стыка и без памяти
    const pull = gu ? l.m * gu.force : 0, mx = gu ? Math.max(1, Math.round(pull)) * gu.sgn : 0, my = gu && !big && !gu.sq ? Math.max(1, Math.round(0.8 * Math.min(1.6, gu.force))) : 0;
    const brake = ev.slow && !big && (2.08 * rh * 1.1) / (ev.slow.dur / 1000) < V * 0.75 ? 1 : 0;    // затишье тормозит снег, но не поднимает его
    const part0 = (ev.lull * l.ease), thick = l.w * k * fs * (0.45 + 0.55 * ds);
    for (let a = 0; a < n; a++) {
      const o = a * 8, r = F[o + 3], RW = rw * (0.92 + 0.36 * F[o + 4]), RH = rh * (0.92 + 0.36 * F[o + 5]), vy = V * (0.78 + 0.44 * F[o + 2]), vx = V * l.wind * wind * (0.75 + 0.5 * F[o + 6]);
      if (r > 0.995) continue;
      let x = laMod(F[o] * RW + vx * tau + mx * RW * s0, RW) - 12 * k;
      const y = laMod(F[o + 1] * RH + vy * tau + my * RH * s0 - brake * RH * l0, RH) - 12 * k;
      const mx0 = vx * dt + mx * RW * dS, my0 = vy * dt + my * RH * dS - brake * RH * dL, front = F[o + 7] < l.front ? 1 : 0, wi = thick * (0.68 + 0.72 * F[o + 6] ** 2);
      for (; x < W + 12 * k; x += RW) for (let yy = y; yy < H + 16 * k; yy += RH) {
        eddy(x, yy, te, A); const px = x + A[0], py = yy + A[1];
        if (px < fx - 24 * k || px > fx + fw + 24 * k || py < fy - 8 || py > fy + fh + 24 * k) continue;
        const lit = Math.min(1, laLight(g, px, py, l.dz)) * ev.lamp;
        // густота: полосы снега плывут по небу; мгла — больше, затишье — меньше; вдали от лампы пыль гуще не видна
        const band = 0.13 * Math.sin((px * 0.017 + py * 0.011) / k - tau * 0.9 * sp + i) * (1 + ev.squall);
        let D = big ? ev.lull * 0.8 : (0.66 + band + (tn ? 0.3 : 0.5) * ev.squall) * (1 - part0) * (1 - (tn ? 0.4 : 0.12) * Math.min(1, ev.gv));   // в порыв штрихи длиннее: их меньше, чтобы не слились
        if (i === 0) { const lo = tn ? 0.1 + 0.5 * ev.squall : 0.42 + 0.5 * ev.squall; D *= lo + (1 - lo) * Math.min(1, lit * 2.5); } else if (i === 1 && tn) D *= 0.5 + 0.5 * Math.min(1, lit * 2);
        if (ev.squall && !big) D *= i === 2 ? 1 - 0.75 * ev.squall : i === 1 ? 1 - 0.3 * ev.squall : 1;      // мгла — это мелкий частый снег, крупного в ней нет
        if (part) D *= clamp((1 - ((px - fx - fw / 2) / (fw / 2)) ** 2 - Math.abs((py - L.ly - fh * 0.12) / (fh * 0.62)) ** 3) * 1.7);   // край облака — мягкий овал, а не рамка
        let vis = clamp((D - r) * 7); if (vis < 0.08) continue;
        if (!front && g.ground) { const c = laCrest(L, px, 0) + F[o + 7] * 10 * k; if (py > c) continue; }
        if (front) { const hx = (px - L.cx) / (25 * L.s), hy = (py - L.ly + 4 * L.s) / (27 * L.s), q = hx * hx + hy * hy; if (q < 1) vis *= i > 1 ? 0.25 + 0.75 * q * q : 0.6 + 0.4 * q; }   // перед плафоном снег мельче: лампа не тонет
        eddy(x - mx0, yy - my0, te - dt * ts, B);
        let sx = mx0 + A[0] - B[0], sy = my0 + A[1] - B[1]; const len = Math.hypot(sx, sy) || 1, max = (i > 1 ? 24 : tn ? 15 : 18) * (1 - 0.55 * ev.squall) * k * (0.6 + 0.4 * ds), w = Math.max(tn ? 1.6 * Math.min(1, vis * 2) + 0.4 : 0.7, wi * (0.5 + 0.5 * vis) * (tn && i ? 0.66 + 0.46 * Math.min(1, lit * 1.6) : 1)), want = Math.max(big ? 0.6 : w * 0.5, Math.min(max, len * (big ? 0.7 : 1)) * (0.4 + 0.6 * vis));
        sx *= want / len; sy *= want / len;
        // яркость: у лампы — её цвет, вдали — холодный; у каждой снежинки свой блеск
        const b = clamp((Math.pow(lit, tn ? 0.72 : 0.95) * (tn ? 0.84 + 0.36 * F[o + 5] : [0.5, 0.7, 0.75, 0.9][i] + 0.75 * F[o + 5] ** 2) + (i === 0 ? -0.02 : 0.03)) * (LA_LV - 1), 0, LA_LV - 1);
        put(front, w, Math.round(b), px - sx, py - sy, px, py);
      }
    }
  }
  return out;
}
function laStroke(c, g, snow, front) {
  for (const [id, a] of snow) {
    if ((id >= 10000 ? 1 : 0) !== front) continue;
    const r = id % 10000, w = Math.floor(r / 20) / 2, b = r % 20;
    c.strokeStyle = g.pal[b]; c.lineWidth = w; c.lineCap = w >= 2.4 ? "round" : "butt"; c.beginPath();
    for (let i = 0; i < a.length; i += 4) { c.moveTo(a[i], a[i + 1]); c.lineTo(a[i + 2], a[i + 3]); }
    c.stroke();
  }
}
/** Цвет снежинки по освещённости: холод ночи → цвет лампы → почти белый. На TN каждый цвет — с полным каналом. */
function laPal(g, p) {
  const far = clamp(laNum(p.far, 100) / 100, 0, 2), lo = g.tn ? vivid(g.cold) : g.cold, e = g.tn ? exact565 : (v) => v;
  const night = g.tn ? mix("#000000", lo, Math.min(1, 0.35 + 0.65 * far)) : mix("#000000", mix(lo, "#ffffff", Math.max(0, far - 1) * 0.5), Math.min(1, 0.6 * far + 0.04)), lamp = g.lamp, hot = mix(lamp, "#ffffff", 0.72);
  return Array.from({ length: LA_LV }, (_, i) => {
    const a = i / (LA_LV - 1);
    if (g.tn) return e(a < 0.2 ? night : a < 0.32 ? mix(mix(lo, "#ffffff", 0.6), night, 0.35) : a < 0.45 ? mix(lamp, "#ffffff", 0.7) : a < 0.7 ? mix(lamp, "#ffffff", 0.22) : hot);
    const warm = mix(lamp, "#ffffff", 0.26);
    return a < 0.5 ? mix(night, warm, laSm(a / 0.5) * 0.94 + 0.03) : mix(warm, hot, (a - 0.5) / 0.5);
  });
}

/** Размытые ближние хлопья: большие мягкие пятна у самых глаз, медленно проплывают. */
function laBokeh(c, g, now, ev, p) {
  const n = Math.round(clamp(laNum(p.bokeh, 100) / 100, 0, 3) * (g.L.wide ? 8 : 7)), { L, tn } = g, { W, H, k } = L, tau = (now - LA_T0) / 1000, sp = clamp(laNum(p.speed, 100) / 100, 0.05, 3), wind = clamp(laNum(p.wind, -35), -150, 150) / 100;
  const s = ev.gust ? laS(ev.gust.u(0)) * ev.gust.sgn : 0;
  for (let i = 0; i < n; i++) {
    const h = (j) => hash01(77000 + i * 11 + j), RW = (W + 80 * k) * (1 + 0.5 * h(0)), RH = (H + 80 * k) * (1 + 0.6 * h(1)), v = (38 + 34 * h(2)) * k * sp;
    const x = laMod(h(3) * RW + v * wind * 1.1 * tau + RW * s, RW) - 40 * k + 8 * k * Math.sin(tau * 0.5 + i), y = laMod(h(4) * RH + v * tau, RH) - 40 * k, r = (7 + 11 * h(5) ** 2) * k * Math.sqrt(clamp(laNum(p.flake, 100) / 100, 0.4, 3));
    if (x < -r || x > W + r || y > H + r || y < -r) continue;
    const a = Math.min(1, laLight(g, x, y, 60) * 1.5) * ev.lamp, near = laSm((Math.hypot(x - L.cx, y - L.ly) / k - 34 * L.z) / 34), col = mix(g.cold, g.lamp, Math.min(1, a * 1.7)), al = (0.05 + 0.5 * a) * near;
    if (al < 0.02) continue;
    if (tn) { c.fillStyle = g.pal[Math.round(Math.min(1, a) ** 0.72 * (LA_LV - 1))]; c.strokeStyle = c.fillStyle; c.lineCap = "round"; c.lineWidth = Math.max(2, r * 0.46 * Math.min(1, near)); c.beginPath(); const gx = ev.gust ? Math.min(13 * k, RW * (laS(ev.gust.u(0)) - laS(ev.gust.u(60)))) * ev.gust.sgn : 0; c.moveTo(x - v * wind * 0.1 - gx, y - v * 0.1); c.lineTo(x, y); c.stroke(); continue; }   // мягкого пятна на TN нет: ближний хлопок — просто крупный штрих
    c.save(); c.translate(x, y); c.fillStyle = lvRadial(c, 0, 0, r, [[0, rgba(col, al)], [0.5, rgba(col, al * 0.9)], [0.78, rgba(col, al * 0.55)], [1, rgba(col, 0)]], rgba(col, al)); c.fillRect(-r, -r, r * 2, r * 2); c.restore();
  }
}
/** Позёмка: в порыв по гребню сугроба бежит снежная пыль. */
function laSpin(c, g, now, ev, fps) {
  const gu = ev.gust; if (!gu || ev.gv < 0.05 || !g.ground) return;
  const { L, tn } = g, { W, k } = L, s = laS(gu.u(0)), v = s - laS(gu.u(650 / fps)), n = L.wide ? 90 : 60;
  for (let b = 0; b < 3; b++) {
    c.beginPath(); c.lineWidth = tn ? 2 : 1.3 * k;
    for (let i = b; i < n; i += 3) {
      const h = (j) => hash01(88000 + i * 5 + j), RW = W * (1.05 + 0.4 * h(0)), x = laMod(h(1) * RW + 2 * RW * s * gu.sgn, RW) - 10 * k, up = h(2) ** 2 * 15 * k * ev.gv, y = laCrest(L, x, h(3) < 0.5 ? 0 : 1) - up + k;
      const a = Math.abs(x - L.cx) / k, z = a < 46 ? 2 : a < 100 ? 1 : 0, len = Math.min(22 * k, 2 * RW * v) * clamp(ev.gv * 2 - h(4));
      if (z !== b || len < 2) continue;
      c.moveTo(x - len * gu.sgn, laCrest(L, x - len * gu.sgn, h(3) < 0.5 ? 0 : 1) - up + k); c.lineTo(x, y);
    }
    c.strokeStyle = g.pal[Math.round([0.1, 0.4, 0.7][b] * ev.lamp * Math.min(1, g.pow) * (LA_LV - 1))]; c.stroke();
  }
}
/** Снег сошёл с колпака: комья падают, пыль отстаёт и светится; внизу — облачко. */
function laDrop(c, g, ev, p) {
  if (ev.drop < 0 || !laNum(p.cap, 100)) return;
  const { L, tn } = g, { s, k, cx, ly, base } = L, t = ev.drop / 1000, sd = ev.dseed, side = hash01(sd * 3 + 5) < 0.5 ? -1 : 1, fall = Math.min(base - ly, L.H - ly + 30), G = (2 * (base - ly + 18 * s)) / 1.25 ** 2, bl = (x, y, e = 0) => g.pal[Math.round(clamp(laLight(g, x, y, 4) ** 0.7 * ev.lamp + e, 0, 1) * (LA_LV - 1))];
  c.lineCap = "round";
  for (let i = 0; i < 22; i++) {
    const h = (j) => hash01(sd * 97 + i * 7 + j), td = t - 0.42 * h(0) ** 1.5 - 0.1; if (td < 0) continue;
    const x = cx + side * (12 + 11 * h(1) + 10 * h(2) * td) * s, y = ly + (-16 - 3 * h(3)) * s + 0.5 * G * td * td, r = (0.9 + 1.5 * h(5) ** 2) * s; if (y > base + 8 * k * h(4)) continue;
    c.strokeStyle = bl(x, y, 0.12); c.lineWidth = Math.max(tn ? 2 : 1.4, r * 2); c.beginPath(); c.moveTo(x - side * 0.6 * s, y - Math.min(9 * s, G * td * 0.035)); c.lineTo(x, y); c.stroke();
  }
  for (let i = 0; i < 46; i++) {                                          // пыль: падает медленнее, её относит ветром
    const h = (j) => hash01(sd * 131 + i * 9 + j), td = t - 0.1 - 0.5 * h(0); if (td < 0) continue;
    const life = 1 - td / (1.5 + 1.2 * h(1)), y = ly + (-14 - 4 * h(2)) * s + (34 + 74 * h(3)) * s * (td - 0.35 * (1 - Math.exp(-td / 0.35))), x = cx + side * (9 + 15 * h(4)) * s + (side * 7 * h(5) + laNum(p.wind, -35) * 0.16) * td * s;
    const w = Math.max(0, (tn ? 2.4 : 1.7) * s * (0.6 + 0.6 * h(6)) * Math.min(1, life * 2)); if (life <= 0 || w < 0.5 || y > base + 4 * k) continue;
    c.fillStyle = bl(x, y, 0.08); c.fillRect(x - w / 2, y - w / 2, w, w * 1.5);
  }
  const q = (t - 1.2) / 1.5; if (q > 0 && q < 1 && fall > 0 && base < L.H) for (let i = 0; i < 26; i++) {
    const h = (j) => hash01(sd * 151 + i * 5 + j), e = 1 - (1 - q) ** 2, x = cx + side * 19 * s + (h(0) - 0.5) * 46 * k * e, y = base - (2 + 15 * h(1) * Math.sin(Math.PI * Math.min(1, q * 1.1))) * k + 5 * k * q, w = (tn ? 2.6 : 2) * k * (1 - q) * (0.6 + 0.7 * h(2));
    if (w > 0.5) { c.fillStyle = bl(x, y, 0.2); c.fillRect(x - w / 2, y - w / 2, w, w); }
  }
}

function laDraw(c, st, p, th, W, H, mem) {
  const now = st.now, L = laLayout(W, H, p), { tn, k } = L, red = reduced(p), part = p.area === "lamp", kind = p.kind === "old" || p.kind === "arc" ? p.kind : "cap";
  const pow = clamp(laNum(p.bright, 100) / 100, 0, 2), own = p.hue === "own" ? (/^#[0-9a-f]{6}$/i.test(p.color ?? "") ? p.color : th.accent) : null, vv = own ? vivid(own) : null;
  const lum = vv ? (rgb(vv)[0] * 0.3 + rgb(vv)[1] * 0.59 + rgb(vv)[2] * 0.11) / 255 : 1;                 // тёмный свой цвет осветляется: иначе свет не виден
  const lamp = vv ? mix(vv, "#ffffff", Math.max(0, 0.42 - lum) * 0.9) : LA_HUES[p.hue] ?? LA_HUES.warm, cold = p.cold === "lamp" ? mix(lamp, "#8a94a8", 0.45) : LA_COLD[p.cold] ?? LA_COLD.blue;
  const g = { L, p, tn, lamp, cold, pow, kind, R2: (54 * k * (0.45 + 0.55 * L.z) * Math.sqrt(0.3 + 0.7 * pow)) ** 2, part, ground: p.floor !== "no" };
  g.pal = laPal(g, p);
  const ev = laEvents(now, p); ev.lamp = red ? (ev.lamp > 0.5 ? 1 : 0.4) : ev.lamp;

  // рамка и частота: весь экран — по просьбе пользователя; «только у фонаря» — неподвижное небо вокруг рамки
  let rect = [0, 0, W, H], fps = p.$share < 1 ? LA_FPS.find(([px]) => W * H * p.$share <= px)[1] : W * H > 80000 ? 5 : 10;
  if (part) {
    const w = Math.min(W, tn ? 256 : 176), x0 = clamp(Math.round((L.cx + (kind === "arc" ? 8 * k : 0) - w / 2) / 16) * 16, 0, W - w), h = Math.min(H, tn ? 288 : 208);
    g.rect = [x0, 0, w, h]; const blink = ev.lamp !== mem.laLamp && mem.laLamp !== undefined || ev.lamp < 1;
    if (!blink) { rect = g.rect; fps = Math.min(15, LA_FPS.find(([px]) => w * h <= px)[1]); }                          // моргает — уходит весь экран: меняется и свет на снегу; 15, а не 20 — чтобы переход к 10 не был заметен
  } else g.rect = rect;
  mem.laLamp = ev.lamp;
  const want = laNum(p.fps, 0) || fps, rate = lvFpsOf(p, want);

  // статика: два состояния — «ночь» и «горит»; кадр — их смесь
  const lv = Math.round(ev.lamp * (tn ? 5 : 8)) / (tn ? 5 : 8), can = typeof OffscreenCanvas !== "undefined";
  if (can) {
    const key = [W, H, tn, lamp, cold, pow, kind, p.size, p.place, p.floor, p.tone, p.fpower, p.haze, p.bank].join();
    if (mem.laKey !== key) {
      mem.laKey = key; mem.laCv = [0, 1, 2, 3, 4, 5].map(() => new OffscreenCanvas(W, H));
      laBack(mem.laCv[0], g, p, false); laBack(mem.laCv[1], g, p, true);
            laPost(mem.laCv[4].getContext("2d"), g, "dim"); laVeil(mem.laCv[5], g);
      for (const i of [2, 3]) {
        const o = mem.laCv[i].getContext("2d"); laPost(o, g, i === 3);
        if (g.ground) {                                                    // у подножия намело: снег закрывает низ столба горкой, а не по линейке
          const x0 = L.cx + (kind === "arc" ? 37 * L.s : 0), y0 = laCrest(L, x0) - 1.2 * k; o.globalCompositeOperation = "destination-out"; o.beginPath(); o.moveTo(x0 - 30 * k, H + 9); for (let u = -30; u <= 30; u++) o.lineTo(x0 + u * k, y0 + u * u * 0.16 * k + (u > 0 ? 0.8 * k : 0)); o.lineTo(x0 + 30 * k, H + 9); o.closePath(); o.fill(); o.globalCompositeOperation = "source-over";
        }
      }
    }
  }
  const two = (i) => { c.drawImage(mem.laCv[i], 0, 0); if (lv > 0) { c.save(); c.globalAlpha = lv; c.drawImage(mem.laCv[i + 1], 0, 0); c.restore(); } };
  c.save();
  if (can) two(0);
  else {                                                                  // без холстов (тесты): ровная заливка тех же форм
    c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
    if (g.ground) { c.fillStyle = exact565(mix(mix("#000000", cold, 0.4), lamp, 0.3 * lv)); c.beginPath(); c.moveTo(0, H); for (let x = 0; x <= W; x += 8) c.lineTo(x, laCrest(L, x, 0)); c.lineTo(W, H); c.closePath(); c.fill(); }
  }
  c.beginPath(); c.rect(...g.rect); c.clip();
  const snow = laSnow(g, mem, now, ev, rate);
  laStroke(c, g, snow, 0);
  c.restore(); c.save();
  if (can) { two(2); if (lv > 0 && lv < 1) { c.save(); c.globalAlpha = Math.min(1, 3.6 * lv * (1 - lv)); c.drawImage(mem.laCv[4], 0, 0); c.restore(); } } else laPost(c, g, lv > 0.5);
  laCap(c, g, ev.cap, lv * Math.min(1, pow));
  c.beginPath(); c.rect(...g.rect); c.clip();
  if (!part) laSpin(c, g, now, ev, rate);
  laDrop(c, g, ev, p);
  if (can && !tn && !part && ev.squall > 0) { c.save(); c.globalCompositeOperation = "screen"; c.globalAlpha = ev.squall * (0.25 + 0.75 * lv); c.drawImage(mem.laCv[5], 0, 0); c.restore(); }
  laStroke(c, g, snow, 1);
  if (!part) laBokeh(c, g, now, ev, p);
  c.restore();
  return lvRet(1000 / rate, { until: Infinity, fps: rate, rect, steady: true });
}

// ---------- заставка «Фонарь: окраина» ----------
// Чёрная ночь на краю посёлка: одна лампа на старом столбе вырывает из темноты снег, ель и забор, а снег идёт везде.
// «Окраина»: одинокий фонарь на деревянном столбе. Мир — настоящий, в метрах: X вправо, Y вверх, Z от зрителя. Камера — высота hc, горизонт hy,
// фокус f. Поэтому свет, тени, снег и параллакс согласованы сами, а приближение — это просто фокус.
//  предмет     — лампа под колпаком: самое светлое в кадре; второе — снег, который она вырывает из темноты
//  свет        — одна точка L; по ней считаются снег на земле, тени, ель, забор, дом и каждая снежинка
//  поверхность — сугробы с тропинкой; в темноте видны холодным ночным светом
//  состояния   — горит, моргает, просела, погасла и разгорается (натриевая: из тёмно-оранжевого); штиль и порыв
// Статика — холсты в mem: ночь (мир без лампы), земля в свете лампы для пяти положений лампы, предметы в свете лампы.
// Кадр = ночь + (земля + предметы) × цвет лампы сейчас. Сила и цвет света поэтому непрерывны и ничего не стоят.
const LB_HUES = { warm: "#ffc87e", sodium: "#ff9a34", white: "#fff0da", cold: "#bfe6f5" };
const LB_EMBER = "#ff4a08", LB_COLD = "#8fb2f0", LB_SWAY = 5, LB_NB = 6;
const LB_FPS = [[39400, 20], [53100, 15], [80500, 10], [Infinity, 5]];
const lbPct = (v, d = 100) => (Number.isFinite(+v) ? +v : d) / 100;
const lbSm = (a, b, x) => { const t = clamp((x - a) / (b - a)); return t * t * (3 - 2 * t); };
const lbH = (a, b) => hash01(Math.imul(a | 0, 7919) + Math.imul(b | 0, 104729));

/** Камера и предметы: у квадрата и у широкого экрана — свои. */
function lbLayout(W, H, p) {
  const wide = W > H * 1.2, tall = H > W * 1.2, k = Math.min(W, H) / 240, tn = Math.min(W, H) >= 320, close = wide && p.place === "close";
  const z = Math.max(0.5, Math.min(2.5, lbPct(p.size)));
  let cx, hy, f;                                                       // где на экране X = 0 (лампа), горизонт, фокус
  if (close) [cx, hy, f] = [W * 0.5, H * 0.46, H * 1.5];
  else if (wide) [cx, hy, f] = [W * 0.54, H * 0.47, H * 1.22];
  else if (tall) [cx, hy, f] = [W * 0.56, H * 0.5, W * 1.22];
  else [cx, hy, f] = [W * 0.575, H * 0.47, H * 1.21];
  const hc = 2.6, lamp = [0, 5.02, 12];                                // лампа, как она нарисована
  const ly = hy - ((lamp[1] - hc) * f) / lamp[2], ay = ly + (hy - ly) * 0.14;
  const L = { W, H, k, tn, wide, tall, z, hc, f: f * z, cx, hy: ay + (hy - ay) * z, lamp };
  L.light = [0.7, 4.75, 13];                                           // откуда считаются тени: чуть за столбом — тени ложатся к зрителю
  L.pole = { x: 0.98, z: 12, h: 6.1, r: 0.125 };
  L.fence = { a: [1.75, 11], b: [8.2, 6.3], h: 1.35, pitch: 0.31, w: 0.19 };
  L.house = { x: wide ? 4.3 : 3.35, z: 17, w: 5.4, wall: 2.5, peak: 4.35 };
  L.trees = [];
  if (p.spruce !== "no") {
    const main = wide ? { x: -4.15, z: 10.6, h: 5.5, r: 1.95, s: 11 } : { x: -2.75, z: 10.4, h: 5.2, r: 1.75, s: 11 };
    if (p.spruce === "wood" || p.spruce === undefined) L.trees.push({ x: wide ? -8.1 : -6.4, z: 15.5, h: 6.4, r: 2.2, s: 47 }, { x: -11.6, z: 12.5, h: 5.6, r: 2, s: 83 }, { x: 11.8, z: 15, h: 7, r: 2.3, s: 61 });
    L.trees.push({ x: 2.15, z: 14.6, h: 1.75, r: 0.72, s: 29 }, main);
    L.main = main;
  }
  const b = close || !wide ? [0.14, 0.08, 0.72, 0.8] : [0.32, 0.05, 0.43, 0.8];   // «снег только у фонаря»
  L.box = [Math.round((W * b[0]) / 16) * 16, Math.round((H * b[1]) / 16) * 16, Math.round((W * b[2]) / 16) * 16, Math.round((H * b[3]) / 16) * 16];
  return L;
}
const lbX = (L, x, z) => L.cx + (x * L.f) / z, lbY = (L, y, z) => L.hy - ((y - L.hc) * L.f) / z;

// ---------- события: всё из номера промежутка ----------
/** Лампа в момент now: lv — сила 0…1, ember — насколько она ещё тёмно-оранжевая, eye — насколько глаз привык к темноте. */
function lbLamp(p, now, slow) {
  const ev = lbPct(p.events);
  if (!(ev > 0) || p.blink === "no") return { lv: 1, ember: 0, eye: 0 };
  const P = 30000 / ev, n = Math.floor(now / P), h = lbH(n, 1), out = p.blink === "soft" ? 2 : 0.72, q = p.blink === "soft" ? 0.55 : 0.46;
  const t = now - n * P - P * (0.06 + 0.2 * lbH(n, 2));
  if (t < 0 || h > 0.94) return { lv: 1, ember: 0, eye: 0 };
  const key = (a) => { for (let i = 1; i < a.length; i++) if (t < a[i][0]) return a[i - 1][1] + (a[i][1] - a[i - 1][1]) * lbSm(a[i - 1][0], a[i][0], t); return a[a.length - 1][1]; };
  if (h < q) {                                                         // дрожит контакт: два-три провала, не чаще трёх в секунду
    const s = slow ? 1.5 : 1, a = [[0, 1], [70, 0.28], [190, 0.28], [280, 0.92], [430, 0.92], [510, 0.12], [690, 0.12], [800, 1]];
    if (lbH(n, 3) > 0.5) a.push([1500, 1], [1580, 0.4], [1720, 0.4], [1850, 1]);
    const v = key(a.map(([x, y]) => [x * s, y])); return { lv: v, ember: 0, eye: 0.3 * (1 - v) };
  }
  if (h < out || lbH(n - 1, 1) >= out) {                                  // гаснет не два раза подряд
                                                          // просело напряжение: тусклее и теплее
    const v = key([[0, 1], [350, 0.46], [2600, 0.5], [3600, 1]]);
    return { lv: v * (1 - 0.1 * (1 - v) * Math.sin(t / 130)), ember: (1 - v) * 0.5, eye: 0.45 * (1 - v) };
  }
  // погасла: темнота, вспышка зажигания, долгий разогрев
  const s = Math.min(1, (P * 0.55) / 15000), dark = 3600 * s, warm = 10500 * s;
  if (t < 900) return { lv: key([[0, 1], [90, 0.3], [240, 0.3], [360, 0.8], [520, 0.8], [760, 0]]), ember: t > 520 ? lbSm(520, 760, t) : 0, eye: t > 520 ? 0.3 * lbSm(520, 760, t) : 0 };
  const u = (t - 900 - dark) / warm;
  if (u < 0) return { lv: 0, ember: 1, eye: 0.3 + 0.7 * lbSm(0, 1700 * s, t - 900) };
  if (u >= 1) return { lv: 1, ember: 0, eye: 0 };
  return { lv: 0.16 * lbSm(0, 0.03, u) + 0.84 * lbSm(0.04, 1, u) ** 1.25, ember: 1 - lbSm(0.12, 0.8, u), eye: 1 - lbSm(0.05, 0.7, u) };
}

/** Порывы: gust(t) — {v, d}: скорость ветра, м/с, и путь, м, от начала таблицы. Путь — интеграл в замкнутом виде. */
function lbWind(p, now, back) {
  const ev = lbPct(p.events), on = ev > 0 && p.gusts !== false, w = lbPct(p.wind), P = 24000 / (ev || 1), n1 = Math.floor(now / P), n0 = on ? Math.max(n1 - 400, Math.floor((now - back) / P)) : n1, G = [];
  let sum = 0;
  for (let n = n0; on && n <= n1 + 1; n++) {
    const force = lbH(n, 11), calm = force < 0.3, D = Math.min(6500 + 2500 * lbH(n, 12), P * 0.92), v = calm ? 0 : (1.1 + 1.5 * force) * w * (lbH(n, 13) > 0.8 ? -1 : 1);
    const g = { n, t: n * P + (P - D) * lbH(n, 14), D, v, sum };        // два горба: удар и отголосок
    G.push(g); sum += (v * (0.62 * D * 0.5 + 0.55 * 0.5 * D * 0.5)) / 1000;
  }
  const B = (u) => (u <= 0 ? 0 : u >= 1 ? 1 : u - Math.sin(2 * Math.PI * u) / (2 * Math.PI)), b = (u) => (u <= 0 || u >= 1 ? 0 : (1 - Math.cos(2 * Math.PI * u)) / 2);
  const T = now - (now % 600000), A = [[0.1, 11300, 0.4], [0.07, 4700, 2.1], [0.05, 27100, 4]];
  return {
    list: G, P, at(t) {
      let v = 0.07 * w, d = (0.07 * w * (t - T)) / 1000;
      for (const [a, per, ph] of A) { const o = (2 * Math.PI) / per, x = ((t % per) * o) + ph; v += a * w * Math.cos(x); d += (a * w * Math.sin(x)) / o / 1000; }
      const g = G[Math.max(0, Math.min(G.length - 1, Math.floor(t / P) - n0))];
      if (g) {
        const u1 = (t - g.t) / (0.62 * g.D), u2 = (t - g.t - 0.5 * g.D) / (0.5 * g.D);
        v += g.v * (b(u1) + 0.55 * b(u2)); d += g.sum + (g.v * (0.62 * g.D * 0.5 * B(u1) + 0.55 * 0.5 * g.D * 0.5 * B(u2))) / 1000;
        return { v, d, g };
      }
      return { v, d, g: null };
    },
  };
}
/** Качание лампы −1…1: постоянная дрожь и раскачка порывом. */
function lbSwing(p, now, wind) {
  const s = lbPct(p.sway), g = wind.at(now).g, a = 0.1 * Math.sin(((now % 5300) / 5300) * 2 * Math.PI);
  if (!g || !g.v) return a * s;
  const u = (now - g.t) / Math.min(g.D * 1.25, (g.n + 1) * wind.P - g.t), e = u <= 0 || u >= 1 ? 0 : lbSm(0, 0.25, u) * (1 - lbSm(0.5, 1, u));
  return Math.max(-1, Math.min(1, (a + e * Math.min(1.1, Math.abs(g.v) / 2.2) * (0.35 * Math.sign(g.v) + 0.75 * Math.sin(((now - g.t) / 2300) * 2 * Math.PI))) * s));
}
/** Окно: 0…1. */
function lbPaneOn(p, now) {
  if (p.pane === "on") return 1;
  if (p.pane !== "auto") return 0;
  const ev = lbPct(p.events);
  if (!(ev > 0)) return 1;
  const P = 41000 / ev, n = Math.floor(now / P), on = (m) => (lbH(m, 21) < 0.55 ? 1 : 0), t = now - n * P - P * 0.5 * lbH(n, 22), a = on(n - 1), b = on(n);
  return t <= 0 ? a : t >= 260 ? b : a + (b - a) * (t / 260);
}
/** Снег срывается с лапы: чаще от порыва. → {t — мс от начала, n} или null. */
function lbShed(p, now, wind) {
  if (p.shed === false || !(lbPct(p.events) > 0)) return null;
  const P = 24000 / lbPct(p.events), n = Math.floor(now / P);
  for (const m of [n, n - 1]) {
    const g = wind.list.find((x) => x.n === m); if (lbH(m, 31) > (g && g.v ? 0.75 : 0.3)) continue;
    const t0 = g && g.v ? g.t + g.D * 0.3 : m * P + P * 0.6 * lbH(m, 32), t = now - t0;
    if (t >= 0 && t < 4200) return { t, n: m };
  }
  return null;
}

// ---------- земля ----------
const lbTab = new Float32Array(4096).map((_, i) => hash01(i * 31 + 7));
function lbNoise(x, z) {
  const ix = Math.floor(x), iz = Math.floor(z), u = x - ix, v = z - iz, s = u * u * (3 - 2 * u), t = v * v * (3 - 2 * v), a = ix * 57 + iz * 1301;
  const p = lbTab[a & 4095], q = lbTab[(a + 57) & 4095], r = lbTab[(a + 1301) & 4095], w = lbTab[(a + 1358) & 4095];
  return p + (q - p) * s + (r - p) * t + (p - q - r + w) * s * t;
}
const lbPath = (z) => -0.9 + 1.25 * Math.sin((z - 5.2) * 0.36) - 0.03 * (z - 12) ** 2 * (z > 12 ? 1 : 0);
/** Высота снега, м. */
function lbSnowH(L, x, z, trail) {
  const far = 1 - lbSm(16, 30, z);
  let h = 0.42 * lbNoise(x * 0.42 + 9, z * 0.42) + far * (0.13 * lbNoise(x * 1.5, z * 1.3 + 40) + 0.028 * lbNoise(x * 5.5, z * 4.6));
  const F = L.fence, u = (x - F.a[0]) / (F.b[0] - F.a[0]);
  if (u > -0.1) { const d = z - (F.a[1] + (F.b[1] - F.a[1]) * u); h += 0.34 * Math.exp(-((d + 0.25) ** 2) / 0.35) * lbSm(-0.1, 0.15, u); }   // намело у забора
  h += 0.22 * Math.exp(-((x - L.pole.x) ** 2 + (z - L.pole.z) ** 2) / 0.3);
  if (trail) {                                                         // тропинка: канавка и цепочка следов
    const dx = x - lbPath(z), w = Math.exp(-(dx * dx) / 0.14), st = z / 0.62, i = Math.round(st), sx = dx - (i & 1 ? 0.17 : -0.17), sz = (st - i) * 0.62;
    h += -0.17 * w + 0.07 * Math.exp(-((Math.abs(dx) - 0.62) ** 2) / 0.03) - 0.15 * far * Math.exp(-(sx * sx) / 0.012 - (sz * sz) / 0.035);
  }
  return h;
}
/** Доля света лампы в точке земли (x, z): тени столба, забора, елей, дома. */
function lbShade(L, lx, ly, lz, x, z, w, sw) {
  const dx = lx - x, dz = lz - z, len2 = dx * dx + dz * dz, len = Math.sqrt(len2);
  let s = 1;
  { const P = L.pole, lx = L.light[0] + 0.13 * sw, dx = lx - x, t = ((P.x - x) * dx + (P.z - z) * dz) / len2;   // столб: лампа к нему вплотную, поэтому его тень от качания ходит меньше
    if (t > 0.02 && t < 1) { const ex = P.x - lx, ez = P.z - lz, d = Math.abs((x - P.x) * ez - (z - P.z) * ex) / Math.hypot(ex, ez), q = len * t, r = P.r * (1 + 0.16 * q), e = 0.02 + 0.03 * q; s *= 1 - 0.92 * (1 - lbSm(r - e, r + e, d)); } }
  if (L.hasFence) {                                                    // для забора источник отодвинут назад: тени досок ложатся веером к зрителю
    const F = L.fence, ex = F.b[0] - F.a[0], ez = F.b[1] - F.a[1], dx = lx + 1.3 - x, dz = lz + 2.6 - z, len = Math.hypot(dx, dz), det = dx * ez - dz * ex;
    if (Math.abs(det) > 1e-6) {
      const t = ((F.a[0] - x) * ez - (F.a[1] - z) * ex) / det, u = ((F.a[0] - x) * dz - (F.a[1] - z) * dx) / det;
      if (t > 0 && t < 1 && u > 0 && u < 1) {
        const m = u * F.len, h = t * ly * 0.36, q = m / F.pitch, i = Math.floor(q), c = Math.abs(q - i - 0.5) * F.pitch, top = F.h * (0.93 + 0.12 * lbH(i, 5)), e = 0.012 + 0.03 * t * len * 0.12;
        const board = 1 - lbSm(F.w / 2 - e, F.w / 2 + e, c), rail = 0.8 * (1 - lbSm(0.03, 0.08, Math.abs(h - 1.02)));
        s *= 1 - 0.9 * Math.max(board * (1 - lbSm(top - 0.06, top + 0.03, h)), Math.min(1, rail));
      }
    }
  }
  for (const T of L.trees) {
    const t = ((T.x - x) * dx + (T.z - z) * dz) / len2;
    if (t < -0.3 || t > 1.1) continue;
    const d = Math.abs((T.x - x) * dz - (T.z - z) * dx) / len;
    if (d > T.r * 1.1 || t * ly - 2 > T.h) continue;
    let c = 0;
    for (let i = -2; i <= 2; i++) {
      const q = t + (i * T.r * 0.34) / len;
      if (q <= 0 || q >= 1) continue;
      const h = q * ly, r = T.r * Math.max(0, 1 - h / T.h) ** 0.85 * (0.72 + 0.5 * lbNoise(h * 3.4 + T.s, (Math.atan2(x - T.x, z - T.z) * 3 + i) * 1.7)), dist = Math.hypot(d, i * T.r * 0.34);
      c = Math.max(c, 1 - lbSm(r * 0.8 - 0.03, r * 1.04 + 0.03, dist));
    }
    s *= 1 - 0.93 * c;
  }
  return 1 - (1 - s) * w;
}
/** Геометрия земли в пикселях: точка, нормаль — от положения лампы не зависит. */
function lbGeo(L, trail) {
  const { W, H } = L, y0 = Math.max(0, Math.ceil(L.hy + 2)), h = Math.max(0, H - y0), n = W * h;
  const X = new Float32Array(n), Z = new Float32Array(h), NX = new Float32Array(n), NZ = new Float32Array(n), T = new Float32Array(W * (h + 1)), ZZ = new Float32Array(h + 1);
  for (let j = 0; j <= h; j++) {
    const z = ZZ[j] = (L.hc * L.f) / (y0 + j + 0.5 - L.hy);
    for (let i = 0; i < W; i++) T[j * W + i] = z > 60 ? 0 : lbSnowH(L, ((i - L.cx) * z) / L.f, z, trail);
  }
  for (let j = 0; j < h; j++) {
    const z = Z[j] = ZZ[j], px = L.f / z, dz = Math.max(0.012, z - ZZ[j + 1]);
    for (let i = 0; i < W; i++) {
      const a = j * W + i, b = i < W - 1 ? 1 : 0, c = i > 0 ? 1 : 0;
      X[a] = ((i - L.cx) * z) / L.f; NX[a] = ((T[a - c] - T[a + b]) * px) / (b + c || 1); NZ[a] = (T[a + W] - T[a]) / dz;
    }
  }
  return { y0, h, X, Z, NX, NZ };
}
const lbLum = (e) => (1 - Math.exp(-2.1 * e)) ** 0.95;                // свет → яркость на экране
const LB_BAYER = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5].map((v) => (v + 0.5) / 16);
/** Земля и воздух в свете лампы; sw — положение лампы −1…1. TN: плавный спад рассыпан узором 4×4 (колец и розовых полос
 *  от округления до 555 нет) либо, по настройке, плоские ступени — их границы идут по рельефу. */
function lbGround(L, G, sw, power, shadow, air, flat) {
  const { W, H, tn } = L, cv = new OffscreenCanvas(W, H), c = cv.getContext("2d"), im = c.createImageData(W, H), D = im.data, N = 7;
  const lx = L.light[0] + 0.42 * sw, ly = L.light[1], lz = L.light[2], put = (o, v, x, y) => {
    if (tn && v > 0) v += (LB_BAYER[(y & 3) * 4 + (x & 3)] - 0.35) / 30;
    D[o] = D[o + 1] = D[o + 2] = Math.max(0, Math.min(255, v * 255)); D[o + 3] = 255;
  };
  // свечение снежной взвеси под колпаком: купол, вверх почти не идёт
  const gx = lbX(L, 0.15 * sw, L.lamp[2]), gy = lbY(L, L.lamp[1], L.lamp[2]), gs = L.f / L.lamp[2], R = 4.6;
  const haze = (x, y) => {
    const dx = (x + 0.5 - gx) / gs, dy = (y + 0.5 - gy) / gs, d = Math.sqrt(dx * dx + dy * dy * (dy > 0 ? 0.8 : 1.3)); if (d > R) return 0;
    const up = dy < 0 ? 1 - 0.7 * lbSm(0, 0.8, -dy / (d + 0.05)) : 1; return ((tn ? 0.62 : 0.32) / (1 + (d / 0.42) ** 1.7) + 0.035) * (1 - d / R) ** 1.5 * up * air;
  };
  for (let y = 0; y < Math.min(H, G.y0); y++) for (let x = 0; x < W; x++) put((y * W + x) * 4, haze(x, y), x, y);
  for (let j = 0; j < G.h; j++) {
    const z = G.Z[j], dz = lz - z;
    for (let i = 0; i < W; i++) {
      const a = j * W + i, x = G.X[a], dx = lx - x, r2 = dx * dx + dz * dz, d2 = r2 + ly * ly;
      let v = 0;
      if (r2 < 144) {
        const nx = G.NX[a], nz = G.NZ[a], cs = (nx * dx + ly + nz * dz) / Math.sqrt(d2 * (1 + nx * nx + nz * nz));
        const E = ((Math.max(0, cs * 0.94 + 0.06) * 34) / d2) * lbSm(12, 2, Math.sqrt(r2));   // край колпака: дальше круга света — чернота
        v = E > 0.002 ? lbLum(E * power * (0.05 + 0.95 * lbShade(L, lx, ly, lz, x, z, shadow, sw))) : 0;
      }
      if (tn && flat) { const g = v * N + (lbNoise(x * 9, z * 9) - 0.5) * 0.3; v = g < 0.5 ? 0 : Math.round(g) / N; }
      else if (!tn) v *= 0.97 + 0.06 * lbTab[(a * 7) & 4095];
      v += haze(i, j + G.y0) * (1 - v);
      const o = ((j + G.y0) * W + i) * 4;
      if (tn && flat) { D[o] = D[o + 1] = D[o + 2] = v * 255; D[o + 3] = 255; } else put(o, v, i, j);
    }
  }
  c.putImageData(im, 0, 0);
  return cv;
}

// ---------- предметы: одна функция на ночь и на свет лампы ----------
/** Краска: цвет поверхности × свет. В ночи — холодный ровный свет сверху. */
function lbInk(night, tn) {
  return (rgbv, e, up = 0.5) => {
    const v = night ? 0.2 + 0.2 * up : Math.min(1, Math.max(0, e)), m = night ? [0.66, 0.8, 1.3] : [1, 1, 1];
    return `rgb(${rgbv.map((x, i) => Math.round(Math.min(255, x * v * m[i]))).join(",")})`;
  };
}
const LB_SNOW = [255, 255, 255], LB_NEEDLE = [74, 104, 74], LB_WOOD = [176, 150, 124];
function lbQuad(c, col, q) { c.fillStyle = col; c.beginPath(); q.forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); c.closePath(); c.fill(); }

/** Ель: ветви в объёме — высота, азимут, длина; дальние раньше ближних. Свет падает на лапы со стороны лампы. */
function lbSpruce(c, L, T, ink, night, power, snowy) {
  const s = L.f / T.z, rnd = (i) => lbH(T.s * 1000 + i, 77), bx = lbX(L, T.x, T.z), by = lbY(L, 0, T.z) + s * 0.1, top = by - T.h * s;
  if (bx < -T.r * s * 1.3 || bx > L.W + T.r * s * 1.3) return;
  const ax = L.light[0] - T.x, az = L.light[2] - T.z, al = Math.hypot(ax, az), E0 = power * Math.min(1.5, 58 / (al * al + 16));
  const B = [], tiers = Math.max(9, Math.round(Math.min(34, (T.h * s) / (4.3 * L.k))));
  for (let i = 0; i < tiers; i++) {
    const t = (i + 0.5) / tiers, h = T.h * (0.05 + 0.93 * t ** 0.92), R = T.r * (1 - h / T.h) ** 0.82 + 0.05, n = Math.max(4, Math.round(11 - 6 * t));
    for (let j = 0; j < n; j++) {
      const r = rnd(i * 40 + j), q = rnd(i * 40 + j + 5000), a = ((j + r * 0.8 + (i % 2) * 0.5) / n) * Math.PI * 2;
      B.push({ h: h + (q - 0.5) * 0.16, a, R: R * (0.66 + 0.5 * r), r, q, d: Math.sin(a) });
    }
  }
  B.sort((m, n) => n.d * n.R - m.d * m.R || n.h - m.h);
  c.lineCap = "round"; c.lineJoin = "round";
  // тёмная сердцевина — чтобы сквозь ель не светил снег
  c.fillStyle = night ? "rgb(7,10,16)" : "rgb(3,4,3)"; c.beginPath(); c.moveTo(bx, top + s * 0.25);
  for (let i = 1; i <= 14; i++) c.lineTo(bx + s * T.r * (i / 14) ** 0.85 * (i % 2 ? 0.8 : 0.52), top + (by - top) * (0.04 + 0.9 * (i / 14)));
  for (let i = 14; i >= 1; i--) c.lineTo(bx - s * T.r * (i / 14) ** 0.85 * (i % 2 ? 0.52 : 0.8), top + (by - top) * (0.04 + 0.9 * (i / 14)));
  c.closePath(); c.fill();

  // лапа: ось и боковые веточки веером; у каждой свисает хвоя и лежит снег
  const twig = (x0, y0, x1, y1, sag, w, lit, seed, inner) => {
    const low = by + s * (0.02 + 0.2 * lbNoise(x1 / (9 * L.k) + T.s, 3)); y0 = Math.min(y0, low); y1 = Math.min(y1, low);
    const len = Math.hypot(x1 - x0, y1 - y0), pt = (t) => [x0 + (x1 - x0) * t, y0 + (y1 - y0) * t + sag * 4 * t * (1 - t)];
    const nn = Math.max(2, Math.round(len / (1.5 * L.k)));
    c.strokeStyle = ink(LB_NEEDLE, lit * (0.4 + 0.35 * lbH(seed, 2)), 0.1); c.lineWidth = Math.max(1, 0.03 * s); c.beginPath();
    for (let i = 0; i < nn; i++) { const t = inner + ((1.04 - inner) * i) / nn, [x, y] = pt(t), l = s * (0.07 + 0.12 * lbH(seed + i, 3)); c.moveTo(x, y); c.lineTo(x + (lbH(seed + i, 9) - 0.5) * l * 0.9 + Math.sign(x1 - x0) * l * 0.35, Math.min(low, y + l)); }
    c.stroke();
    if (!snowy) return;
    const ns = Math.max(1, Math.round(len / (2 * L.k)));
    for (let pass = 0; pass < 2; pass++) {
      c.fillStyle = ink(LB_SNOW, pass ? lit * (0.8 + 0.35 * lbH(seed, 5)) : lit * 0.36, pass ? 0.45 + 0.5 * lbH(seed, 5) : 0); c.beginPath();
      for (let i = 0; i < ns; i++) {
        const t = inner + ((1 - inner) * (i + 0.5)) / ns, g = lbH(seed + i, 4); if (g < 0.3) continue;
        const [x, y] = pt(t), ww = w * (0.5 + 0.75 * g), hh = ww * (0.5 + 0.25 * lbH(seed + i, 6)), yy = y - hh * 0.6 + (pass ? 0 : hh * 0.55);
        c.moveTo(x + ww, yy); c.ellipse(x, yy, ww, hh, 0, 0, Math.PI * 2);
      }
      c.fill();
    }
  };
  B.forEach((b, j) => {
    const cs = Math.cos(b.a), sn = Math.sin(b.a), face = (cs * ax + sn * az) / al, dn = 0.2 + 0.2 * (1 - b.h / T.h) + 0.16 * b.q, P = (r, a) => [bx + Math.cos(a) * r * s, by - b.h * s + r * s * dn - Math.sin(a) * r * s * 0.2];
    const under = 0.62 + 0.38 * lbSm(0.1, 1, b.h / T.h), lit = E0 * (0.03 + 0.97 * lbSm(-0.2, 0.75, face)) * under * (sn > 0.5 ? 0.6 : 1), seed = j * 97 + T.s * 5003, w = s * 0.085 * (0.75 + 0.5 * b.r);
    const [x0, y0] = P(b.R * 0.1, b.a), [x1, y1] = P(b.R, b.a), sag = -b.R * s * 0.06;
    for (const [t, da, l] of [[0.4, 0.62, 0.42], [0.45, -0.62, 0.42], [0.68, 0.5, 0.28], [0.7, -0.5, 0.28]]) {
      if (b.R * s < 7 * L.k && l < 0.4) continue;
      const [u, v] = P(b.R * t, b.a), ex = Math.cos(b.a + da) * b.R * l * s, ey = (dn - Math.sin(b.a + da) * 0.2) * b.R * l * s;
      twig(u, v, u + ex, v + ey, 0, w * 0.8, lit * (0.7 + 0.4 * lbH(seed, t * 100)), seed + t * 1000, 0.1);
    }
    twig(x0, y0, x1, y1, sag, w, lit, seed, 0.25);
  });
  const tip = ink(LB_SNOW, E0 * 0.5, 0.6); c.strokeStyle = tip; c.lineWidth = Math.max(1.2, 0.05 * s); c.beginPath(); c.moveTo(bx, top + s * 0.3); c.lineTo(bx + s * 0.02, top + s * 0.08); c.stroke();
}

function lbHouse(c, L, ink, power, night, snowy) {
  const h = L.house, X = (x) => lbX(L, x, h.z), Y = (y) => lbY(L, y, h.z), s = L.f / h.z, e = (x, y) => power * 13 / ((x - L.light[0]) ** 2 + 16 + (y - L.light[1]) ** 2);
  const x1 = h.x + h.w, mid = h.x + h.w / 2;
  if (X(h.x) > L.W + 4) return;
  // сруб: брёвна горизонтальными полосами, свет слабеет вправо
  c.save(); c.beginPath(); c.moveTo(X(h.x), Y(0)); c.lineTo(X(h.x), Y(h.wall)); c.lineTo(X(mid), Y(h.peak)); c.lineTo(X(x1), Y(h.wall)); c.lineTo(X(x1), Y(0)); c.closePath(); c.clip();
  for (let i = 0; i < 18; i++) for (let j = 0; j < 24; j++) {
    const y = (i * h.peak) / 18, x = h.x + (j * h.w) / 24, v = e(x, y) * (i % 2 ? 0.6 : 0.42) * (0.8 + 0.4 * lbH(i, 6));
    c.fillStyle = ink(LB_WOOD, v, 0.1); c.fillRect(X(x) - 0.5, Y(y + h.peak / 18), (h.w / 24) * s + 1, (h.peak / 18) * s + 1);
  }
  c.restore();
  // крыша: толстый снег; левый скат — к лампе
  const o = 0.4, th = snowy ? 0.36 : 0.1, dr = (h.peak - h.wall) / (h.w / 2), slope = (a, b, lit) => {
    const ya = h.wall - o * dr, n = 9;
    for (let i = 0; i < n; i++) {
      const t0 = i / n, t1 = (i + 1) / n, xa = a + (b - a) * t0, xb = a + (b - a) * t1, y0 = ya + (h.peak - ya) * t0, y1 = ya + (h.peak - ya) * t1, w = (t) => th * (0.75 + 0.3 * Math.sin(t * 5 + 1) + (t < 0.05 ? -0.15 : 0));
      lbQuad(c, ink(snowy ? LB_SNOW : LB_WOOD, e(xa, y0) * lit, 0.9), [[X(xa), Y(y0)], [X(xa), Y(y0 + w(t0))], [X(xb) + 0.6 * Math.sign(b - a), Y(y1 + w(t1))], [X(xb) + 0.6 * Math.sign(b - a), Y(y1)]]);
      lbQuad(c, night ? "rgb(8,10,16)" : "rgb(4,3,2)", [[X(xa), Y(y0)], [X(xb) + 0.6, Y(y1)], [X(xb) + 0.6, Y(y1 - 0.13)], [X(xa), Y(y0 - 0.13)]]);
    }
  };
  // труба
  const cx = mid + 0.9, ct = h.peak + 0.45; c.fillStyle = ink([150, 96, 78], e(cx, ct) * 0.6, 0.3); c.fillRect(X(cx), Y(ct), 0.5 * s, 1.2 * s);
  c.fillStyle = ink(LB_SNOW, e(cx, ct) * 1.2, 1); c.fillRect(X(cx) - 1, Y(ct + 0.16), 0.5 * s + 2, Math.max(2, 0.18 * s));
  slope(x1 + o, mid, 0.28); slope(h.x - o, mid, 1.5);
  // окно: рама и снег на отливе — стекло рисуется живьём
  const [wx, wy, ww, wh] = lbPane(L);
  c.fillStyle = ink(LB_WOOD, e(h.x + 1.2, 1.6) * 0.75, 0.6); c.fillRect(wx - 2, wy - 2, ww + 4, wh + 4);
  c.fillStyle = night ? "rgb(7,8,24)" : "rgb(6,7,9)"; c.fillRect(wx, wy, ww, wh);
  if (snowy) { c.fillStyle = ink(LB_SNOW, e(h.x + 1.2, 1) * 1.15, 1); c.fillRect(wx - 3, wy + wh + 1, ww + 6, Math.max(2, 0.1 * s)); }
}
const lbPane = (L) => { const h = L.house, s = L.f / h.z, x = h.x + (L.wide ? 1.15 : 0.95); return [Math.round(lbX(L, x, h.z)), Math.round(lbY(L, 2.12, h.z)), Math.max(6, Math.round(1.12 * s)), Math.max(6, Math.round(0.88 * s))]; };

function lbFence(c, L, ink, power, night, snowy) {
  const F = L.fence, n = Math.floor(F.len / F.pitch), at = (m) => [F.a[0] + ((F.b[0] - F.a[0]) * m) / F.len, F.a[1] + ((F.b[1] - F.a[1]) * m) / F.len];
  const E = (x, z) => (power * 22) / ((x - L.light[0]) ** 2 + (z - L.light[2]) ** 2 + 9);
  for (const h of [0.35, 1.02]) for (let i = 0; i < n; i++) {           // прожилины
    const [x0, z0] = at(i * F.pitch), [x1, z1] = at((i + 1) * F.pitch), g = [lbX(L, x0, z0), lbX(L, x1, z1)], e = E(x0, z0);
    lbQuad(c, ink(LB_WOOD, e * 0.1, 0.1), [[g[0], lbY(L, h - 0.05, z0)], [g[1] + 0.5, lbY(L, h - 0.05, z1)], [g[1] + 0.5, lbY(L, h + 0.05, z1)], [g[0], lbY(L, h + 0.05, z0)]]);
    if (snowy) lbQuad(c, ink(LB_SNOW, e * 0.75, 1), [[g[0], lbY(L, h + 0.04, z0)], [g[1] + 0.5, lbY(L, h + 0.04, z1)], [g[1] + 0.5, lbY(L, h + 0.1, z1)], [g[0], lbY(L, h + 0.1, z0)]]);
  }
  for (let i = 0; i < n; i++) {
    const m = (i + 0.5) * F.pitch, r = lbH(i, 5), q = lbH(i, 6), [x0, z0] = at(m - F.w / 2), [x1, z1] = at(m + F.w / 2), top = F.h * (0.93 + 0.12 * r), e = E(x0, z0), lean = (q - 0.5) * 0.07;
    const a = lbX(L, x0, z0), b = lbX(L, x1, z1), s = L.f / z0, la = lean * s, ya = lbY(L, top, z0), yb = lbY(L, top, z1), g0 = lbY(L, 0.02, z0) + 1, g1 = lbY(L, 0.02, z1) + 1, mx = (a + b) / 2 + la, my = (ya + yb) / 2 - 0.09 * s;
    lbQuad(c, ink(LB_WOOD, e * (0.11 + 0.07 * q), 0.12 + 0.12 * q), [[a, g0], [a + la, ya], [mx, my], [b + la, yb], [b, g1]]);   // лицо доски в тени: лампа за забором
    const t = Math.max(1, 0.028 * s);                                  // торец со стороны лампы ловит свет
    lbQuad(c, ink(LB_WOOD, e * 0.95, 0.3), [[a, g0], [a + la, ya], [a + la + t, ya], [a + t, g0]]);
    if (snowy) { c.fillStyle = ink(LB_SNOW, e * 1.25, 1); c.beginPath(); c.ellipse(mx, my + 0.02 * s, (b - a) * 0.56, s * (0.06 + 0.035 * r), 0, 0, Math.PI * 2); c.fill(); }
  }
}

function lbPole(c, L, ink, power, night, snowy, wires) {
  const P = L.pole, s = L.f / P.z, X = (x) => lbX(L, x, P.z), Y = (y) => lbY(L, y, P.z), lean = (y) => 0.05 * (y / P.h), w = Math.max(1.5 * L.k, P.r * s), ly = L.lamp[1];
  const light = (y) => power * (y > ly + 0.15 ? 0.2 : 0.16 + 1.25 / (1 + ((ly - 0.3 - y) / 1.15) ** 2) + 0.32 / (1 + (y / 1.2) ** 2));
  const ends = [[-0.62, 5.72], [0.62, 5.72]];
  if (wires) for (const [ex, ey] of ends) for (const [tx, ty, tz, sag] of [[P.x + ex + 10, 8.2, 5.2, 0.8], [P.x + ex - 22, 6.4, 24, 1.1]]) {   // провода: к зрителю вправо и вдаль влево
    let px = X(P.x + ex), py = Y(ey);
    for (let i = 1; i <= 14; i++) {
      const t = i / 14, z = P.z + (tz - P.z) * t, x = lbX(L, P.x + ex + (tx - P.x - ex) * t, z), y = lbY(L, ey + (ty - ey) * t - sag * 4 * t * (1 - t), z);
      c.strokeStyle = ink([190, 190, 190], power * 0.62 * Math.exp(-t * 3.4), 0.1); c.lineWidth = L.tn ? 1.6 : 1; c.beginPath(); c.moveTo(px, py); c.lineTo(x, y); c.stroke(); px = x; py = y;
    }
  }
  const n = 26;
  for (let i = 0; i < n; i++) {
    const y0 = (P.h * i) / n, y1 = (P.h * (i + 1)) / n, ww = w * (1.12 - 0.22 * (i / n)), x = X(P.x + lean(y0)), e = light(y0);
    [[-1, 0.5, 1], [-0.5, 0.75, 0.62], [0.25, 0.75, 0.2]].forEach(([o, pw, q]) => { c.fillStyle = ink(LB_WOOD, e * q * (0.88 + 0.24 * lbH(i, 8)) * 1.15, q * 0.5); c.fillRect(x + o * ww, Y(y1) - 0.5, pw * ww + 0.4, (y1 - y0) * s + 1); });
  }
  if (snowy) {                                                         // снег налип со стороны ветра и шапкой
    c.fillStyle = ink(LB_SNOW, power * 0.3, 1); c.beginPath(); c.ellipse(X(P.x + 0.05), Y(P.h), w * 1.15, w * 0.8, 0, 0, Math.PI * 2); c.fill();
    for (let i = 0; i < 12; i++) { const y = 0.5 + 4.2 * lbH(i, 41), e = light(y); c.fillStyle = ink(LB_SNOW, e * 0.85, 0.7); c.fillRect(X(P.x + lean(y)) - w * 1.05, Y(y + 0.3 * lbH(i, 42)), Math.max(1, w * 0.5), s * 0.28 * (0.4 + lbH(i, 43))); }
  }
  // траверса с изоляторами
  const ty = Y(5.6), tw = Math.max(2, 0.09 * s); c.fillStyle = ink(LB_WOOD, power * 0.26, 0.4); c.fillRect(X(P.x - 0.72), ty, 1.46 * s, tw);
  if (snowy) { c.fillStyle = ink(LB_SNOW, power * 0.34, 1); c.fillRect(X(P.x - 0.7), ty - tw * 0.7, 1.42 * s, Math.max(1, tw * 0.7)); }
  for (const [ex] of ends) { c.fillStyle = ink([210, 220, 220], power * 0.42, 0.7); c.fillRect(X(P.x + ex) - tw * 0.4, ty - tw * 2, tw * 0.9, tw * 1.6); }
  // кронштейн
  c.strokeStyle = ink([170, 170, 175], power * 0.4, 0.4); c.lineWidth = Math.max(L.tn ? 2 : 1.5, 0.05 * s); c.beginPath();
  c.moveTo(X(P.x), Y(ly + 0.1)); c.lineTo(X(P.x - 0.45), Y(ly + 0.5)); c.lineTo(X(0.12), Y(ly + 0.56)); c.lineTo(X(0), Y(ly + 0.44)); c.stroke();
  c.lineWidth = Math.max(1, 0.03 * s); c.beginPath(); c.moveTo(X(P.x), Y(ly + 0.52)); c.lineTo(X(P.x - 0.5), Y(ly + 0.52)); c.stroke();
}

/** Мир без лампы: небо, дальний лес, земля. */
function lbNight(L, G, p, ground, sky) {
  const { W, H, tn } = L, cv = new OffscreenCanvas(W, H), c = cv.getContext("2d"), hy = Math.round(L.hy);
  const a = mix("#000000", "#0a1226", Math.min(1, sky)), b = mix("#000000", "#1c2946", Math.min(1, sky));
  c.fillStyle = tn ? exact565(mix("#000000", "#101030", Math.min(1, sky))) : lvLinear(c, 0, 0, 0, hy, [[0, a], [1, b]], b); c.fillRect(0, 0, W, H);
  if (G.h) {
    const im = c.createImageData(W, G.h), D = im.data;
    for (let j = 0; j < G.h; j++) for (let i = 0; i < W; i++) {
      const q = j * W + i, nx = G.NX[q], nz = G.NZ[q], n = 1 / Math.sqrt(1 + nx * nx + nz * nz), far = 1 - 0.5 * lbSm(9, 34, G.Z[j]) - 0.42 * lbSm(26, 75, G.Z[j]);
      let v = Math.max(0.15, (0.5 + 0.5 * n - 0.4 * nx * n + 0.3 * nz * n)) * far * ground;
      if (tn) v = 0.85 * v + (LB_BAYER[((j + G.y0) & 3) * 4 + (i & 3)] - 0.4) / 12;
      const o = q * 4; D[o] = Math.min(255, v * 54); D[o + 1] = Math.min(255, v * 74); D[o + 2] = Math.min(255, v * 122); D[o + 3] = 255;
    }
    c.putImageData(im, 0, G.y0);
  }
  c.fillStyle = tn ? "#000000" : "#04060c"; c.beginPath(); c.moveTo(-4, hy + 5 * L.k);   // лес стеной
  for (let x = -4, i = 0; x < W + 14; i++) { const w = (7 + 9 * lbH(i, 51)) * L.k * Math.min(1.6, L.z), t = (13 + 24 * lbH(i, 52) ** 1.5) * L.k * Math.min(1.8, L.z); c.lineTo(x, hy - t * 0.35); c.lineTo(x + w * 0.5, hy - t); x += w; c.lineTo(x, hy - t * 0.35); }
  c.lineTo(W + 14, hy + 5 * L.k); c.closePath(); c.fill();
  return cv;
}
function lbThings(c, L, p, night, power) {
  const ink = lbInk(night, L.tn), snowy = p.caps !== false;
  if (L.hasHouse) lbHouse(c, L, ink, power, night, snowy);
  const T = [...L.trees].sort((a, b) => b.z - a.z);
  for (const t of T) if (t.z >= L.pole.z) lbSpruce(c, L, t, ink, night, power, snowy);
  lbPole(c, L, ink, power, night, snowy, p.wires !== false);
  for (const t of T) if (t.z < L.pole.z) lbSpruce(c, L, t, ink, night, power, snowy);
  if (L.hasFence) lbFence(c, L, ink, power, night, snowy);
}

// ---------- живое ----------
/** Колпак и лампа: висит на крюке, качается. */
function lbHead(c, L, sw, lv, col, tn, snowy, glow) {
  const s = L.f / L.lamp[2], x = lbX(L, 0, L.lamp[2]), y = lbY(L, L.lamp[1] + 0.46, L.lamp[2]), r = 0.52 * s, b = Math.max(3 * L.k, 0.2 * s);
  c.save(); c.translate(x, y); lvRot(c, -sw * 0.3);
  if (glow > 0 && lv > 0.02 && !tn) {                                  // мягкий объём света в снегопаде: не круг, а купол под колпаком
    c.globalCompositeOperation = "lighter"; c.save(); c.translate(0, 0.46 * s); c.scale(1, 1.12);
    const R = 3.1 * s, q = Math.min(1, lv * glow);
    c.fillStyle = lvRadial(c, 0, 0, R, [[0, rgba(col, 0.6 * q)], [0.1, rgba(col, 0.26 * q)], [0.25, rgba(col, 0.07 * q)], [0.5, rgba(col, 0.015 * q)], [1, rgba(col, 0)]], rgba(col, 0));
    c.beginPath(); c.moveTo(-r * 0.9, -0.1 * s); c.lineTo(-R, 0.25 * s); c.lineTo(-R, R); c.lineTo(R, R); c.lineTo(R, 0.25 * s); c.lineTo(r * 0.9, -0.1 * s); c.closePath(); c.fill();
    c.restore(); c.globalCompositeOperation = "source-over";
  }
  // колпак
  c.fillStyle = exact565(mix("#1c2028", "#4a4038", lv)); c.fillRect(-0.05 * s, 0, 0.1 * s, 0.14 * s);
  lbQuad(c, exact565(mix("#242a36", mix("#000000", col, 0.3), lv)), [[-0.1 * s, 0.1 * s], [0.1 * s, 0.1 * s], [0.2 * s, 0.24 * s], [r, 0.4 * s], [r, 0.46 * s], [-r, 0.46 * s], [-r, 0.4 * s], [-0.2 * s, 0.24 * s]]);
  if (snowy) {                                                         // шапка снега
    c.fillStyle = exact565(mix("#5f7196", mix("#8ea0c4", col, 0.45), lv)); c.beginPath(); c.moveTo(-r * 0.98, 0.39 * s); c.lineTo(-r * 0.78, 0.23 * s); c.lineTo(-r * 0.3, 0.07 * s); c.lineTo(r * 0.16, 0.05 * s); c.lineTo(r * 0.66, 0.17 * s); c.lineTo(r * 0.98, 0.39 * s); c.lineTo(0.2 * s, 0.25 * s); c.lineTo(-0.2 * s, 0.25 * s); c.closePath(); c.fill();
  }
  // светящийся низ колпака и лампа
  const hot = mix(mix("#0c0e14", col, Math.min(1, lv * 1.5)), "#ffffff", lv * lv * 0.4), core = mix(mix("#30343e", col, Math.min(1, lv * 2.2)), "#ffffff", lbSm(0.3, 0.95, lv) * 0.95);
  c.fillStyle = exact565(hot); c.beginPath(); c.ellipse(0, 0.47 * s, r * 0.93, Math.max(1.5, 0.085 * s), 0, 0, Math.PI * 2); c.fill();
  if (lv > 0.02 && !tn) { c.fillStyle = lvRadial(c, 0, 0.5 * s, b * 2.3, [[0, rgba(core, lv)], [0.42, rgba(core, 0.75 * lv)], [1, rgba(col, 0)]], rgba(col, 0)); c.beginPath(); c.arc(0, 0.5 * s, b * 2.3, 0, Math.PI * 2); c.fill(); }
  c.fillStyle = exact565(core); c.beginPath(); c.ellipse(0, 0.5 * s, b, b * 1.15, 0, 0, Math.PI * 2); c.fill();
  c.restore();
  return [x + Math.sin(sw * 0.3) * 0.5 * s, y + 0.5 * s, b];
}

/** Постоянные снежинки: глубина, место, характер. */
function lbFlakes(N) {
  const a = [];
  for (let i = 0; i < N; i++) {
    const u = lbH(i, 61), v = lbH(i, 62), kind = i % 20;
    const z = kind < 1 ? 4 + 1.6 * v : kind < 4 ? 5.4 + 2.6 * v : kind < 14 ? 7.6 + 8 * v : 15 + 13 * v;
    a.push({ z, u, v: 0.78 + 0.44 * lbH(i, 63), s: 0.7 + 0.75 * lbH(i, 64) ** 2, ph: lbH(i, 65), lag: (lbH(i, 66) - 0.5) * 900, rare: lbH(i, 67), glim: kind >= 4 && kind < 14 && i % 3 === 0, i });
  }
  return a;
}
/** За предметом ли точка экрана на глубине z. */
function lbHidden(L, x, y, z, r) {
  for (const T of L.trees) {
    if (z < T.z) continue;
    const s = L.f / T.z, t = (y - lbY(L, T.h, T.z)) / (T.h * s);
    if (t > 0 && t < 1 && Math.abs(x - lbX(L, T.x, T.z)) < T.r * s * t ** 0.85 * 0.8) return true;
  }
  if (L.hasHouse && z > L.house.z) { const h = L.house, u = (((x - L.cx) * h.z) / L.f - h.x) / h.w, top = h.wall + (h.peak - h.wall) * (1 - Math.abs(2 * u - 1)) + 0.3; if (u > 0 && u < 1 && y > lbY(L, top, h.z)) return true; }
  if (L.hasFence && r < 0.62) { const F = L.fence, q = (x - L.cx) / L.f, zf = lbFenceZ(F, q); if (zf > 0 && z > zf && y > lbY(L, F.h, zf)) return true; }
  return Math.abs(x - lbX(L, L.pole.x, 12)) < 0.12 * (L.f / 12) && z > 12 && y > lbY(L, L.pole.h, 12);
}
/** Глубина забора на луче зрения q = X / Z, или 0. */
function lbFenceZ(F, q) { const k = (F.b[1] - F.a[1]) / (F.b[0] - F.a[0]), z = (F.a[1] - k * F.a[0]) / (1 - k * q), x = q * z; return x > F.a[0] && x < F.b[0] ? z : 0; }

function lbFall(c, L, p, g, now, clip) {
  const { W, H, k, tn } = L, { wind, lv, col, fps, speed } = g, amount = lbPct(p.snow), size = lbPct(p.flake), streak = lbPct(p.streak), dark = lbPct(p.snowdark);
  const F = g.flakes, m = 18 * k, widths = tn ? [1.8, 2.3, 3, 4.2] : [1.1, 1.5, 2.2, 3.2], B = Array.from({ length: LB_NB * 4 }, () => []), maxL = (tn ? 13 : 8.5) * streak, dt = (1 / fps) * 0.75 * streak;
  const [bx, by, br] = g.bulb, n = Math.min(F.length, Math.round(g.N * amount)), here = new Map();
  for (let i = 0; i < n; i++) {
    const q = F[i], s = L.f / q.z, vy = q.v * speed * s, end = Math.min(H + m, lbY(L, 0.1, q.z)), T = ((end + m) / vy) * 1000;
    if (end < 0) continue;
    const c0 = Math.floor(now / T + q.ph), ft = (now / T + q.ph) - c0, birth = now - ft * T;   // цикл падения: новое место — только за краем экрана
    const a = wind.at(now + q.lag), o = wind.at(birth + q.lag), fl = 0.09 * Math.sin(((now % 4100) / 4100) * 2 * Math.PI + q.u * 50) * s, vf = 0.14 * Math.cos(((now % 4100) / 4100) * 2 * Math.PI + q.u * 50) * s;
    const span = W + 2 * m;
    let x = (lbH(q.i + c0 * 613, 68) * span + (a.d - o.d) * speed * s + fl) % span; if (x < 0) x += span; x -= m;
    const y = -m + ft * (end + m), vx = a.v * speed * s + vf * Math.min(1, speed);
    if (y < -m * 0.8 || x < -m * 0.95 || x > W + m * 0.95) continue;
    const wx = ((x - L.cx) * q.z) / L.f, wy = L.hc - ((y - L.hy) * q.z) / L.f, dx = wx - L.lamp[0], dy = wy - L.lamp[1], dz = q.z - 12.3, d2 = dx * dx + dy * dy + dz * dz;
    const up = dy > 0 ? 1 - 0.55 * lbSm(0, 1, dy / Math.sqrt(d2 + 0.1)) : 1;   // колпак не пускает свет вверх
    let e = lv * up * g.power / (1 + d2 / 5) ** 0.72;
    if (q.glim) { if (e < 0.26) continue; e *= lbSm(0.2, 0.5, e); }      // мелкая пыль видна только в самом свете и разгорается плавно
    const amb = (0.17 + 0.1 * q.rare + 0.12 * g.out) * dark, b = e + amb;
    if (tn && b < 0.3 && q.rare > 0.55 + 0.3 * g.out) continue;        // на TN темнее — значит реже, а не серее
    if (lbHidden(L, x, y, q.z, q.rare)) continue;
    if ((x - bx) ** 2 + (y - by) ** 2 < (br * (q.z < 12 ? 1.5 : 2.2)) ** 2) continue;   // лампу снег не залепляет
    const gy = Math.min(1, (end - y) / (3 * k)); if (gy < 0.3) continue;
    const bi = Math.max(0, Math.min(LB_NB - 1, Math.floor((b - 0.16) / 0.13))), w = 0.036 * q.s * s * size, wi = w < widths[0] * 1.2 ? 0 : w < widths[1] * 1.25 ? 1 : w < widths[2] * 1.25 ? 2 : 3;
    let lx = vx * dt, ly = vy * dt; const l = Math.hypot(lx, ly); if (l > maxL) { lx *= maxL / l; ly *= maxL / l; } else if (l < 0.6) { ly += 0.6; }
    B[bi * 4 + wi].push(x, y, x - lx, y - ly);
  }
  c.save(); c.lineCap = "round"; c.globalCompositeOperation = "lighter";
  for (let i = 0; i < B.length; i++) {
    const A = B[i]; if (!A.length) continue;
    const bi = Math.floor(i / 4), t = bi / (LB_NB - 1);
    const hue = mix(LB_COLD, mix(col, "#ffffff", 0.35 * t), clamp(t * 1.7) * lbSm(0, 0.35, lv));
    c.strokeStyle = exact565(mix("#000000", hue, Math.min(1, (tn ? 0.5 : 0.36) + (tn ? 0.5 : 0.64) * t)));
    c.lineWidth = widths[i % 4] * (size > 1.3 ? Math.min(2, size / 1.3) : 1); c.beginPath();
    for (let j = 0; j < A.length; j += 4) { c.moveTo(A[j], A[j + 1]); c.lineTo(A[j + 2], A[j + 3]); }
    c.stroke();
  }
  c.restore();
}

/** Позёмка: порыв тащит снег по земле — длинные низкие штрихи в свете лампы. */
function lbCreep(c, L, p, g, now) {
  const w = g.wind.at(now), pw = lbSm(0.5, 1.9, Math.abs(w.v)) * lbPct(p.creep); if (!(pw > 0.02)) return;
  const { W, k, tn } = L, N = Math.round((L.wide ? 210 : 140)), A = [[], [], []];
  for (let i = 0; i < N; i++) {
    const z = 5.5 + 10 * lbH(i, 91) ** 1.2, s = L.f / z, span = W + 60 * k, life = 900 + 700 * lbH(i, 92), q = now / life + lbH(i, 93), n = Math.floor(q), u = q - n;
    if (lbH(i + n * 131, 94) > pw) continue;
    const o = g.wind.at(now - u * life); let x = (lbH(i + n * 977, 95) * span + (w.d - o.d) * 2.1 * g.speed * s) % span; if (x < 0) x += span; x -= 30 * k;
    const X = ((x - L.cx) * z) / L.f, e = g.lv * g.power * 30 / ((X - L.light[0]) ** 2 + (z - L.light[2]) ** 2 + 22) * Math.sin(Math.PI * u), y = lbY(L, 0.16 + 0.14 * lbH(i, 96), z) - Math.sin(Math.PI * u) * 2 * k;
    if (lbHidden(L, x, y, z, 1)) continue;
    const l = Math.max(4 * k, Math.min(22 * k, Math.abs(w.v) * 2.1 * s * 0.13)), b = e > 0.5 ? 2 : e > 0.2 ? 1 : e > 0.06 ? 0 : -1; if (b >= 0) A[b].push(x, y, l * Math.sign(w.v) * (0.5 + 0.7 * lbH(i, 97)), (lbH(i + n * 31, 98) - 0.35) * 3.2 * k);
  }
  c.save(); c.globalCompositeOperation = "lighter"; c.lineCap = "round";
  A.forEach((a, b) => { c.strokeStyle = rgba(mix(g.col, "#ffffff", 0.3), (tn ? [0.2, 0.32, 0.46] : [0.14, 0.24, 0.36])[b]); c.lineWidth = (tn ? 1.7 : 1.2); c.beginPath(); for (let j = 0; j < a.length; j += 4) { c.moveTo(a[j], a[j + 1]); c.lineTo(a[j] - a[j + 2], a[j + 1] - a[j + 3]); } c.stroke(); });
  c.restore();
}

/** Снег съезжает с лапы и рассыпается пылью. */
function lbPowder(c, L, p, g, now, ev) {
  const T = L.main; if (!T || !ev) return;
  const { k, tn } = L, s = L.f / T.z, h0 = T.h * (0.5 + 0.28 * lbH(ev.n, 33)), R = T.r * (1 - h0 / T.h) ** 0.85, v = g.wind.at(now).v, N = tn ? 90 : 80, A = [[], []];
  const bx = lbX(L, T.x, T.z), by = lbY(L, 0, T.z);
  for (let i = 0; i < N; i++) {
    const r = lbH(i, 101), q = lbH(i, 102), t = (ev.t - r * 900) / 1000; if (t < 0 || t > 3) continue;
    const fall = Math.min(h0 - 0.1, (i % 3 ? 0.75 : 1.6) * t * (0.7 + 0.6 * q) + 0.45 * t * t * (i % 3 ? 0.25 : 1)), X = R * (0.35 + 0.7 * r) + fall * 0.24 * (0.6 + q) + v * 0.35 * t * t * (i % 3 ? 0.6 : 0.3) + (q - 0.5) * 0.5 * t;
    const x = bx + X * s, y = by - (h0 - fall) * s, f = 1 - t / 3; if (fall > h0 - 0.12) continue;
    A[i % 3 ? 0 : 1].push(x, y, (i % 3 ? 0.75 + 0.6 * t : 0.06 * s * (0.6 + q)), f);
  }
  const e = 0.14 + 0.86 * g.lv, col = mix(LB_COLD, mix(g.col, "#ffffff", 0.35), g.lv);
  c.save(); c.globalCompositeOperation = "lighter";
  if (!tn) for (let j = 0; j < A[0].length; j += 8) { const rr = (3 + 6 * (1 - A[0][j + 3])) * k; c.fillStyle = lvRadial(c, A[0][j], A[0][j + 1], rr, [[0, rgba(col, 0.17 * e * A[0][j + 3])], [1, rgba(col, 0)]], rgba(col, 0)); c.beginPath(); c.arc(A[0][j], A[0][j + 1], rr, 0, 7); c.fill(); }
  for (const set of A) for (let j = 0; j < set.length; j += 4) { const w = Math.max(tn ? 2 : 1.3, Math.min(4 * k, set[j + 2] * (tn ? 1.3 : 1))); c.fillStyle = rgba(col, Math.min(1, (0.35 + 0.65 * set[j + 3]) * e)); c.fillRect(set[j] - w / 2, set[j + 1] - w / 2, w, w); }
  c.restore();
}

/** Ближние хлопья не в фокусе. */
function lbBokeh(c, L, p, g, now) {
  const n = { few: L.wide ? 7 : 5, many: L.wide ? 16 : 11 }[p.bokeh] ?? 0; if (!n) return;
  const { W, H, k, tn } = L; c.save(); c.globalCompositeOperation = "lighter";
  for (let i = 0; i < n; i++) {
    const r = (4.5 + 6.5 * lbH(i, 111)) * k * lbPct(p.flake) ** 0.5, T = (9000 + 7000 * lbH(i, 112)) / Math.max(0.05, g.speed), q = now / T + lbH(i, 113), m = Math.floor(q), u = q - m, span = W + 4 * r;
    const a = g.wind.at(now), o = g.wind.at(now - u * T); let x = (lbH(i + m * 77, 114) * span + (a.d - o.d) * g.speed * 26 * k) % span; if (x < 0) x += span; x -= 2 * r; const y = -2 * r + u * (H + 4 * r);
    const d = Math.hypot(x - g.bulb[0], y - g.bulb[1]) / (170 * k), e = 0.45 + 0.55 * g.lv * clamp(1 - d), col = mix(LB_COLD, g.col, g.lv * clamp(1.25 - d));
    if (Math.hypot(x - g.bulb[0], y - g.bulb[1]) < r + 12 * k) continue;
    if (tn) { c.fillStyle = exact565(mix("#000000", col, 0.3 * e + 0.06)); c.beginPath(); c.arc(x, y, r * 0.8, 0, 7); c.fill(); }
    else { c.fillStyle = lvRadial(c, x, y, r, [[0, rgba(col, 0.16 * e)], [0.75, rgba(col, 0.2 * e)], [1, rgba(col, 0)]], rgba(col, 0)); c.beginPath(); c.arc(x, y, r, 0, 7); c.fill(); }
  }
  c.restore();
}

/** Свет в окне: стекло, переплёт, отсвет на снегу отлива. */
function lbGlass(c, L, v) {
  if (!L.hasHouse || !(v > 0.01)) return;
  const [x, y, w, h] = lbPane(L), s = Math.max(1, Math.round(L.k * 0.9 * Math.min(2, L.z)));
  if (x > L.W) return;
  c.fillStyle = exact565(mix("#0a0e18", "#ffb648", v)); c.fillRect(x, y, w, h);
  c.fillStyle = exact565(mix("#0a0e18", "#ffe2a0", v)); c.fillRect(x + Math.round(w * 0.12), y + Math.round(h * 0.12), Math.round(w * 0.34), Math.round(h * 0.5));
  c.fillStyle = exact565(mix("#0a0e18", "#c05a1c", v)); c.fillRect(x, y, Math.max(1, Math.round(w * 0.16)), h); c.fillRect(x + w - Math.max(1, Math.round(w * 0.16)), y, Math.max(1, Math.round(w * 0.16)), h);   // занавески
  c.fillStyle = "#1a1008"; c.fillRect(x + Math.round(w / 2 - s / 2), y, s, h); c.fillRect(x, y + Math.round(h * 0.36), w, s);
  c.save(); c.globalCompositeOperation = "lighter"; c.fillStyle = rgba("#ff9a30", 0.45 * v); c.fillRect(x - 3, y + h + 1, w + 6, Math.max(2, Math.round(0.1 * L.f / L.house.z)));
  if (!L.tn) { const r = w * 1.5; c.fillStyle = lvRadial(c, x + w / 2, y + h / 2, r, [[0, rgba("#ff9a30", 0.22 * v)], [1, rgba("#ff9a30", 0)]], rgba("#ff9a30", 0)); c.fillRect(x + w / 2 - r, y + h / 2 - r, r * 2, r * 2); }
  c.restore();
}

/** Без холстов (тесты): та же композиция простыми заливками. */
function lbPlain(c, L, col, lv, p) {
  const { W, H } = L, hy = Math.max(0, Math.round(L.hy)), lit = mix("#26324e", col, 0.6 * lv);
  c.fillStyle = exact565("#060a14"); c.fillRect(0, 0, W, H);
  c.fillStyle = exact565("#26324e"); c.fillRect(0, hy, W, Math.max(1, H - hy));
  c.fillStyle = exact565(lit); c.beginPath(); c.ellipse(lbX(L, 0.5, 11), lbY(L, 0, 11), 4 * (L.f / 11), 1.1 * (L.f / 11), 0, 0, Math.PI * 2); c.fill();
  for (const T of L.trees) { const s = L.f / T.z, x = lbX(L, T.x, T.z), y = lbY(L, 0, T.z); lbQuad(c, "#0c1410", [[x - T.r * s, y], [x, y - T.h * s], [x + T.r * s, y]]); }
  const s = L.f / 12; c.fillStyle = exact565(mix("#20242e", col, 0.4 * lv)); c.fillRect(lbX(L, L.pole.x - 0.12, 12), lbY(L, L.pole.h, 12), 0.24 * s, L.pole.h * s);
}

function lbDraw(c, st, p, th, W, H, mem) {
  const now = st.now, L = lbLayout(W, H, p), { tn, k } = L, red = reduced(p), cone = p.area === "lamp";
  L.hasFence = p.fence !== false; L.hasHouse = p.house !== false; L.fence.len = Math.hypot(L.fence.b[0] - L.fence.a[0], L.fence.b[1] - L.fence.a[1]);
  const share = p.$share > 0 ? p.$share : 1, own = +p.fps || 0, auto = (px) => LB_FPS.find(([m]) => px * share <= m)[1];
  const speed = Math.max(0.05, lbPct(p.speed)), power = lbPct(p.bright), base = p.hue === "own" ? vivid(p.color) : LB_HUES[p.hue] ?? LB_HUES.warm;
  const full = own ? lvFpsOf(p, own) : lvFpsOf(p, auto(W * H)), boxFps = own ? lvFpsOf(p, own) : lvFpsOf(p, auto(L.box[2] * L.box[3]));
  const { lv: raw, ember, eye } = lbLamp(p, now, full <= 5), lv = power > 0 ? raw : 0, col = mix(base, LB_EMBER, ember * 0.85), out = power > 0 ? eye : 1;
  const wind = lbWind(p, now, 45000 / speed), sw = cone ? 0 : lbSwing(p, now, wind), glass = lbPaneOn(p, now), gpow = power * lbPct(p.spot);
  if (typeof OffscreenCanvas === "undefined") lbPlain(c, L, col, lv, p);
  else {
    const key = [W, H, p.size, p.place, p.spruce, p.fence, p.house, p.wires, p.caps, p.trail, p.bright, p.spot, p.shadow, p.ground, p.sky, p.glow, p.tone].join();
    if (mem.lbKey !== key) {
      mem.lbKey = key; mem.lbG = lbGeo(L, p.trail !== false); mem.lbL = [];
      mem.lbN = lbNight(L, mem.lbG, p, lbPct(p.ground), lbPct(p.sky)); lbThings(mem.lbN.getContext("2d"), L, p, true, 1);
      mem.lbO = new OffscreenCanvas(W, H); lbThings(mem.lbO.getContext("2d"), L, p, false, power);
      mem.lbM = new OffscreenCanvas(W, H);
    }
    // ночь: при горящей лампе глаз её почти не видит, в темноте — привыкает
    c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
    c.globalAlpha = tn ? 0.3 + 0.7 * Math.round(out * 12) / 12 : 0.26 + 0.74 * out; c.drawImage(mem.lbN, 0, 0); c.globalAlpha = 1;
    if (lv > 0.004) {
      const M = mem.lbM.getContext("2d"), q = ((sw + 1) / 2) * (LB_SWAY - 1), i0 = Math.min(LB_SWAY - 2, Math.floor(q)), f = q - i0;
      const ground = (i) => (mem.lbL[i] ??= lbGround(L, mem.lbG, (i / (LB_SWAY - 1)) * 2 - 1, gpow, lbPct(p.shadow), Math.min(1.6, power) * lbPct(p.glow), p.tone === "flat"));
      M.globalCompositeOperation = "source-over"; M.globalAlpha = 1;
      if (f < 0.02) M.drawImage(ground(i0), 0, 0); else if (f > 0.98) M.drawImage(ground(i0 + 1), 0, 0);
      else { M.drawImage(ground(i0), 0, 0); M.globalAlpha = f; M.drawImage(ground(i0 + 1), 0, 0); M.globalAlpha = 1; }
      M.drawImage(mem.lbO, 0, 0);
      M.globalCompositeOperation = "multiply"; M.fillStyle = mix("#000000", col, tn ? Math.round(lv * 12) / 12 : lv); M.fillRect(0, 0, W, H);
      c.globalCompositeOperation = "lighter"; c.drawImage(mem.lbM, 0, 0); c.globalCompositeOperation = "source-over";
    }
  }
  lbGlass(c, L, glass);
  const N = Math.round((L.wide || L.tall ? 1550 : 1000)), want = Math.ceil(N * Math.max(1, lbPct(p.snow)));
  if (!mem.lbF || mem.lbF.length < want) mem.lbF = lbFlakes(want);
  const g = { wind, lv, col, out, fps: cone ? boxFps : full, speed, power: Math.min(1.5, power ** 0.6), flakes: mem.lbF, N };
  g.bulb = lbHead(c, L, sw, lv, col, tn, p.caps !== false, lbPct(p.glow) * Math.min(1.5, power));
  if (cone) {                                                          // вне рамки снег стоит
    const [x, y, w, h] = L.box, still = { ...g, wind: { at: () => ({ v: 0.15, d: 0 }), list: [] }, fps: 12 };
    c.save(); c.beginPath(); c.rect(0, 0, W, y); c.rect(0, y + h, W, H - y - h); c.rect(0, y, x, h); c.rect(x + w, y, W - x - w, h); c.clip(); lbFall(c, L, p, still, 1000000); c.restore();
    c.save(); c.beginPath(); c.rect(x, y, w, h); c.clip();
  }
  lbPowder(c, L, p, g, now, lbShed(p, now, wind));
  lbCreep(c, L, p, g, now);
  lbFall(c, L, p, g, now);
  lbBokeh(c, L, p, g, now);
  if (cone) c.restore();
  // свет и окно меняют весь экран; в режиме «только у фонаря» на это время рамка — весь экран
  const busy = raw < 1 || eye > 0 || (glass > 0 && glass < 1), sig = [busy, glass > 0.5].join(), moved = busy || (mem.lbSig !== undefined && mem.lbSig !== sig); mem.lbSig = sig;
  const all = !cone || moved, fps = all ? full : boxFps;
  return lvRet(1000 / fps, { until: Infinity, fps, rect: all ? [0, 0, W, H] : L.box, steady: true });
}

// ---------- заставка «Фонарь: один в поле» ----------
// Маленький фонарь посреди тёмного снежного поля: его свет виден только потому, что сквозь него падает снег.
// «Один в поле». Предмет — лампа под колпаком и конус снега под ней, самое светлое — колба.
// Свет — от лампы вниз конусом: снег в воздухе, овал на земле, скамейка, столб; дальше — слабый рассеянный по всему полю.
// Поверхность — снежное поле (считается по пикселю: рельеф, расстояние до лампы), от неба отделена тоном и полосой леса.
// Статика — два холста: «ночь» и «под лампой». Кадр — наплыв между ними по уровню света, поэтому моргание ничего не пересчитывает.
// Единица u = 1 px на 240×240 при приближении 100 %.
const LC_HD = 1.2;                                                   // крупность колпака
const LC_DAY = 86400000;
const LC_HUES = { warm: "#ffb054", sodium: "#ff8418", white: "#ffe9c8", mercury: "#9fe0ff" };
const LC_COOL = "#a9bfee";
const lcN = (v, d) => (Number.isFinite(+v) && v !== null && v !== "" ? +v : d);
const lcPct = (v, d = 100) => lcN(v, d) / 100;
const lcFrac = (v) => v - Math.floor(v);
const lcStep = (a, b, x) => { const t = clamp((x - a) / (b - a)); return t * t * (3 - 2 * t); };
const lcMul = (h, f) => hex(rgb(h).map((v) => v * f));

/** Плавный шум 0…1 по целой решётке. */
function lcNoise(x, y, s) {
  const ix = Math.floor(x), iy = Math.floor(y), fx = x - ix, fy = y - iy, u = fx * fx * (3 - 2 * fx), v = fy * fy * (3 - 2 * fy);
  const h = (i, j) => hash01((ix + i) * 7919 + (iy + j) * 104729 + s * 1299709);
  return lvLerp(lvLerp(h(0, 0), h(1, 0), u), lvLerp(h(0, 1), h(1, 1), u), v);
}
/** Гладкая фигура по опорным точкам (Катмулл — Ром отрезками: кривых нет в заглушках тестов). */
function lcPath(c, pts, closed) {
  const n = pts.length, at = (i) => (closed ? pts[(i + n) % n] : pts[Math.max(0, Math.min(n - 1, i))]);
  c.moveTo(pts[0][0], pts[0][1]);
  for (let i = 0; i < (closed ? n : n - 1); i++) {
    const a = at(i - 1), b = at(i), d = at(i + 1), e = at(i + 2);
    for (let j = 1; j <= 5; j++) {
      const t = j / 5, t2 = t * t, t3 = t2 * t, f = (k) => 0.5 * (2 * b[k] + (d[k] - a[k]) * t + (2 * a[k] - 5 * b[k] + 4 * d[k] - e[k]) * t2 + (3 * b[k] - a[k] - 3 * d[k] + e[k]) * t3);
      c.lineTo(f(0), f(1));
    }
  }
  if (closed) c.closePath();
}

// ---------- раскладка ----------
function lcLayout(W, H, p) {
  const wide = W > H * 1.2, tn = Math.min(W, H) >= 320, k = Math.min(W, H) / 240, z = clamp(lcPct(p.size), 0.5, 2.5), s = k * z;
  const place = p.place === "left" || p.place === "right" || p.place === "center" ? p.place : wide ? "right" : "left";
  const dir = place === "right" ? -1 : 1, reach = 30, hp = (wide ? 120 : 118) * clamp(lcPct(p.tall), 0.6, 1.3);
  const x0 = place === "center" ? W * 0.5 : place === "left" ? W * (wide ? 0.29 : 0.4) : W * (wide ? 0.69 : 0.6);
  const hx = lvLerp(x0, W * 0.5, clamp((z - 1) / 1.5) * 0.75);
  const by = Math.max(H * (wide ? 0.8 : 0.81), 8 * k + (hp + 32) * s), drop = 31, hz = by - drop * s;
  const tan = 0.42 * clamp(lcPct(p.cone), 0.4, 2), R = 9.5 + hp * tan, ratio = 0.23;
  return { W, H, wide, tn, k, z, s, dir, reach, hp, hx, hy: by - hp * s, by, hz, drop, px: hx - dir * reach * s, tan, R, ratio, dist: drop / ratio };
}

// ---------- события: слот n, случай — hash01(n); в сутках целое число слотов, поэтому каждый день в одно и то же время ----------
// [слот, мс; зерно; сдвиг начала; доля слота, в которой событие может опоздать]: сдвиги разные, чтобы события не шли строем.
const LC_EV = { blink: [30000, 0x1100, 0, 0], gust: [36000, 0x2200, 7000, 0.5], big: [90000, 0x3300, 31000, 0.5], animal: [96000, 0x4400, 64000, 0.4], far: [72000, 0x5500, 52000, 0.3] };
function lcSlot(p, kind, now, back = 0) {
  const ev = clamp(lcPct(p.events), 0, 4);
  if (ev < 0.04) return null;
  const [T0, seed, shift, late] = LC_EV[kind], T = T0 / ev, a = now + shift / ev, n = Math.floor(a / T) - back, N = Math.max(8, Math.round(LC_DAY / T)), m = ((n % N) + N) % N;
  return { T, n, N, m, t: a - n * T - T * late * hash01(seed + m * 13 + 63), r: (i) => hash01(seed + m * 13 + i * 7) };
}
// Порыв: скорость — колокол с быстрым набором и длинным хвостом, смещение — его интеграл в замкнутом виде.
const LC_SK = 0.72;
const lcGustD = (e) => Math.min(8000, e.T * 0.5);
const lcGustNet = (m) => { const a = hash01(0x2200 + m * 13), b = hash01(0x2200 + m * 13 + 7); return a < 0.2 ? 0 : (b < 0.24 ? -1 : 1) * (0.55 + 0.75 * hash01(0x2200 + m * 13 + 14)); };
/** Ветер: d — смещение снега (u) с начала времён, v — скорость сейчас (u/с), g — сила порыва 0…1 со знаком. */
function lcWind(p, now, mem, dir) {
  const w = clamp(lcPct(p.wind), 0, 3), sp = clamp(lcPct(p.speed), 0.05, 3), ts = now / 1000, b = w * sp;
  let d = b * (9 * ts - 5 * 11 * Math.cos(ts / 11) - 4 * 4.3 * Math.cos(ts / 4.3)), v = b * (9 + 5 * Math.sin(ts / 11) + 4 * Math.sin(ts / 4.3)), g = 0;
  const e = p.gusts === false ? null : lcSlot(p, "gust", now);
  if (e) {
    if (mem.lcGN !== e.N) { mem.lcGN = e.N; mem.lcG = new Float64Array(e.N + 1); for (let i = 0; i < e.N; i++) mem.lcG[i + 1] = mem.lcG[i] + lcGustNet(i); }
    const U = 440 * clamp(lcPct(p.gust), 0, 3) * Math.min(1.5, 0.3 + 0.7 * sp), net = lcGustNet(e.m), D = lcGustD(e), u = clamp(e.t / D), q = Math.pow(u, LC_SK);
    d += U * (Math.floor(e.n / e.N) * mem.lcG[e.N] + mem.lcG[e.m] + net * (q - Math.sin(LV_TAU * q) / LV_TAU));
    if (u > 0 && u < 1) { const f = (1 - Math.cos(LV_TAU * q)) * LC_SK * Math.pow(u, LC_SK - 1); v += (U * net * f) / (D / 1000); g = net * f / 2; }
  }
  return { d: d * dir, v: v * dir, g: g * dir, e };
}
// Моргания: [мс, уровень]. Провалы длиннее 240 мс, чтобы их поймал и кадр раз в 200 мс; не чаще двух в секунду.
const LC_BLINK = [
  [[0, 1], [50, 0.3], [310, 0.22], [360, 1], [800, 1], [850, 0.4], [1110, 0.35], [1160, 1]],
  [[0, 1], [600, 0.5], [1100, 0.62], [2100, 0.42], [2900, 1]],
  [[0, 1], [60, 0.03], [1900, 0], [1950, 0.75], [2250, 0.7], [2300, 0.04], [2900, 0.04], [2950, 0.8], [3500, 1]],
  [[0, 1], [60, 0.35], [330, 0.35], [380, 0.9], [760, 0.9], [810, 0], [6200, 0], [6400, 0.16], [7600, 0.3], [9400, 0.75], [10600, 1]],
];
function lcKeys(ks, t) {
  if (t <= 0 || t >= ks[ks.length - 1][0]) return 1;
  let i = 1; while (ks[i][0] < t) i++;
  return lvLerp(ks[i - 1][1], ks[i][1], (t - ks[i - 1][0]) / (ks[i][0] - ks[i - 1][0]));
}
function lcLevel(p, now) {
  if (p.blink === false) return 1;
  let l = 1;
  const b = lcSlot(p, "blink", now);
  if (b && b.r(0) < 0.62) { const kd = b.r(1), ks = LC_BLINK[kd < 0.45 ? 0 : kd < 0.72 ? 1 : kd < 0.94 ? 2 : 3], len = ks[ks.length - 1][0]; l = Math.min(l, lcKeys(ks, b.t - b.r(2) * Math.max(0, b.T - len))); }
  const g = p.gusts === false ? null : lcSlot(p, "gust", now);       // сильный порыв качает провода — лампа мигает на его пике
  if (g && Math.abs(lcGustNet(g.m)) > 0.85) l = Math.min(l, lcKeys(LC_BLINK[0], g.t - lcGustD(g) * 0.36));
  return l;
}

// ---------- статика ----------
const LC_BAYER = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5].map((v) => (v + 0.5) / 2);   // 0…8 — один уровень RGB555
/** Освещённость поля: рельеф + лампа. На TN — плавный спад мелким узором 4×4 или, по настройке, плоские ступени в форме самого света. */
function lcGround(a, b, L, p, lamp, bright) {
  const { W, H, s, hp, R, tn } = L, gr = clamp(lcPct(p.ground), 0, 2), rel = clamp(lcPct(p.relief), 0, 2), spill = clamp(lcPct(p.spill), 0, 2), flat = tn && p.tone === "flat", soft = tn && !flat;
  const y0 = Math.max(0, Math.floor(L.hz - 7 * s)), h = H - y0;
  if (h <= 0) return;
  const A = a.getImageData(0, y0, W, h), B = b.getImageData(0, y0, W, h), hgt = new Float32Array((W + 1) * (h + 1)), zz = new Float32Array(h + 1), hill = new Float32Array(W + 1);
  for (let x = 0; x <= W; x++) hill[x] = (lcNoise((x - L.hx) / (62 * s) + 40, 3, 5) * 5 + 0.5) * s;
  const bxw = -L.dir * L.reach;                                      // основание столба: у него надут сугроб
  for (let j = 0; j <= h; j++) {
    const z = L.drop / Math.max(0.9, (y0 + j - L.hz) / s + 1.2); zz[j] = z;
    const fade = 1 / (1 + (z / 2.6) ** 2);
    for (let x = 0; x <= W; x++) {
      const X = ((x - L.hx) / s) * z, Z = z * L.dist;
      const m1 = Math.exp(-(((X - bxw) / 15) ** 2) - ((Z - L.dist - 2) / 20) ** 2) * 5;
      hgt[j * (W + 1) + x] = rel * (lcNoise(X / 74 + 9, Z / 96, 1) * 15 + lcNoise(X / 27, Z / 44, 2) * 4.2 * fade + (flat ? 0 : lcNoise(X / 8, Z / 13, 3) * 0.7 * fade * fade)) + m1;
    }
  }
  const far = tn ? [32, 44, 84] : [36, 48, 84], near = tn ? [8, 14, 36] : [11, 15, 32], lc = rgb(lamp), wh = [255, 246, 226];
  for (let j = 0; j < h; j++) {
    const y = y0 + j, z = zz[j], Z = z * L.dist, dz = Z - L.dist, dzz = Math.max(0.5, (zz[j] - zz[j + 1]) * L.dist);
    for (let x = 0; x < W; x++) {
      const top = L.hz - hill[x], cov = tn ? (y >= top ? 1 : 0) : clamp(y + 1 - top);
      if (cov <= 0) continue;
      const i = j * (W + 1) + x, X = ((x - L.hx) / s) * z, sx = (hgt[i + 1] - hgt[i]) * s / z, sz = y > L.hz + s ? (hgt[i] - hgt[i + W + 1]) / dzz : 0;
      const rr = Math.hypot(X, dz), q = hp / Math.hypot(rr, hp), slope = clamp(1 + (sx * X + sz * dz) / hp * 1.5 + sz * 0.6, 0.3, 1.5);
      const core = lcStep(R * 1.1, R * 0.8, rr) * (0.72 + 0.28 * q) * (1 - 0.3 * Math.min(1, rr / R) ** 2);
      let I = (core * q ** 1.5 * 0.98 + spill * 0.2 * q ** 1.8) * slope * bright;
      let n = clamp((1 - lcStep(0, 60, (y - L.hz) / L.k)) * 0.95 + (sx * L.dir * 0.9 + sz * 0.6) * (tn ? 0.75 / (1 + (z / 3) ** 2) : 0.75) + 0.05, 0, 1.15);
      if (flat) {                                                     // TN: ступени одного тёплого тона — эллипсы, вытянутые вдоль поля; край чуть по волнам снега
        const e = (Math.hypot(X * 0.86, dz) / R) * (1 + (lcNoise(X / 52 + 5, Z / 17, 6) - 0.5) * 0.42 * lcStep(0.95, 1.5, rr / R)), t = spill;
        I = (e < 0.74 ? 1.02 : e < 0.91 ? 0.84 : e < 1.02 ? 0.56 : e < 1.2 ? 0.31 * t : e < 1.52 ? 0.17 * t : 0) * bright;
        n = Math.round(clamp(1 - lcStep(0, 60, (y - L.hz) / L.k) + (sx * L.dir * 0.9 + sz * 0.6) * 0.5 / (1 + (z / 3) ** 2), 0, 1) * 3) / 3; if (e < 2.3 && bright > 0.2) n = Math.max(n, 1 / 3);
      }
      const o = (j * W + x) * 4, w = clamp((I - 0.66) * 0.85, 0, 0.6), g = Math.min(1.05, I);
      for (let c = 0; c < 3; c++) {
        const am = (near[c] + (far[c] - near[c]) * n) * gr;
        const un = A.data[o + c], ub = B.data[o + c];
        A.data[o + c] = lvLerp(un, am, cov); B.data[o + c] = lvLerp(ub, am * (1 - 0.85 * lcStep(0.04, flat ? 0.3 : 0.6, I)) + (lc[c] * (1 - w) + wh[c] * w) * g, cov);
      }
      if (soft) { const t = LC_BAYER[(y & 3) * 4 + (x & 3)]; for (let c = 0; c < 3; c++) { A.data[o + c] = Math.min(255, A.data[o + c] + t) & 0xf8; B.data[o + c] = Math.min(255, B.data[o + c] + t) & 0xf8; } }
      A.data[o + 3] = B.data[o + 3] = 255;
    }
  }
  a.putImageData(A, 0, y0); b.putImageData(B, 0, y0);
}
/** Свет в воздухе: конус от кромки колпака. */
function lcHaze(b, L, p, lamp, bright) {
  const { W, H, s, tn } = L, f = clamp(lcPct(p.haze), 0, 2) * bright, sp = clamp(lcPct(p.spill), 0, 2) * bright;
  if (f <= 0 && sp <= 0) return;
  const im = b.getImageData(0, 0, W, H), lc = rgb(lamp), ry = L.R * L.ratio;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const X = (x + 0.5 - L.hx) / s, Y = (y + 0.5 - L.hy) / s;
    let I = 0;
    if (Y > 0 && Y < L.hp + ry) {
      const low = Math.max(0, Y - L.hp), r = (9.5 + Math.min(Y, L.hp) * L.tan) * (low ? Math.sqrt(Math.max(0, 1 - (low / ry) ** 2)) : 1), e = r > 0.5 ? Math.abs(X) / r : 9;
      if (e < 1.03) I = f * lcStep(1.02, tn ? 0.98 : 0.86, e) * (0.5 + 0.5 * Math.sqrt(Math.max(0, 1 - e * e))) * (0.1 + 0.5 / (1 + (Y / 30) ** 1.5)) * (1 - 0.75 * lcStep(L.hp * 0.7, L.hp + ry, Y));
    }
    if (!tn) I += sp * 0.2 / (1 + (X * X + Y * Y * (Y < 0 ? 1.8 : 0.7)) / 620);
    else if (I > 0) {                                                // TN: одна слабая ступень и не поверх поля — свет держат сами снежинки
      const e = Math.abs(X) / (9.5 + Math.min(Y, L.hp) * L.tan), v = Y / L.hp;
      I = y < L.hz - 6 * s && e < 1 && v < 1 ? f * 0.07 : 0;
    }
    if (I < 0.004) continue;
    const o = (y * W + x) * 4;
    for (let c = 0; c < 3; c++) im.data[o + c] += lc[c] * I;
    im.data[o + 3] = 255;
  }
  b.putImageData(im, 0, 0);
}
function lcSky(c, L, p) {
  const { W, H, s, tn, hz } = L, f = clamp(lcPct(p.sky), 0, 2), col = (r, g, b) => hex([r * f, g * f, b * f]);
  c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
  if (!tn) {                                                         // TN: чистое чёрное небо без полос; заснеженный лес чуть светлее него
    c.fillStyle = lvLinear(c, 0, 0, 0, Math.max(1, hz), [[0, col(0, 0, 3)], [0.5, col(2, 3, 9)], [1, col(14, 19, 38)]], col(2, 3, 9)); c.fillRect(0, 0, W, H); }
  for (let row = 0; row < 2; row++) {                                // лес: дальний ряд бледнее, ближний темнее
    c.fillStyle = row ? (tn ? lv565(col(8, 16, 40)) : col(3, 4, 10)) : tn ? lv565(col(0, 8, 24)) : col(7, 9, 21);
    c.beginPath(); c.moveTo(-2, H);
    const st = (row ? 5 : 4.2) * s;
    for (let i = Math.floor(-L.hx / st) - 1; L.hx + i * st < W + st; i++) {
      const x = L.hx + i * st, m = lcNoise(i / 9 + row * 50, 1, 8 + row), gap = row && m < 0.42 ? 0.25 : 1, hh = (row ? 3 + 13 * m : 8 + 9 * m) * gap * (0.6 + 0.6 * hash01(i * 31 + row * 977)) * s, g = hz - 1 * s;
      c.lineTo(x - st * 0.55, g - hh * 0.25); c.lineTo(x - st * 0.3, g - hh * 0.55); c.lineTo(x, g - hh); c.lineTo(x + st * 0.3, g - hh * 0.5); 
    }
    c.lineTo(W + 2, H); c.closePath(); c.fill();
  }
}
/** Столб, шея, колпак, скамейка. lit = null — ночной вид, иначе цвет добавки от лампы. */
function lcThings(c, L, p, lit, bright) {
  const { s, hx, hy, by, dir, tn } = L, X = (u) => hx + dir * u * s, Y = (u) => hy + u * s, G = (u) => by + u * s, gr = clamp(lcPct(p.ground), 0, 2);
  const col = (night, lamp) => (lit ? hex(rgb(lit).map((v, i) => v * Math.min(1.1, lamp * bright) + rgb(night)[i] * (tn ? lvLerp(1, 0.4, Math.min(1, bright)) : 1) * (1 - 0.7 * clamp(lamp * bright)))) : night), lw = (u, m = tn ? 2 : 1) => Math.max(m, u * s);
  const line = (pts, w, st, cap = "round") => { c.strokeStyle = st; c.lineWidth = w; c.lineCap = cap; c.lineJoin = "round"; c.beginPath(); pts.forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); c.stroke(); };
  const poly = (pts, f) => { c.fillStyle = f; c.beginPath(); pts.forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); c.closePath(); c.fill(); };
  const P = -L.reach, arc = [], n = 16;
  for (let i = 0; i <= n; i++) { const a = Math.PI * (1 - i / n); arc.push([X(P / 2 + (-P / 2) * Math.cos(a)), Y(-15 - 13 * Math.sin(a))]); }
  // скамейка — под лампой, чуть позади оси света
  if (p.bench !== false) {
    const bl = 35, b0 = -9, q = (u, v, d = 0) => [X(b0 + u * bl + d * 0.9), G(v - u * 2.2 - d * 0.75)];   // u — вдоль, v — высота, d — вглубь
    const wood = (i) => col(tn ? "#34406c" : "#141a2c", i), snow0 = lcMul(tn ? "#4a5a90" : "#42527e", gr), snow = (i) => (lit ? lcTop(lcGlow(lit, i * bright), lcMul(snow0, 1 - 0.5 * Math.min(1, bright))) : snow0);
    for (const u of [0.06, 0.94]) { line([q(u, 1, 6), q(u, -15.5, 6)], lw(1.7), wood(0.2)); line([q(u, 2.4), q(u, -5)], lw(1.7), wood(0.16)); line([q(u, -5.2), q(u, -5.2, 6)], lw(1.5), wood(0.3)); }
    poly([q(0, -5.4), q(1, -5.4), q(1, -5.4, 6), q(0, -5.4, 6)], wood(0.3));
    line([q(-0.02, -9.2, 6), q(1.02, -9.2, 6)], lw(2), wood(0.44)); line([q(-0.02, -13.2, 6), q(1.02, -13.2, 6)], lw(2.2), wood(0.52));
    line([q(-0.02, -4.6), q(1.02, -4.6)], lw(1.6), wood(0.34));
    poly([q(0, -6), q(0.5, -6.5), q(1, -6), q(1, -8, 5.6), q(0.5, -8.7, 5.6), q(0, -8, 5.6)], snow(0.98));     // снежная подушка
    line([q(0, -15, 6), q(0.5, -15.5, 6), q(1, -15, 6)], lw(2.3), snow(0.86));
  }
  // столб: снизу толще; со стороны лампы — светлая грань
  const dark = tn ? "#283458" : "#161c2e", base = [X(P), G(0.5)], mid = [X(P), G(-34)], top = [X(P), Y(-15)];
  line([base, mid], lw(4.2), col(dark, 0.1), "butt"); line([mid, top, ...arc], lw(2.7), col(dark, 0.1), "butt");
  const e = (u) => u * s, rim = (y) => X(P) + dir * y;
  if (lit) {
    const seg = 12;
    for (let i = 0; i < seg; i++) {                                  // грань ярче у лампы и у освещённой земли
      const t0 = i / seg, t1 = (i + 1) / seg, ya = lvLerp(base[1], top[1], t0), yb = lvLerp(base[1], top[1], t1), v = 0.34 + 0.34 * Math.pow(Math.abs(t0 - 0.45) / 0.55, 1.3), low = ya > mid[1];
      line([[rim(e(low ? 1.3 : 0.75)), ya], [rim(e(low ? 1.3 : 0.75)), yb]], lw(1.3), col(dark, tn ? Math.round(v * 5) / 5 + 0.1 : v), "butt");
    }
    line(arc.slice(1).map(([x, y]) => [x, y + e(0.7)]), lw(1.2), col(dark, 0.46), "butt");
  }
  line(arc.slice(1, 13).map(([x, y]) => [x, y - e(1.6)]), lw(1.7), lit ? col(dark, 0.12) : tn ? "#6078c0" : "#6f82b0");     // снег на шее
  const mound0 = lcMul("#3c4b76", gr), moundC = lit ? lcTop(lcGlow(lit, 0.6 * bright), lcMul(mound0, 1 - 0.7 * Math.min(1, bright))) : mound0;
  c.fillStyle = moundC; c.beginPath(); lcPath(c, [[X(P - 8), G(2.2)], [X(P - 4), G(0)], [X(P), G(-1.8)], [X(P + 4), G(-0.6)], [X(P + 9), G(2.2)], [X(P), G(3)]], true); c.fill();
  // колпак
  { const X = (u) => hx + dir * u * s * LC_HD, Y = (u) => hy + u * s * LC_HD;
  line([[X(0), Y(-16)], [X(0), Y(-10)]], lw(2.6), col(dark, 0.12), "butt");
  poly([[X(-2.6), Y(-12)], [X(2.6), Y(-12)], [X(3.8), Y(-8.5)], [X(7.4), Y(-4.8)], [X(10.6), Y(-1.2)], [X(10.6), Y(0.4)], [X(-10.6), Y(0.4)], [X(-10.6), Y(-1.2)], [X(-7.4), Y(-4.8)], [X(-3.8), Y(-8.5)]], col(tn ? "#182038" : "#1a2136", 0.09));
  if (lit) line([[X(-9.8), Y(0.2)], [X(9.8), Y(0.2)]], lw(1.3), col(dark, 0.95), "butt"); }
}
const lcGlow = (lit, i) => { const w = clamp((i - 0.55) * 1.1, 0, 0.6); return hex(rgb(lit).map((v, c) => (v * (1 - w) + [255, 246, 226][c] * w) * Math.min(1.05, i))); };
const lcTop = (a, b) => { const y = rgb(b); return hex(rgb(a).map((v, i) => Math.max(v, y[i]))); };
/** Тени на освещённом снегу: столб и скамейка. Рисуются чёрным по «добавке от лампы». */
function lcShade(b, L, p, bright) {
  const { s, hx, by, dir, tn } = L, X = (u) => hx + dir * u * s, G = (u) => by + u * s;
  const blob = (pts, a) => { b.fillStyle = `rgba(${tn ? "84,50,20" : "30,26,44"},${a})`; b.beginPath(); lcPath(b, pts.map(([x, y]) => [X(x), G(y)]), true); b.fill(); };
  for (let i = tn ? 1 : 3; i > 0; i--) {
    const o = (i - 1) * 0.7, a = (tn ? 0.62 : 0.32) * Math.min(1, bright * 1.5);
    if (p.bench !== false) blob([[-12 - o, 1.5], [-4, 3.4 + o], [16, 3.2 + o], [36 + o, 1.2 + o], [42 + o, -3], [34, -5.4 - o], [8, -3.4 - o], [-8, -1 - o]], a);
    blob([[-L.reach + 1, 1.4 + o * 0.5], [-L.reach - 20, 2.8 + o], [-L.reach - 46 - o * 3, 3.6], [-L.reach - 20, 1.2 - o], [-L.reach + 1, -0.6 - o * 0.5]], a * 0.9);
  }
}
function lcStatic(mem, L, p, lamp, bright) {
  const { W, H } = L, key = [W, H, L.z, p.tall, p.place, p.cone, p.haze, p.spill, p.ground, p.sky, p.relief, p.tone, p.bench, lamp, bright, lv565("#4488cc")].join();
  if (mem.lcKey === key) return;
  mem.lcKey = key;
  const mk = () => new OffscreenCanvas(W, H), cx = (o) => o.getContext("2d", { willReadFrequently: true });
  mem.lcA = mk(); mem.lcB = mk(); mem.lcFA = mk(); mem.lcFB = mk();
  const a = cx(mem.lcA), b = cx(mem.lcB);
  lcSky(a, L, p); b.drawImage(mem.lcA, 0, 0);
  lcGround(a, b, L, p, lamp, bright); lcShade(b, L, p, bright); lcHaze(b, L, p, lamp, bright);
  lcThings(cx(mem.lcFA), L, p, null, 1); lcThings(cx(mem.lcFB), L, p, lamp, bright);
  const r = Math.ceil(9 * L.s) + 2, o = new OffscreenCanvas(r * 2, r * 2), oc = o.getContext("2d");                          // мягкое ближнее хлопье
  oc.fillStyle = lvRadial(oc, r, r, r, [[0, "rgba(178,198,240,0.36)"], [0.6, "rgba(178,198,240,0.26)"], [1, "rgba(190,208,245,0)"]], "#ffffff"); oc.fillRect(0, 0, r * 2, r * 2);
  mem.lcDot = o;
}

// ---------- снег ----------
/** Ведро яркости 0…5 и цвета вёдер. На TN — чистые цвета, дальний снег мельче и реже. */
function lcPalette(L, lamp, p) {
  const dim = clamp(lcPct(p.cool), 0, 2), C = LC_COOL;
  if (L.tn) return [lcMul("#8898d0", Math.min(1.2, 0.3 + 0.7 * dim)), mix("#b8c6ff", lamp, 0.14), mix("#e0d8e0", lamp, 0.5), vivid(lamp), mix(vivid(lamp), "#ffffff", 0.3), mix(vivid(lamp), "#fffaf0", 0.68)].map((c) => exact565(c));
  return [rgba(C, Math.min(1, 0.42 * dim)), rgba(mix(C, lamp, 0.4), Math.min(1, 0.5 * (0.4 + 0.6 * dim))), rgba(mix(C, lamp, 0.75), 0.6), rgba(lamp, 0.78), rgba(mix(lamp, "#ffffff", 0.22), 0.94), mix(lamp, "#fffaf0", 0.6)];
}
const LC_CUT = [0.07, 0.15, 0.29, 0.5, 0.76];
const lcBucket = (I) => { let i = 0; while (i < 5 && I > LC_CUT[i]) i++; return i; };
/** Свет лампы в точке воздуха (u от лампы): внутри конуса — ярко и с чётким краем, снаружи — слабый рассеянный. */
function lcAir(L, x, y, dz) {
  const out = 0.42 / (1 + (x * x + y * y * (y < 0 ? 2.2 : 1)) / 1500);
  if (y <= 0) return [out * 0.8, 0];
  const r = (9.5 + y * L.tan) * Math.sqrt(1 - dz * dz), inn = lcStep(1.05, 0.93, Math.abs(x) / r);
  return [Math.max(out, inn * (0.36 + 0.66 / (1 + (y / 70) ** 2))), inn];
}
/** Слои (cone — плотный снег луча: живёт в полосе шириной с луч, заворот полосы всегда в тени): n на 57600 u², v — скорость, u/с, w — ширина, u, par — доля ветра, g0…g1 — где хлопья ложатся (0 — горизонт, 1 — низ экрана). */
const LC_LAYERS = {
  far: { n: 620, v: [13, 20], w: [1, 1.3], par: 0.5, s: 11 },
  beam: { n: 1250, v: [22, 36], w: [1.2, 2.1], par: 1, s: 23 },
  cone: { n: 460, v: [24, 40], w: [1, 1.9], par: 1, s: 71 },
  field: { n: 190, v: [34, 52], w: [1.5, 2.5], par: 1.35, s: 37 },
  near: { n: 20, v: [66, 96], w: [2.9, 4.4], par: 2.1, s: 53 },
};
function lcFlakes(c, L, p, G, name, half) {
  const { W, H, s, tn } = L, Q = LC_LAYERS[name], z = L.z, zs = Math.pow(z, 0.75), only = p.area === "lamp", more = clamp(lcPct(p.beam), 0, 3);
  const cone = name === "cone", beam = cone || name === "beam", dens = clamp(lcPct(p.amount), 0, 3) * (G.red ? 0.5 : 1) * (beam ? 1 : 1);
  const N = Math.round(cone ? Q.n * (tn ? 1.7 : 1) * dens * more : (Q.n * dens * ((W * H) / (L.k * L.k * 57600))) / Math.pow(z, beam ? 0.35 : 0.5)), u = L.k * zs;   // u — крупность хлопьев
  const sp = clamp(lcPct(p.speed), 0.05, 3), vs = L.k * Math.pow(z, 0.8) * sp, Wx = cone ? L.R * 2.3 * s : W + 44 * s, size = clamp(lcPct(p.flake), 0.4, 3), lenK = clamp(lcPct(p.trail), 0, 2);
  const bins = G.bins; for (const b of bins) b.length = 0;
  const hx = L.hx, hy = L.hy, vx = G.w.v * Q.par * L.k * Math.pow(z, 0.8), disp = G.w.d * Q.par * L.k * Math.pow(z, 0.8), ts = G.ts, floorB = Math.min(H + 12 * s, L.by);
  for (let i = half ?? 0; i < N; i += half === undefined ? 1 : 2) {
    const q = i * 6 + Q.s * 100003, r0 = hash01(q), r1 = hash01(q + 1), r2 = hash01(q + 2), r3 = hash01(q + 3), r4 = hash01(q + 4);
    const dz = beam ? (r3 - 0.5) * 1.5 : 0;
    let gy = name === "far" ? L.hz + (2 + r3 * 12) * s : beam ? L.by - dz * L.R * L.ratio * s : name === "field" ? lvLerp(L.by + 2 * s, H + 10 * s, r3) : H + 14 * s;
    gy = Math.min(gy, H + 14 * s);
    const v = lvLerp(Q.v[0], Q.v[1], r2) * vs, top = -12 * s, span = gy - top, y = top + lcFrac(r1 + (ts * v) / span) * span;
    const sw = (2 + 3 * r4) * s * (name === "far" ? 0.5 : 1), om = (0.7 + r4) * Math.min(1.5, 0.3 + 0.7 * sp), ph = r0 * 40 + ts * om;
    const x = lcFrac(r0 + disp / Wx) * Wx + (cone ? hx - Wx / 2 : sw * Math.sin(ph) - 22 * s), xv = vx + sw * om * Math.cos(ph);
    if (x < -10 * s || x > W + 10 * s) continue;
    const ux = (x - hx) / s, uy = (y - hy) / s;
    let [I, inn] = lcAir(L, ux, uy, dz);
    if (!beam) { I = Math.min(I, (name === "near" ? 0.2 : 0.36) / (1 + (ux * ux + uy * uy) / (name === "field" ? 9000 : 2600))); inn = 0; }
    I *= G.lv;
    if (only && (inn < 0.05 || name !== "beam") && I < 0.13) continue;
    if (cone) { if (inn < 0.12 || r4 > G.lv * 2.2) continue; } else if (beam) { const keep = inn > 0.5 ? 0.3 * Math.min(1, more) : 0.13 + I * 0.7; if (r4 > keep) continue; }
    if (half === 1 && Math.abs(ux) < 8 && uy > -1 && uy < 9) continue;                  // колбу снег не перечёркивает
    if (tn && !beam && I < 0.07 && r4 > 0.8) continue;
    let b = lcBucket(I * (0.72 + 0.56 * r2));
    const big = beam && inn > 0.5 ? 1.12 : 1;
    const wd = Math.max(tn ? 2 : 1.05, (cone ? 0.5 + 0.5 * inn : 1) * lvLerp(Q.w[0], Q.w[1], r3 * 0.5 + r4 * 0.5) * u * size * big), wc = Math.min(5, Math.max(0, Math.round(wd * 2) - 2));
    const sl = Math.hypot(xv, v) || 1, len = Math.max(tn ? (wc > 2 ? wd * 0.5 : wd) : wd * 0.6, Math.min(14 * s, sl * G.exp * lenK - (tn && wc > 2 ? wd : 0))), ex = (xv / sl) * len * 0.5, ey = (v / sl) * len * 0.5;
    const yy = Math.min(y + ey, gy);
    if (name === "near" && G.dot && r4 < 0.45 * Math.min(1, G.blur)) { G.soft.push(x, y, wd * (1.3 + r2 * 1.1) * Math.max(0.6, Math.min(1.8, G.blur)), I); continue; }
    bins[b * 6 + wc].push(x - ex, y - ey, x + ex, yy);
  }
  lcStrokes(c, name === "far" ? { ...G, pal: [G.palFar, ...G.pal.slice(1)] } : G, tn);
}
function lcStrokes(c, G, tn) {
  c.lineCap = tn ? "butt" : "round";
  for (let b = 0; b < 6; b++) for (let w = 0; w < 6; w++) {
    const a = G.bins[b * 6 + w]; if (!a.length) continue;
    c.strokeStyle = G.pal[b]; c.lineWidth = (w + 2) / 2;
    if (tn) { c.lineWidth = Math.max(2, Math.round(c.lineWidth)); c.lineCap = w > 2 ? "round" : "butt"; }
    c.beginPath(); for (let i = 0; i < a.length; i += 4) { c.moveTo(a[i], a[i + 1]); c.lineTo(a[i + 2], a[i + 3] + 0.01); } c.stroke();
  }
}
/** Свет лампы на земле в точке экрана. */
function lcPool(L, x, y) { const X = (x - L.hx) / L.s, Y = (y - L.by) / L.s / L.ratio, r = Math.hypot(X, Y); return lcStep(L.R * 1.12, L.R * 0.72, r) * 0.8 + 0.18 / (1 + (r / 90) ** 2); }
/** Позёмка: струи снега бегут над полем, пока дует. */
function lcDrift(c, L, p, G) {
  const g = Math.abs(G.w.g), amp = lcStep(0.12, 0.6, g);
  if (amp <= 0 || L.hz > L.H) return;
  const { W, H, s, tn } = L, N = Math.round((tn ? 74 : 52) * clamp(lcPct(p.gust), 0.3, 1.6)), Wx = W + 120 * s, bins = G.bins; for (const b of bins) b.length = 0;
  const bot = Math.min(H, L.by + 34 * s), sg = Math.sign(G.w.v) || 1;
  for (let i = 0; i < N; i++) {
    const a = hash01(i * 5 + 70001), b = hash01(i * 5 + 70002), d = hash01(i * 5 + 70003); if (d > amp) continue;
    const q = b * b, y = lvLerp(L.hz + 5 * s, bot, q), sp = 0.75 + 1.1 * q, x = lcFrac(a + (G.w.d * sp * s) / Wx) * Wx - 60 * s;
    const len = Math.min(30, 8 + Math.abs(G.w.v) * 0.09) * (0.5 + 0.8 * sp) * s * (0.5 + 0.5 * amp) * (0.6 + hash01(i * 5 + 70004)), n = 4, I = lcPool(L, x, y) * G.lv, bk = Math.max(0, Math.min(4, lcBucket(I * 0.7))), w = tn ? 2 : Math.round((0.9 + q * 1.2) * L.k * 2) / 2, wc = Math.min(5, Math.max(0, Math.round(w * 2) - 2));
    for (let j = 0; j < n; j++) {
      const xa = x - sg * len * (j / n), xb = x - sg * len * ((j + 1) / n), f = (xx) => y + Math.sin(xx / (17 * s) + a * 20) * 1.5 * s - Math.abs(xx - x) * 0.03;
      bins[bk * 6 + wc].push(xa, f(xa), xb, f(xb));
    }
  }
  lcStrokes(c, { ...G }, tn);
}
/** Крупные хлопья: входят сверху и уходят вниз, без заворота. */
function lcBig(c, L, p, G, now) {
  const e = p.big === false ? null : lcSlot(p, "big", now);
  if (!e || e.r(0) > 0.75) return;
  const { W, H, s, tn } = L, sp = clamp(lcPct(p.speed), 0.2, 3), N = Math.round(L.wide ? 40 : 26), bins = G.bins, t = (e.t - 1500) / 1000; for (const b of bins) b.length = 0;
  for (let i = 0; i < N; i++) {
    const a = hash01(i * 4 + e.m * 97 + 81001), b = hash01(i * 4 + e.m * 97 + 81002), d = hash01(i * 4 + e.m * 97 + 81003), v = (30 + 16 * b) * sp * L.k * Math.pow(L.z, 0.8), tt = t - d * 9;
    if (tt < 0) continue;
    const gy = i % 2 ? L.by + (b - 0.5) * 8 * s : lvLerp(L.by, H + 12 * s, b), y = -8 * s + tt * v; if (y > gy) continue;
    const x = a * W + Math.sin(tt * (1.3 + b) + a * 9) * (7 + 5 * b) * s + tt * 5 * s * (G.w.v > 0 ? 1 : -1), dz = (b - 0.5) * 1.3;
    const [I] = lcAir(L, (x - L.hx) / s, (y - L.hy) / s, dz), r = (2 + 1.5 * d) * L.k * Math.pow(L.z, 0.7) * clamp(lcPct(p.flake), 0.6, 2), k = Math.max(1, lcBucket(I * G.lv)), rot = tt * (1 + b) + a * 6;
    c.fillStyle = k < 3 ? (tn ? "#dce4ff" : rgba("#c8d6fa", 0.72)) : G.pal[k];
    { c.beginPath(); for (let j = 0; j < 3; j++) { const an = rot + j * 2.1, rr = r * (0.62 + 0.14 * j), xx = x + Math.cos(an) * r * 0.45, yy = y + Math.sin(an) * r * 0.4; c.moveTo(xx + rr, yy); c.arc(xx, yy, rr, 0, LV_TAU); } c.fill(); }
  }
}

// ---------- снег на колпаке ----------
/** Когда с колпака в последний раз съехал снег: мс назад и сила ветра; null — давно. */
function lcSlide(p, now) {
  if (p.slide === false || p.gusts === false) return null;
  for (let b = 0; b < 12; b++) {
    const e = lcSlot(p, "gust", now, b); if (!e || (b && e.t > 80000 + e.T)) return null;
    const t = e.t - lcGustD(e) * 0.5;
    if (Math.abs(lcGustNet(e.m)) > 0.7 && e.r(5) < 0.75 && t >= 0) return { t, sg: Math.sign(lcGustNet(e.m)) * 1, m: e.m };
  }
  return null;
}
function lcCap(c, L, p, G, now) {
  const { s, hx, hy, tn } = L, sl = lcSlide(p, now), full = clamp(lcPct(p.cap), 0, 2), h = (sl ? 0.22 + 0.78 * clamp(sl.t / 70000) : 1) * full * 5.8;
  const X = (u) => hx + u * s * LC_HD, Y = (u) => hy + u * s * LC_HD, dirt = G.lv;
  if (h > 0.3) {
    const bell = [[-10.4, -1.6], [-7.2, -5.2], [-3.6, -9], [0, -11.6], [3.6, -9], [7.2, -5.2], [10.4, -1.6]], up = [[10.9, -2.6 - h * 0.25], [8.2, -5.6 - h * 0.72], [4.4, -9.4 - h * 0.8], [0, -12 - h * 0.62], [-4.4, -9.4 - h * 0.8], [-8.2, -5.6 - h * 0.72], [-10.9, -2.6 - h * 0.25]];
    c.fillStyle = tn ? exact565(mix("#7088d0", G.lamp, 0.25 * Math.min(1, dirt))) : mix("#6f83b4", G.lamp, 0.3 * Math.min(1, dirt));
    c.beginPath(); lcPath(c, [...bell, ...up].map(([x, y]) => [X(x), Y(y)]), true); c.fill();
    c.strokeStyle = tn ? "#c8d8ff" : "#a8b9e0"; c.lineWidth = Math.max(tn ? 2 : 1, 1.1 * s); c.lineCap = "round";            // верхняя кромка светлее
    c.beginPath(); lcPath(c, up.slice(1, 6).map(([x, y]) => [X(x), Y(y + 0.6)]), false); c.stroke();
  }
  if (sl && sl.t < 3200 && full > 0) {                              // съехавший ком рассыпается в луче
    const n = 34, bins = G.bins; for (const b of bins) b.length = 0;
    for (let i = 0; i < n; i++) {
      const a = hash01(i * 3 + 90001), b = hash01(i * 3 + 90002), d = hash01(i * 3 + 90003), t = sl.t / 1000 - d * 0.5; if (t < 0) continue;
      const vt = 46 + 60 * b, y = -2 + vt * (t - (1 - Math.exp(-t * 2.4)) / 2.4) * 1.15, x = G.sg * (8 + 4 * a + (10 + 26 * (1 - b)) * t * 0.8) + (a - 0.5) * 8; if (y > L.hp + 4) continue;
      const [I] = lcAir(L, x, y, 0), w = (b > 0.75 ? 2.6 : 1.5) * L.k * Math.pow(L.z, 0.75), vy = vt * (1 - Math.exp(-t * 2.4)) * s * G.exp * 0.5;
      bins[lcBucket(Math.max(0.3, I) * G.lv) * 6 + Math.min(5, Math.max(0, Math.round(Math.max(tn ? 2 : 1, w) * 2) - 2))].push(X(x), Y(y), X(x) + G.sg * 2 * s, Y(y) + vy);
    }
    lcStrokes(c, G, tn);
  }
}

// ---------- зверь и следы ----------
/** Ход: идёт к свету, замирает под лампой, уходит. d — пройдено (u), at(d) — когда там был. */
function lcWalk(p, L, now, back) {
  if (p.animal === "no") return null;
  const e = lcSlot(p, "animal", now, back);
  if (!e || e.r(0) > 0.8) return null;
  const kind = p.animal === "fox" || p.animal === "hare" ? p.animal : e.r(1) < 0.62 ? "fox" : "hare";
  const way = e.r(2) < 0.75 ? -L.dir : L.dir;                        // чаще из пустоты к фонарю
  const wU = L.W / L.s, x0 = way > 0 ? -26 : wU + 26, hxU = L.hx / L.s, stop = Math.abs(hxU - L.dir * 20 - way * 3 - x0), all = wU + 52;
  const v = kind === "fox" ? 34 : 46, look = kind === "fox" ? 3200 : 2200, t = e.t - 1200, t1 = (stop / v) * 1000, ease = 500;
  const pos = (q) => (q <= t1 - ease ? (q / 1000) * v : q < t1 + ease ? stop - ((v / 1000) * (t1 + ease - q) ** 2) / (4 * ease) : q < t1 + ease + look ? stop : q < t1 + look + 3 * ease ? stop + ((v / 1000) * (q - t1 - ease - look) ** 2) / (4 * ease) : stop + ((q - t1 - look - 2 * ease) / 1000) * v);
  const at = (d) => (d < stop ? (d / v) * 1000 : (d / v) * 1000 + look + 2 * ease);
  const still = t > t1 + ease * 0.6 && t < t1 + ease + look + ease * 0.5, y = (d) => 8.5 + 1.8 * Math.sin(d / 46 + e.r(3) * 6);
  return { e, kind, way, x0, all, v, t, d: t < 0 ? -1 : pos(t), at, still, rest: t - t1 - ease, look, y };
}
function lcTracks(c, L, p, G, w, whole) {                          // whole ≥ 0 — вся цепочка гаснет ступенями (снег только у фонаря)
  const life = Math.max(3, lcN(p.tracks, 45)) * 1000, { s, tn } = L, hop = w.kind === "hare", step = hop ? 15 : 5.4;
  if (w.d < 0) return;
  const lists = [[], [], []], cold = [[], [], []];                    // cold — следы на тёмном поле TN: там видна светлая кромка, а не ямка
  for (let d = 2, i = 0; d < Math.min(w.d - 6, w.all); d += step, i++) {
    const age = whole >= 0 ? whole : (w.t - w.at(d + 6)) / life; if (age >= 1 || age < 0) continue;
    const x = (w.x0 + w.way * d) * s, y = L.by + w.y(d) * s, f = Math.floor(age * 3), m = 1 - age * 0.45;
    if (x < -4 || x > L.W + 4 || (tn && age > 0.8 && i % 2)) continue;
    const jx = hash01(i + w.e.m * 41) * 2.6 - 1.3, jy = hash01(i * 3 + w.e.m * 17) * 1.4 - 0.7;
    const to = (tn && Math.abs(x - L.hx) > L.R * 1.5 * s ? cold : lists)[f], put = (dx, dy, a, b) => to.push(x + w.way * (dx + (hop ? jx : jx * 0.3)) * s, y + (dy + jy * (hop ? 1 : 0.35)) * s, Math.max(1, a * s * m), Math.max(tn ? 1 : 0.6, b * s * m));
    if (hop) { put(3.4, -0.9, 1.7, 0.62); put(3, 1.1, 1.7, 0.62); put(-0.6, 0.1, 0.9, 0.5); put(-3, 0.3, 0.9, 0.5); } else put(0, i % 2 ? 0.75 : -0.75, 1.25, 0.6);
  }
  [...lists, ...cold].forEach((l, i) => {
    if (!l.length) return;
    c.fillStyle = i < 3 ? `rgba(10,12,34,${[0.66, 0.46, 0.26][i]})` : `rgba(96,112,176,${[0.7, 0.5, 0.3][i - 3]})`; c.beginPath();
    for (let i = 0; i < l.length; i += 4) { c.moveTo(l[i] + l[i + 2], l[i + 1]); c.ellipse(l[i], l[i + 1], l[i + 2], l[i + 3], 0, 0, LV_TAU); }
    c.fill();
  });
}
/** Лиса и заяц: гладкий силуэт, лапы по пройденному пути (не скользят), сверху — кромка света лампы. */
function lcAnimal(c, L, p, G, w) {
  if (w.d < 0 || w.d > w.all) return;
  const { s, tn } = L, fox = w.kind === "fox", sz = fox ? 1.2 : 1.1, x = (w.x0 + w.way * w.d) * s, I = lcPool(L, x, L.by + 8 * s) * G.lv;
  const ph = (w.d / (fox ? 19 : 30)) * LV_TAU, air = fox || w.still ? 0 : Math.abs(Math.sin(ph / 2)) * 5, y = L.by + (w.y(w.d) - air) * s, U = s * sz;
  const T = (q) => q.map(([a, b]) => [x + w.way * a * U, y + b * U]), coat = fox ? "#c65a1c" : "#6a5548";
  const body = mix(tn ? (fox ? "#4c5a94" : "#6070aa") : fox ? "#0d0d18" : "#2a3350", lcTint(coat, G.lamp), tn ? lcStep(0.12, 0.3, I) : clamp(I * 0.9)), dark = mix(tn ? "#34406e" : "#080a14", lcTint("#3a2218", G.lamp), tn ? lcStep(0.12, 0.3, I) : clamp(I * 0.7)), rimC = mix(body, lcGlow(G.lamp, 0.9), fox ? 0.42 : 0.7);
  const gx = L.by + w.y(w.d) * s, sh = clamp(((x - L.hx) / s) * 0.12, -7, 7);
  c.fillStyle = `rgba(34,20,30,${(0.22 + 0.36 * clamp(I)).toFixed(2)})`; c.beginPath(); c.ellipse(x + sh * s, gx + 0.8 * s, (fox ? 11 : 8.5) * U, 1.7 * U, 0, 0, LV_TAU); c.fill();
  const leg = (a, top, f, bend) => { const st = w.still ? 0 : Math.sin(ph + f) * (fox ? 3.4 : 4), up = w.still ? 0 : Math.max(0, Math.cos(ph + f)) * 1.5; c.moveTo(...T([[a, top]])[0]); c.lineTo(...T([[a + st * 0.4 + bend, top * 0.5 - up * 0.5]])[0]); c.lineTo(...T([[a + st, -0.2 - up]])[0]); };
  c.lineCap = "round"; c.lineJoin = "round"; c.strokeStyle = dark; c.lineWidth = Math.max(tn ? 2 : 1.1, 1.35 * U);
  const look = w.still ? lcStep(200, 700, w.rest) * lcStep(w.look - 100, w.look - 500, w.rest) : 0, bob = w.still ? 0 : Math.sin(ph * 2) * 0.35;
  c.beginPath();
  if (fox) { leg(-5.2, -5, 0, -0.8); leg(-4.4, -5, Math.PI, -0.8); leg(4.6, -5, Math.PI + 0.3, 0.3); leg(5.4, -5, 0.3, 0.3); c.stroke(); }
  c.fillStyle = body; c.beginPath();
  if (fox) {
    const ty = w.still ? 1.6 : bob * 2;
    lcPath(c, T([[-6.6, -7.4 + bob], [-10, -8 + ty], [-14.5, -6.6 + ty], [-18.5, -3.6 + ty], [-15, -3.4 + ty], [-10.5, -4.8 + ty], [-6.6, -5.4 + bob]]), true);                  // хвост
    lcPath(c, T([[-7, -7.6 + bob], [-3, -8.5 + bob], [2, -8.2 + bob], [5.6, -9.2 + bob], [7.4, -7.2 + bob], [5.6, -4.6 + bob], [1, -4.2 + bob], [-4, -4.8 + bob], [-7.2, -4.6 + bob]]), true); c.fill();
    const hx = 8.6 - look * 0.9, hy = -9.6 + bob - look * 3.4, n = 1.9 * look;                                                                                     // голова; look — поднял морду к лампе
    c.beginPath(); lcPath(c, T([[hx - 4.4, hy + 3.2], [hx - 2.6, hy - 1.5], [hx + 0.6, hy - 2.2], [hx + 2.6, hy - 0.6 - n * 0.5], [hx + 5.6, hy + 1 - n * 1.6], [hx + 2.4, hy + 2 - n * 0.8], [hx - 0.6, hy + 2.8]]), true);
    const ear = T([[hx - 2.4, hy - 1], [hx - 2.2, hy - 5.2], [hx - 0.2, hy - 1.8], [hx + 0.4, hy - 4.8], [hx + 1.5, hy - 1.2]]); c.moveTo(...ear[0]); for (const q of ear.slice(1)) c.lineTo(...q); c.closePath(); c.fill();
    c.fillStyle = mix("#39425e", lcTint("#fff0dc", G.lamp), clamp(I)); c.beginPath(); lcPath(c, T([[-14.6, -6.2 + ty], [-18.8, -3.6 + ty], [-15, -3.7 + ty]]), true); lcPath(c, T([[hx - 2.4, hy + 3], [hx + 1.2, hy + 2], [6.4, -5.2], [5, -5.4]]), true); c.fill();   // белые кончик хвоста и грудка
    if (I > 0.25) { c.strokeStyle = rimC; c.lineWidth = Math.max(tn ? 2 : 1, 0.8 * U); c.beginPath(); lcPath(c, T([[-9.5, -7.9 + ty], [-6, -7.6 + bob], [-3, -8.4 + bob], [2, -8.2 + bob], [4.6, -9 + bob]]), false); c.stroke(); }
  } else {
    const str = w.still ? 0 : Math.cos(ph) * 1.6, up = look * 5;      // сидит столбиком, когда слушает
    lcPath(c, T([[-6 - str + up * 0.7, -1.4], [-5.6 - str * 0.6 + up * 0.5, -5.2], [-1.6, -7.8 - up * 0.5], [3 + str * 0.5 - up * 0.3, -7 - up], [5 + str - up * 0.5, -5 - up * 0.9], [3.6 + str - up * 0.4, -2.2], [0, -1.6], [-3.4, -0.4]]), true); c.fill();
    const hx = 5.6 + str - up * 0.75, hy = -8 - up * 1.05, lay = w.still ? 0.3 : 2.6;
    c.beginPath(); lcPath(c, T([[hx - 2.4, hy + 1.6], [hx - 1.6, hy - 1.4], [hx + 1, hy - 1.7], [hx + 2.9, hy + 0.2], [hx + 1.2, hy + 1.8]]), true);
    lcPath(c, T([[hx - 1.5, hy - 1], [hx - 1.9 - lay, hy - 6], [hx - 0.6 - lay, hy - 6.4], [hx + 0.1, hy - 1.4]]), true); lcPath(c, T([[hx - 0.4, hy - 1.2], [hx + 0.4 - lay, hy - 6.6], [hx + 1.6 - lay, hy - 6.2], [hx + 1, hy - 1.3]]), true); c.fill();
    c.strokeStyle = body; c.lineWidth = Math.max(tn ? 2 : 1.2, 1.5 * U); c.beginPath();
    if (w.still) { c.moveTo(...T([[2.4, -4]])[0]); c.lineTo(...T([[3, -0.4]])[0]); } else { c.moveTo(...T([[3 + str, -4]])[0]); c.lineTo(...T([[5.5 + str * 2.2, -0.4]])[0]); c.moveTo(...T([[-5 - str, -3]])[0]); c.lineTo(...T([[-7 - str * 2, 0]])[0]); } c.stroke();
    c.fillStyle = mix("#55628a", lcTint("#f0e4d8", G.lamp), clamp(I)); lvCircle(c, ...T([[-6.4 - str + up * 0.7, -3]])[0], Math.max(1, 1.3 * U)); c.fill();
    if (I > 0.25) { c.strokeStyle = rimC; c.lineWidth = Math.max(tn ? 2 : 1, 0.8 * U); c.beginPath(); lcPath(c, T([[-5.4 - str * 0.6 + up * 0.5, -5.2], [-1.6, -7.7 - up * 0.5], [2.6 + str * 0.5 - up * 0.3, -7.2 - up]]), false); c.stroke(); }
  }
}
const lcTint = (a, l) => { const y = rgb(l); return hex(rgb(a).map((v, i) => (v * (110 + y[i])) / 330)); };

/** Огонёк вдали: кто-то едет за лесом. */
function lcFar(c, L, p, G, now) {
  const e = p.far === false ? null : lcSlot(p, "far", now);
  if (!e || e.r(0) > 0.7 || L.hz > L.H - 2) return;
  const D = Math.min(22000, e.T * 0.65), u = e.t / D; if (u < 0 || u >= 1) return;
  const w = e.r(1) < 0.5 ? 1 : -1, x = (w > 0 ? u : 1 - u) * (L.W + 20) - 10, see = lcStep(0.3, 0.55, lcNoise(x / (6 * L.s), 4, 21)); if (see < 0.15) return;
  const y = L.hz - 3.4 * L.s, r = (L.tn ? 1.5 : 1.15) * L.k;
  if (!L.tn) { c.fillStyle = lvRadial(c, x, y, 8 * L.k, [[0, rgba("#ffcf80", 0.4 * see)], [1, rgba("#ffcf80", 0)]], "rgba(0,0,0,0)"); c.fillRect(x - 9 * L.k, y - 9 * L.k, 18 * L.k, 18 * L.k); }
  c.fillStyle = L.tn ? "#ffcf70" : rgba("#ffe0a8", 0.4 + 0.6 * see);
  if (L.tn) { c.fillRect(Math.round(x) - 2, Math.round(y) - 1, 3, 3); } else { lvCircle(c, x, y, r); c.fill(); }
}
/** Лампа: колба, и на IPS — короткий мягкий блик. */
function lcBulb(c, L, G, bright) {
  const { s, hx, hy, tn } = L, v = clamp(G.lv * Math.min(1, 0.35 + 0.65 * bright) * (bright > 0 ? 1 : 0)), y = hy + 1.6 * s;
  c.save(); c.beginPath(); c.rect(hx - 60 * s, hy + 0.2 * s, 120 * s, 60 * s); c.clip();
  if (!tn && v > 0.02) { const r = 17 * s; c.globalCompositeOperation = "lighter"; c.fillStyle = lvRadial(c, hx, y, r, [[0, rgba(G.lamp, 0.85 * v)], [0.3, rgba(G.lamp, 0.36 * v)], [0.62, rgba(G.lamp, 0.1 * v)], [1, rgba(G.lamp, 0)]], "rgba(0,0,0,0)"); c.fillRect(hx - r, y - r, r * 2, r * 2); c.globalCompositeOperation = "source-over"; }
  if (tn && v > 0.05) { c.fillStyle = exact565(mix("#201810", vivid(G.lamp), Math.min(1, v * 1.2))); c.beginPath(); c.ellipse(hx, y, 9 * s, 7.2 * s, 0, 0, LV_TAU); c.fill(); }
  c.fillStyle = v > 0.12 ? mix(G.lamp, "#ffffff", clamp(0.35 + 0.6 * v)) : mix("#1c1a28", "#8a3414", bright > 0.02 ? clamp(v * 7 + 0.3) : 0); c.beginPath(); c.ellipse(hx, y, 6.2 * s, 5.2 * s, 0, 0, LV_TAU); c.fill();
  c.restore();
}

// ---------- кадр ----------
function lcDraw(c, st, p, th, W, H, mem) {
  const now = st.now, L = lcLayout(W, H, p), red = reduced(p), bright = clamp(lcPct(p.bright), 0, 2) ** 0.9, only = p.area === "lamp", more = clamp(lcPct(p.beam), 0, 3);
  const lamp = p.hue === "own" ? vivid(p.color) : LC_HUES[p.hue] ?? LC_HUES.warm;
  const lv = red && p.blink !== false ? 0.25 * Math.round(lcLevel(p, now) * 4) : lcLevel(p, now), wind = lcWind(p, now, mem, 1);
  // рамка: весь экран или только у фонаря (тогда весь экран уходит лишь на моргании и пока бежит зверь)
  const al = (v, up) => (up ? Math.ceil(v / 16) : Math.floor(v / 16)) * 16, rw = (L.R + 7) * L.s, x0 = Math.max(0, al(L.hx - rw)), y0 = Math.max(0, al(L.hy - 20 * L.s)), x1 = Math.min(W, al(L.hx + rw, 1)), y1 = Math.min(H, al(L.by + (L.R * L.ratio + 2) * L.s, 1));
  const walks = []; for (let b = 0; b < 8; b++) { const w = lcWalk(p, L, now, b); if (!w) continue; if (w.t - w.at(w.all) > Math.max(3, lcN(p.tracks, 45)) * 1000) break; walks.push(w); }
  const busy = only && walks.some((w) => w.d >= 0 && w.d <= w.all), fade = (w) => Math.floor(Math.max(0, w.t - w.at(w.all)) / (Math.max(3, lcN(p.tracks, 45)) * 200)) / 5;
  const mark = [lv, ...walks.map((w) => (w.d < 0 ? -1 : fade(w)))].join(), flare = mem.lcLv !== undefined && mem.lcLv !== mark, rect = !only || busy || flare || mem.lcBusy ? [0, 0, W, H] : [x0, y0, x1 - x0, y1 - y0];
  mem.lcLv = mark; mem.lcBusy = busy;
  const share = p.$share > 0 ? p.$share : 1, ms = 1.5 + rect[2] * rect[3] * share * 0.00085, set = lcN(p.fps, 0);
  const fps = lvFpsOf(p, set || (only ? [20, 15, 10].find((f) => f * ms <= 620) ?? 5 : [15, 10].find((f) => f * ms <= 530) ?? (W * H * share > 80000 ? 5 : 10)));

  // статика
  if (typeof OffscreenCanvas === "undefined") {                       // без холстов (тесты) — плоский вид
    c.fillStyle = "#05070f"; c.fillRect(0, 0, W, H);
    if (L.hz < H) { c.fillStyle = "#2c3860"; c.fillRect(0, Math.max(0, L.hz), W, H); c.fillStyle = mix("#2c3860", lamp, 0.8 * clamp(lv * bright)); c.beginPath(); c.ellipse(L.hx, L.by, L.R * L.s, L.R * L.ratio * L.s, 0, 0, LV_TAU); c.fill(); }
    lcThings(c, L, p, null, 1);
  } else {
    lcStatic(mem, L, p, lamp, bright);
    c.drawImage(mem.lcA, 0, 0);
    if (lv > 0 && lv < 1 && bright > 0.1 && L.by < H + L.R * L.s) {   // слабый накал: синева снега под лампой гасится, иначе пятно сереет
      c.fillStyle = `rgba(30,12,0,${((L.tn ? 0.75 : 0.4) * Math.min(1, lv * 3)).toFixed(3)})`; c.beginPath(); c.ellipse(L.hx, L.by, L.R * 1.06 * L.s, L.R * 1.06 * L.ratio * L.s, 0, 0, LV_TAU); c.fill();
    }
    if (lv > 0) { c.save(); c.globalAlpha = lv; c.drawImage(mem.lcB, 0, 0); c.restore(); }
  }
  const G = { now, ts: now / 1000, lv: lv * Math.min(1.5, bright), w: wind, exp: Math.max(0.07, 1 / fps) * (L.tn ? 0.44 : 0.75), red, lamp, pal: lcPalette(L, lamp, p), palFar: L.tn ? exact565(lcMul("#6878b8", Math.min(1.35, 0.3 + 0.7 * clamp(lcPct(p.cool), 0, 2)))) : rgba(LC_COOL, Math.min(1, 0.32 * clamp(lcPct(p.cool), 0, 2))), bins: Array.from({ length: 36 }, () => []), soft: [], blur: clamp(lcPct(p.blur), 0, 3), dot: L.tn ? null : mem.lcDot, sg: 1 };
  const sl = lcSlide(p, now); if (sl) G.sg = lcGustNet(sl.m) < 0 ? -1 : 1;
  if (!only) lcFar(c, L, p, G, now);
  for (const w of walks) lcTracks(c, L, p, G, w, only && !busy ? fade(w) : -1);
  c.save();
  if (only) { c.beginPath(); c.rect(x0, y0, x1 - x0, y1 - y0); c.clip(); }
  if (!only) lcFlakes(c, L, p, G, "far");
  lcFlakes(c, L, p, G, "beam", 0); lcFlakes(c, L, p, G, "cone", 0);
  c.restore();
  // предметы — поверх дальнего снега
  if (mem.lcFA) {
    c.drawImage(mem.lcFA, 0, 0);
    if (lv > 0) { c.save(); c.globalAlpha = lv; c.drawImage(mem.lcFB, 0, 0); c.restore(); }
  }
  lcBulb(c, L, G, bright); lcCap(c, L, p, G, now);
  for (const w of walks) lcAnimal(c, L, p, G, w);
  c.save();
  if (only) { c.beginPath(); c.rect(x0, y0, x1 - x0, y1 - y0); c.clip(); }
  lcFlakes(c, L, p, G, "beam", 1); lcFlakes(c, L, p, G, "cone", 1);
  if (!only) lcFlakes(c, L, p, G, "field");
  if (!only) lcDrift(c, L, p, G);
  if (!only) { lcBig(c, L, p, G, now); lcFlakes(c, L, p, G, "near"); }
  for (let i = 0; i < G.soft.length; i += 4) { const r = G.soft[i + 2]; c.drawImage(G.dot, G.soft[i] - r, G.soft[i + 1] - r, r * 2, r * 2); }
  c.restore();
  return lvRet(1000 / fps, { until: Infinity, fps, rect, steady: true });
}

const AMBIENT_SKINS = [
  {
    id: "warp", name: "Варп",
    params: [{ key: "speed", type: "range", label: "Скорость", min: 1, max: 10, def: 4 },
      { key: "accent", type: "color", label: "Цвет редких звёзд", theme: "accent2" }],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem) {
      // полёт сквозь звёзды в круглом иллюминаторе: рама стоит, движется только круг
      const b = lvEnter(c, W, H), dt = lvDt(mem, st.now), fps = lvFpsOf(p, 20), CX = 120, CY = 120, R = 100;
      const COLS = [th.fg, th.fg, th.fg, th.fg, p.accent, mix(p.accent, th.fg, 0.5), th.accent];
      mem.st ??= Array.from({ length: 140 }, (_, i) => ({ x: lvRnd(i) * 2 - 1, y: lvRnd(i + 500) * 2 - 1, z: 0.05 + lvRnd(i + 900) * 0.95, c: COLS[i % COLS.length] }));
      const v = 0.08 + p.speed * 0.06;
      c.save(); lvCircle(c, CX, CY, R); c.fillStyle = th.bg; c.fill(); c.clip();
      c.lineCap = "round";
      for (const q of mem.st) {
        q.z -= v * dt;
        if (q.z < 0.03) { q.x = Math.random() * 2 - 1; q.y = Math.random() * 2 - 1; q.z = 1; continue; }
        const z1 = Math.min(1, q.z + v * 0.09), x0 = CX + (q.x / q.z) * 60, y0 = CY + (q.y / q.z) * 60, x1 = CX + (q.x / z1) * 60, y1 = CY + (q.y / z1) * 60;
        if (Math.hypot(x0 - CX, y0 - CY) > R + 10) { q.z = 0; continue; }
        c.globalAlpha = lvClamp(1.2 - q.z, 0.15, 1); c.strokeStyle = q.c; c.lineWidth = 0.6 + (1 - q.z) * 2.6;
        c.beginPath(); c.moveTo(x1, y1); c.lineTo(x0 + 0.01, y0); c.stroke();
      }
      c.restore(); c.globalAlpha = 1; c.lineCap = "butt";
      c.strokeStyle = th.card; c.lineWidth = 12; lvCircle(c, CX, CY, R + 6); c.stroke();
      c.fillStyle = th.dim; for (let i = 0; i < 12; i++) { const a = (i * LV_TAU) / 12; lvCircle(c, CX + Math.cos(a) * (R + 6), CY + Math.sin(a) * (R + 6), 2); c.fill(); }
      return lvRet(1000 / fps, { until: Infinity, fps, rect: b.r(CX - R, CY - R, 2 * R, 2 * R) });
    },
  },
  {
    id: "fire", name: "Камин",
    pull: { src: "clock", skins: ["swarm", "nixie", "seg"] },  // настройки этих скинов берутся у источника «Часы» (Scene → p.$pull)
    params: [
      { key: "dir", type: "select", label: "Направление", options: [["fwd", "вперёд"], ["back", "назад (перемотка)"], ["ping", "туда и обратно"]], def: "fwd" },
      { key: "swing", type: "range", label: "Туда и обратно: полпериода, с", min: 5, max: 120, def: 20 },
      { key: "tongues", type: "range", label: "Языков пламени", min: 3, max: 12, def: 7 },
      { key: "cell", type: "select", label: "Пиксель пламени", options: [[3, "крупный (3 px)"], [2, "мелкий (2 px)"]], def: 3 },
      { key: "fps", type: "select", label: "Кадров в секунду (потолок)", options: [[10, "10"], [15, "15"], [20, "20"], [30, "30"]], def: 15 },
      { key: "fsize", type: "range", label: "Размер пламени, % (кирпичи и поленья не меняются)", min: 40, max: 130, def: 100 },
      { key: "clock", type: "select", label: "Часы (у скинов — настройки из источника «Часы»)", options: [["no", "нет"], ["text", "текст"], ["swarm", "Рой"], ["nixie", "Газоразрядные лампы"], ["seg", "ВЛИ"]], def: "text",
        compat: { true: "text", false: "no", top: "text", mid: "text", bottom: "text" } },
      { key: "cx", type: "range", label: "Часы: по горизонтали, % (0 — слева, 100 — справа)", min: 0, max: 100, def: 50 },
      { key: "cy", type: "range", label: "Часы: по вертикали, % (0 — сверху, 100 — снизу)", min: 0, max: 100, def: 0 },
      { key: "cscale", type: "range", label: "Размер часов-прибора (Рой, лампы, ВЛИ), %", min: 25, max: 100, def: 40 },
      { key: "csize", type: "range", label: "Размер текстовых часов, px", min: 16, max: 64, def: 22 },
      { ...H24, label: "Текстовые часы: 24 часа" },
      { key: "csec", type: "bool", label: "Текстовые часы: секунды", def: false },
      { key: "cdate", type: "bool", label: "Текстовые часы: дата", def: false },
      { key: "ccolor", type: "select", label: "Текстовые часы: цвет", options: [["warm", "тёплый"], ["fg", "цвет темы"], ["white", "белый"]], def: "warm" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem = {}) {
      // костёр крупным планом: красная кирпичная стенка, груда поленьев и высокие языки пламени с бело-жёлтым ядром.
      // Языки — слои плоских цветов на сетке 2–3 px (сужаются к кончику, качаются, рваный край мерцает по пикселю);
      // кирпичи подсвечены огнём в 8 ступеней и мерцают по одному; на поленьях пульсируют угли; летят искры.
      // Вся картина — функция одного времени tt (искры тоже), поэтому «назад» — настоящая перемотка, без памяти кадров
      const red = p.$motion === "reduced", b = lvEnter(c, W, H), fps = p.fps || 15, CELL = p.cell === 2 && !red ? 2 : 3, N = lvClamp(Math.round(p.tongues ?? 7), 3, 12), K = lvClamp((p.fsize ?? 100) / 100, 0.4, 1.3);
      // всё, что мерцает вне пламени (свет на кирпичах, полена, искры), — в полосе ZONE: изменившиеся плитки и рамка движения
      // остаются уже 70 % экрана, и страница шлёт обычное движение, а не «видео» на весь экран. В режиме «reduced» (страница
      // не успевает) — без мерцания кирпичей, без шума по краю пламени и без искр через одну, а кадры в секунду те же
      const HALF = Math.min(120, Math.round(88 * Math.max(1, K))), ZL = 120 - HALF;
      const fr = (x) => x - Math.floor(x), t = st.now, P = Math.max(5, p.swing || 20) * 1000, m2 = ((t % (2 * P)) + 2 * P) % (2 * P);
      const tt = p.dir === "back" ? -t : p.dir === "ping" ? (m2 < P ? m2 : 2 * P - m2) : t, TK = Math.floor(tt / 110);
      const clamp8 = (v) => (v < 0 ? 0 : v > 7 ? 7 : v);
      lvFill(c, b, "#0a0302");
      // стенка: кладка вразбежку 44×16 (кирпич 42×14); ступень света — от расстояния до костра и мерцания
      const Fb = (x, y) => 0.5 + 0.5 * (0.5 * Math.sin(tt / 530 - x / 40) + 0.3 * Math.sin(tt / 310 + y / 30) + 0.2 * Math.sin(tt / 1170));
      for (let r = 0; r < 15; r++) {
        const by = r * 16 + 8, off = r % 2 ? 22 : 0;
        for (let k = -1; k < 6; k++) {
          const bx = off + k * 44 + 22, L = Math.exp(-(((bx - 120) ** 2) / (2 * 85 * 85) + ((by - 205) ** 2) / (2 * 105 * 105)));
          const amp = red ? 0 : lvClamp((HALF - 22 - Math.abs(bx - 120)) / 32, 0, 1) * lvClamp((by - 44) / 32, 0, 1);  // у края полосы и вверху — без мерцания, шва нет
          const q = clamp8(Math.round(L * (0.45 + 0.7 * (0.5 + (Fb(bx, by) - 0.5) * amp)) * 7.4 + (lvRnd(r * 11 + k + 3) - 0.5) * 0.9));
          c.fillStyle = LV_MORTAR[q]; c.fillRect(off + k * 44, r * 16, 44, 16);
          c.fillStyle = LV_BRICK[q]; c.fillRect(off + k * 44 + 1, r * 16 + 1, 42, 14);
        }
      }
      // языки: tg — {x, H, w, sw, sf, ph, lean}; поле заливается уровнями огня 1…6
      const flames = (tg, X0, Y0, NX, NY, yBase) => {
        const lv = new Uint8Array(NX), hc = CELL / 2;
        for (let j = 0; j < NY; j++) {
          const Y = Y0 + j * CELL + hc;
          for (let i = 0; i < NX; i++) {
            const X = X0 + i * CELL + hc;
            let keep = 1;
            for (const q of tg) {
              const h = (yBase - Y) / q.H;
              if (h <= 0 || h >= 1) continue;
              const w = q.w * (1 - h) ** 0.8, d = (X - (q.x + q.sw * Math.sin(tt * q.sf + h * 3.4 + q.ph) * h ** 1.1 * 16 + q.lean * h * 16)) / w;
              if (d * d < 1) keep *= 1 - (1 - d * d) * (1 - h * 0.55);
            }
            let I = 1 - keep;
            if (I > 0.02 && !red) I += (lvRnd(i * 17 + j * 31 + TK * 101 + CELL) - 0.5) * 0.1;
            lv[i] = I < 0.1 ? 0 : I < 0.25 ? 1 : I < 0.42 ? 2 : I < 0.6 ? 3 : I < 0.78 ? 4 : I < 0.9 ? 5 : 6;
          }
          lvRuns(c, lv, LV_FLAME, X0, Y0 + j * CELL, CELL);
        }
      };
      // n языков поровну на ширине span от x0; у краёв ниже и шире у основания, когда языков мало
      // K — размер пламени: высота, ширина, разлёт и раскачка; основание (низ) стоит на месте. Высота мягко упирается в поле
      const soft = (h, k0, mx) => (h <= k0 ? h : k0 + (mx - k0) * Math.tanh((h - k0) / (mx - k0)));
      const tongues = (n, x0, span, hMax, drop, w0, seed, k0, mx) => Array.from({ length: n }, (_, j) => {
        const rn = (a) => lvRnd(seed + j * 13 + a), mid = Math.abs(j - (n - 1) / 2), dx = n > 1 ? span / (n - 1) : 0;
        const live = 0.68 + 0.32 * (0.6 * (0.5 + 0.5 * Math.sin(tt * (0.0011 + rn(1) * 0.0012) + rn(2) * 6.28)) + 0.4 * (0.5 + 0.5 * Math.sin(tt * (0.0029 + rn(3) * 0.002) + rn(4) * 6.28)));
        const fl = lvRnd(Math.floor(tt / 1400) * 7 + seed + j) > 0.82 ? 0.2 * Math.sin(Math.PI * fr(tt / 1400)) : 0;  // редкая вспышка языка
        const ctr = x0 + span / 2, x = n > 1 ? x0 + j * dx + (rn(5) - 0.5) * 10 : ctr;
        return { x: ctr + (x - ctr) * K, H: soft((hMax - mid * drop + rn(6) * 20) * (live + fl) * K, k0, mx), w: (w0 + rn(7) * 8) * K, sw: (0.6 + rn(8) * 0.6) * K, sf: 0.0035 + rn(9) * 0.003, ph: rn(10) * 6.28, lean: (rn(11) - 0.5) * 1.2 * K };
      });
      const nMain = N, nLow = Math.round(N * 9 / 7);
      const w0m = 16 * lvClamp(Math.sqrt(7 / nMain), 0.85, 1.5), spanM = Math.min(126, 168 - 2 * (w0m + 8));  // широкое основание — меньше разлёт, чтобы пламя не уходило за полосу
      const mainTg = tongues(nMain, 119 - spanM / 2, spanM, 185, nMain > 1 ? 132 / (nMain - 1) : 0, w0m, 100, 170, 198);
      const lowTg = tongues(nLow, 52, 136, 46, nLow > 1 ? 36 / (nLow - 1) : 0, 9 * lvClamp(Math.sqrt(9 / nLow), 0.85, 1.4), 300, 60, 100);
      const ext = CELL * Math.ceil(Math.max(0, K - 1) * 40 / CELL);  // при K > 1 поле шире, чтобы края не обрезались
      flames(mainTg, 21 - ext, 24, Math.round(198 / CELL) + (2 * ext) / CELL, Math.round(198 / CELL), 222);
      // три полена: два сзади (под ними видны языки), спереди — большое и малое
      const F = red ? 0.5 : 0.5 + 0.5 * (0.5 * Math.sin(tt / 530) + 0.3 * Math.sin(tt / 310 + 1) + 0.2 * Math.sin(tt / 1170 + 2)), LIT = LV_LOGLIT[F < 0.33 ? 0 : F < 0.66 ? 1 : 2];
      const logT = (q, fn) => { c.save(); c.translate(q.x, q.y); lvRot(c, q.a); fn(); c.restore(); };
      const log = (q) => {
        logT(q, () => {  // тело и полоска света постоянны; мерцание света и угли — ниже, только внутри полосы ZONE
          c.fillStyle = LV_BARK; lvRR(c, -q.L / 2, -q.T / 2, q.L, q.T, q.T * 0.42); c.fill();
          c.fillStyle = LV_BARK_D; lvRR(c, -q.L / 2 + 4, q.T / 2 - 7, q.L - 8, 6, 3); c.fill();
          c.fillStyle = LV_LOGLIT[1]; lvRR(c, -q.L / 2 + 6, -q.T / 2 + 1, q.L - 12, 5, 2.5); c.fill();
          c.fillStyle = LV_RING; c.beginPath(); c.ellipse(q.L / 2 - 5, 0, 5, q.T / 2 - 2, 0, 0, LV_TAU); c.fill();
          c.strokeStyle = LV_RING_D; c.lineWidth = 1; c.beginPath(); c.ellipse(q.L / 2 - 5, 0, 2.5, q.T / 2 - 6, 0, 0, LV_TAU); c.stroke();
        });
        c.save(); c.beginPath(); c.rect(ZL, 0, 2 * HALF, 240); c.clip();
        logT(q, () => {
          if (LIT !== LV_LOGLIT[1]) { c.fillStyle = LIT; lvRR(c, -q.L / 2 + 6, -q.T / 2 + 1, q.L - 12, 5, 2.5); c.fill(); }
          for (let k = 0; k < 5; k++) {  // трещины с углями: каждая пульсирует по-своему
            const e = Math.sin(tt / (520 + k * 140 + q.id * 90) + k * 2.3 + q.id), col = LV_EMBER[e < -0.25 ? 0 : e < 0.45 ? 1 : 2];
            c.fillStyle = col; c.fillRect(-q.L / 2 + 14 + k * (q.L - 30) / 4.4, -2 + (k % 2) * 3, 8 + (k % 3) * 3, 2);
          }
        });
        c.restore();
      };
      log({ id: 0, x: 84, y: 204, L: 104, T: 24, a: -0.28 });
      log({ id: 1, x: 158, y: 202, L: 100, T: 22, a: 0.3 });
      flames(lowTg, 30 - ext, 114, Math.round(180 / CELL) + (2 * ext) / CELL, Math.round(102 / CELL), 216);  // низкие языки между поленьев
      log({ id: 2, x: 116, y: 227, L: 172, T: 30, a: -0.03 });
      log({ id: 3, x: 194, y: 231, L: 80, T: 24, a: -0.1 });
      // искры: у каждой дорожки свой цикл — взлёт с раскачкой, остывание от белого к красному; позиция — из времени
      for (let i = 0; i < 22; i++) {
        const Ti = 2600 + 1800 * lvRnd(i + 700), a = tt / Ti + lvRnd(i + 720), cyc = Math.floor(a), u = a - cyc, hh = (k) => lvRnd(i * 131 + cyc * 17 + k);
        if (hh(1) > 0.65) continue;
        const tau = (u * Ti) / 1000, ph = hh(6) * 6, x = 84 + 72 * hh(2) + (hh(4) - 0.5) * 14 * tau + 6 * (Math.sin(tau * 3.8 + ph) - Math.sin(ph)), y = 130 + 40 * hh(3) - (40 + 50 * hh(5)) * tau;
        if (y < 40 || x < ZL || x > ZL + 2 * HALF - 3 || (red && i % 2)) continue;
        const l = 1 - u, z = l > 0.5 ? 3 : 2;
        c.fillStyle = l > 0.66 ? LV_FLAME[6] : l > 0.33 ? LV_FLAME[4] : LV_FLAME[2];
        c.fillRect(Math.round(x), Math.round(y), z, z);
      }
      // часы: настоящее время (не tt). Положение — ползунками: 0…100 % свободного хода блока по экрану (у краёв блок касается края)
      const sharp = [];
      if (p.clock && p.clock !== "no") {
        const M = 6, pos = (w, h) => [Math.round(M + lvClamp((p.cx ?? 50) / 100, 0, 1) * (240 - w - 2 * M)), Math.round(M + lvClamp((p.cy ?? 0) / 100, 0, 1) * (240 - h - 2 * M))];
        const sk = CLOCK_SKINS.find((k) => k.id === p.clock);
        if (sk) {
          // скин из источника «Часы»: настройки — те, что сохранены там (Scene кладёт их в p.$pull), без анимаций:
          // свежая память скина (цифры стоят, как после смены), доли секунды — 0 (двоеточие и точки горят)
          const w = Math.round(240 * lvClamp((p.cscale ?? 40) / 100, 0.25, 1)), [x, y] = pos(w, w), cp = { ...lvSkinDefaults(sk, th), ...(p.$pull?.[sk.id] ?? {}) };
          if ("anim" in cp) cp.anim = false;
          if (sk.id === "swarm") cp.wave = "no";
          // фон часов — сам костёр: скин рисуется в OffscreenCanvas, чёрное стекло вырезается (прозрачность = яркость, цвет
          // без чёрной примеси: на огне свечение складывается с фоном, а пустое место прозрачно), вокруг — тёмный ореол для
          // читаемости на оранжевом. Рой чёрного не рисует — у него прозрачность своя. Кадр кэшируется на секунду.
          const keyStr = `${sk.id}|${w}|${th.bg}|${JSON.stringify(cp)}|${Math.floor(st.now / 1000)}`;
          let cv = mem.ck?.key === keyStr ? mem.ck.cv : null;
          if (!cv && typeof OffscreenCanvas !== "undefined") {
            cv = new OffscreenCanvas(w, w);
            const o = cv.getContext("2d", { willReadFrequently: true });
            o.save(); o.scale(w / 240, w / 240); o.textBaseline = "alphabetic";
            sk.draw(o, { ...st, ms: 0 }, cp, th, 240, 240, {});
            o.restore();
            if (sk.id !== "swarm") {
              const im = o.getImageData(0, 0, w, w), d = im.data;
              for (let i = 0; i < d.length; i += 4) {
                const a = Math.max(d[i], d[i + 1], d[i + 2]);
                if (a) { d[i] = Math.min(255, (d[i] * 255) / a); d[i + 1] = Math.min(255, (d[i + 1] * 255) / a); d[i + 2] = Math.min(255, (d[i + 2] * 255) / a); }
                d[i + 3] = a;
              }
              o.putImageData(im, 0, 0);
            }
            mem.ck = { key: keyStr, cv };
          }
          c.save();
          if (cv) {
            c.shadowColor = "rgba(0,0,0,0.95)"; c.shadowBlur = 7;
            c.drawImage(cv, x, y); c.drawImage(cv, x, y); c.drawImage(cv, x, y);
          } else {  // без OffscreenCanvas (тесты): рисуем прямо, не давая скину залить квадрат чёрным
            const raw = c;
            const px = new Proxy(raw, {
              get: (t, k) => (k === "fillRect" ? (X, Y, Wd, Ht) => { if (!(X === 0 && Y === 0 && Wd === 240 && Ht === 240)) t.fillRect(X, Y, Wd, Ht); } : typeof t[k] === "function" ? t[k].bind(t) : t[k]),
              set: (t, k, v) => { t[k] = v; return true; },
            });
            c.translate(x, y); c.scale(w / 240, w / 240);
            sk.draw(px, { ...st, ms: 0 }, cp, th, 240, 240, {});
          }
          c.restore();
          // без sharp: прозрачный блок над живым огнём менялся бы каждый кадр, и страница слала бы его без потерь (~24 КБ/кадр)
        } else {
          // текст с тёмной обводкой — читается и поверх огня
          const size = lvClamp(p.csize || 22, 16, 64), col = lv565(p.ccolor === "fg" ? th.fg : p.ccolor === "white" ? "#ffffff" : "#ffd9a8");
          const txt = `${P2(hour(st.H, p.h24 ?? true))}:${P2(st.M)}${p.csec ? `:${P2(st.S)}` : ""}`;
          lvFont(c, size, 600);
          const px = Math.min(size, Math.floor((size * 220) / Math.max(1, c.measureText(txt).width)));
          lvFont(c, px, 600);
          const tw = c.measureText(txt).width, date = p.cdate ? dateLines(st.d) : null, dpx = Math.max(12, Math.round(px * 0.5));
          let dl = null, dw = 0;
          if (date) {
            lvFont(c, dpx, 600);
            dl = date.find((x) => c.measureText(x).width <= 220) ?? date[date.length - 1]; dw = c.measureText(dl).width;
          }
          const bw = Math.ceil(Math.max(tw, dw)) + 8, bh = Math.ceil(px * 0.85 + (date ? dpx * 1.25 : 0)) + 6, [x, y] = pos(bw, bh), mx = x + bw / 2;
          const ink = (str, xx, yy, color) => { c.lineJoin = "round"; c.lineWidth = 4; c.strokeStyle = "#0a0302"; c.textAlign = "center"; c.strokeText(str, xx, yy); lvText(c, str, xx, yy, color, "center"); c.lineJoin = "miter"; };
          lvFont(c, px, 600); ink(txt, mx, y + 3 + px * 0.85, col);
          if (dl) { lvFont(c, dpx, 600); ink(dl, mx, y + 3 + px * 0.85 + dpx * 1.2, col); }
          sharp.push(b.r(x - 2, y - 2, bw + 4, bh + 4));
        }
      }
      return lvRet(1000 / fps, { until: Infinity, fps, rect: b.r(ZL, 40, 2 * HALF, 200) }, sharp.length ? sharp : null);
    },
  },
  {
    id: "plasma", name: "Плазма",
    params: [
      { key: "hue", type: "select", label: "Цвет разряда", options: [["ion", "ион (бирюза)"], ["neon", "неон (пурпур)"], ["amber", "янтарь"], ["mint", "мятный"]], def: "ion" },
      { key: "arcs", type: "range", label: "Нитей", min: 3, max: 10, def: 6 },
      { key: "speed", type: "range", label: "Скорость, % (100 — как есть)", min: 70, max: 500, step: 10, def: 100 },
      { key: "fps", type: "select", label: "Кадров в секунду", options: [[20, "20"], [30, "30"]], def: 30 },
      { key: "glow", type: "bool", label: "Свечение вокруг шара", def: true },
    ],
    period: () => 1000,
    draw: plDraw,
  },
  {
    id: "pet", name: "Питомец",
    params: [COORDS],
    period: () => 1000,
    draw(c, st, p, th, W, H) {
      // пиксельный зверёк у окна: ночью (23–7) спит и летят «з», днём моргает, смотрит по сторонам и раз в 8 с
      // подпрыгивает; за окном небо по времени суток. Между событиями кадр стоит
      const b = lvEnter(c, W, H), now = st.now, t = now, CELL = 6, h = lvHours(now), red = p.$motion === "reduced";
      const co = parseCoords(p.coords), sun = co ? sunTimes(now, co.lat, co.lon) : null;
      const rise = sun && !sun.polar ? lvHours(sun.rise) : 7, set = sun && !sun.polar ? lvHours(sun.set) : 19;
      const sleep = h >= 23 || h < 7, BODY = sleep ? "#d8a64c" : "#f5be4f", BELLY = "#ffe6ae", CHEEK = "#ff6f91", LINE = "#2a1a10";
      lvFill(c, b, "#17121f");
      c.fillStyle = "#231b2c"; c.fillRect(-b.ox / b.s - 1, 192, b.W / b.s + 2, 60);
      const dusk = Math.abs(h - rise) < 0.7 || Math.abs(h - set) < 0.7, day = h > rise && h < set, SKY = dusk ? "#5b3a6e" : day ? "#3d78b0" : "#0a1030";
      c.fillStyle = "#3e3654"; c.fillRect(134, 22, 92, 80);
      c.fillStyle = SKY; c.fillRect(140, 28, 80, 68);
      if (!day || dusk) { c.fillStyle = "#e8e0c8"; for (let i = 0; i < 6; i++) c.fillRect(146 + ((lvRnd(i) * 68) | 0), 32 + ((lvRnd(i + 3) * 40) | 0), 2, 2); }
      if (day && !dusk) {
        c.fillStyle = "#ffd36b"; lvCircle(c, 198, 48, 10); c.fill();
        const cx = 140 + (Math.floor(t / 400) % 110) - 20;  // облако — пиксель за 0,4 с
        c.save(); c.beginPath(); c.rect(140, 28, 80, 68); c.clip();
        c.fillStyle = "#dce8f4"; c.beginPath(); c.arc(cx, 76, 8, 0, LV_TAU); c.arc(cx + 10, 72, 10, 0, LV_TAU); c.arc(cx + 21, 77, 7, 0, LV_TAU); c.fill(); c.restore();
      } else if (dusk) { c.save(); c.beginPath(); c.rect(140, 28, 80, 68); c.clip(); c.fillStyle = "#ff9e5a"; lvCircle(c, 166, 94, 14); c.fill(); c.restore(); }
      else { c.fillStyle = "#ede6d6"; lvCircle(c, 196, 46, 9); c.fill(); c.fillStyle = SKY; lvCircle(c, 201, 42, 8); c.fill(); }
      c.fillStyle = "#3e3654"; c.fillRect(178, 28, 4, 68); c.fillRect(140, 60, 80, 4);
      c.fillStyle = "#2e2540"; c.fillRect(128, 102, 104, 6);
      const hopK = (t % 8000) / 8000, hopping = !sleep && !red && hopK > 0.92;
      const hop = hopping ? -Math.round((Math.sin(((hopK - 0.92) / 0.08) * Math.PI) * 30) / CELL) * CELL : 0;
      const br = Math.sin(t / (sleep ? 1800 : 1000)) > 0.35 ? 1 : 0, rxe = 8 + (br && !hop ? 1 : 0), rye = 6 + (hop ? 1 : 0) - (sleep ? 1 : 0) - (br && !hop ? 1 : 0) + 1;
      const cx = 90, floorY = 194, cyc = floorY - rye * CELL + hop;
      const inside = (gx, gy) => {
        const x = gx + 0.5, y = gy + 0.5;
        if ((x * x) / (rxe * rxe) + (y * y) / (rye * rye) <= 1) return true;
        if (sleep) return false;  // уши во сне прижаты
        for (const e of [-rxe * 0.55, rxe * 0.55]) { const dx = Math.abs(x - e); if (y < -rye * 0.5 && y > -rye - 2.6 + dx * 1.7 && dx < 2) return true; }
        return false;
      };
      c.fillStyle = "#130e18"; c.beginPath(); c.ellipse(cx, floorY + 2, Math.max(4, (rxe + 1) * CELL - (hop ? 10 : 0)), 6, 0, 0, LV_TAU); c.fill();
      const cell = (gx, gy, col) => { c.fillStyle = col; c.fillRect(cx + gx * CELL, cyc + gy * CELL, CELL, CELL); };
      for (let gy = -rye - 4; gy <= rye; gy++) for (let gx = -rxe - 1; gx <= rxe; gx++) {
        if (!inside(gx, gy)) continue;
        const edge = !inside(gx - 1, gy) || !inside(gx + 1, gy) || !inside(gx, gy - 1) || !inside(gx, gy + 1);
        const bx = (gx + 0.5) / (rxe * 0.6), by = (gy + 0.5 - rye * 0.45) / (rye * 0.5);
        cell(gx, gy, edge ? LINE : bx * bx + by * by <= 1 ? BELLY : BODY);
      }
      const look = sleep ? 0 : [0, 0, 1, 1, 0, -1, 0, 0][Math.floor(t / 1400) % 8], blink = !sleep && !red && t % 3900 < 150;
      for (const ex of [-4, 2]) {
        const gx = ex + look;
        if (sleep || blink) { cell(gx, -1, LINE); cell(gx + 1, -1, LINE); }
        else { cell(gx, -2, LINE); cell(gx, -1, LINE); c.fillStyle = "#ffffff"; c.fillRect(cx + gx * CELL + 1, cyc - 2 * CELL + 1, 2, 2); }
      }
      cell(-6 + look, 0, CHEEK); cell(5 + look, 0, CHEEK);
      if (!sleep) { cell(-1 + look, 1, LINE); cell(look, 1, LINE); }
      if (sleep && !red) for (let i = 0; i < 3; i++) {
        const k = (t / 2400 + i / 3) % 1;
        c.globalAlpha = 1 - k; lvSerif(c, 16 + k * 14); lvText(c, "з", cx + 24 + k * 18 + Math.sin(k * 6) * 5, cyc - 34 - k * 64, "#ede6d6"); c.globalAlpha = 1;
      }
      lvSerif(c, 20); lvText(c, sleep ? "спит" : day ? "смотрит в окно" : "скучает", 14, 230, "#bfb4cf");
      const sharp = [b.r(0, 208, LV, 32)];
      if (sleep && !red) return lvRet(125, { until: Infinity, fps: 8, rect: b.r(100, 20, 90, 150) }, sharp);
      if (hopping) return lvRet(50, { until: now - (t % 8000) + 8000, fps: 20, rect: b.r(30, 100, 130, 106) }, sharp);
      if (sleep) return lvRet(lvToMin(now), null, sharp);
      // следующее событие: моргнуть, перестать моргать, повернуть голову, прыжок, шаг облака
      const ms = [blink ? 150 - (t % 3900) : 3900 - (t % 3900), 1400 - (t % 1400), red ? Infinity : 7360 - (t % 8000) > 0 ? 7360 - (t % 8000) : Infinity, day && !dusk ? 400 - (t % 400) : Infinity, lvToMin(now)];
      return lvRet(Math.max(15, Math.min(...ms)), null, sharp);
    },
  },
  {
    id: "firtree", name: "Ёлка",
    params: [
      { key: "hue", type: "select", label: "Цвет огней", options: [["ice", "лёд (синий)"], ["gold", "золото"], ["green", "изумруд"], ["party", "гирлянда"]], def: "ice" },
      { key: "size", type: "range", label: "Приближение, %", min: 50, max: 250, step: 5, def: 100 },
      { key: "hold", type: "range", label: "Дольше: ёлка − / рой +, с", min: -60, max: 60, step: 2, def: 0 },
      { key: "lights", type: "range", label: "Огней", min: 80, max: 360, step: 10, def: 260 },
      { key: "speed", type: "range", label: "Вращение, %", min: 5, max: 300, step: 5, def: 100 },
      { key: "fps", type: "select", label: "Кадров в секунду (не больше, чем успевает плата)", options: [["auto", "авто (под плату)"], [10, "10"], [15, "15"], [20, "20"], [30, "30"]], def: "auto" },
      { key: "snow", type: "select", label: "Падающий снег", options: [["no", "нет"], ["few", "редкий"], ["many", "густой"],
        ["all", "по всему экрану"], ["heavy", "по всему экрану, густой"], ["storm", "по всему экрану, метель"]], def: "no" },
      { key: "place", type: "select", label: "На широком экране", options: [["wood", "левее, с ёлочками вдали"], ["center", "по центру, без ёлочек"]], def: "wood" },
      { key: "light", type: "select", label: "Свет", options: [["star", "лучи от звезды"], ["aurora", "полярное сияние"], ["dawn", "зарево за лесом"], ["ice", "отражение на льду"], ["shape", "ореол по форме ёлки"],
        ["mix", "каждый раз другой"], ["round", "круг за ёлкой"]], def: "star" },
      { key: "halo", type: "select", label: "Цвет света", options: [["auto", "под цвет огней"], ["blue", "синее"], ["cyan", "бирюзовое"], ["violet", "фиолетовое"], ["pink", "розовое"],
        ["red", "красное"], ["amber", "янтарное"], ["green", "зелёное"], ["theme", "свой цвет"], ["no", "нет"]], def: "auto" },
      { key: "power", type: "range", label: "Яркость света, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "color", type: "color", label: "Свой цвет света", theme: "accent" },
      { key: "floor", type: "select", label: "Пол", options: [["snow", "снежные волны"], ["flat", "ровный"], ["no", "не выделять"]], def: "snow", compat: { edge: "no" } },
      { key: "fpower", type: "range", label: "Яркость пола, %", min: 0, max: 200, step: 10, def: 100 },
    ],
    period: () => 1000,
    draw: ftDraw,
  },
  {
    id: "star", name: "Солнце",
    params: [
      { key: "hue", type: "select", label: "Цвет солнца", options: [["gold", "золото (как в образце)"], ["amber", "янтарь, чёрные пятна"], ["lava", "красный карлик"], ["blue", "голубой гигант"], ["own", "свой цвет"]], def: "gold" },
      { key: "color", type: "color", label: "Свой цвет солнца", theme: "accent" },
      { key: "size", type: "range", label: "Приближение солнца, %", min: 50, max: 250, step: 5, def: 100 },
      { key: "speed", type: "range", label: "Скорость солнца, %", min: 5, max: 300, step: 5, def: 100 },
      { key: "bright", type: "range", label: "Яркость солнца, %", min: 10, max: 200, step: 5, def: 100 },
      { key: "flares", type: "range", label: "Размер вспышек и протуберанцев, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "loops", type: "range", label: "Протуберанцев сразу", min: 0, max: 8, step: 1, def: 4 },
      { key: "big", type: "bool", label: "Большие вспышки", def: true },
      { key: "every", type: "range", label: "Большая вспышка раз в, с", min: 5, max: 60, step: 1, def: 18 },
      { key: "spots", type: "range", label: "Тёмные пятна, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "grain", type: "range", label: "Крупность рисунка, %", min: 50, max: 250, step: 10, def: 100 },
      { key: "spin", type: "range", label: "Вращение солнца, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "tilt", type: "range", label: "Наклон оси, °", min: -60, max: 60, step: 5, def: 15 },
      { key: "rim", type: "range", label: "Белый край диска, %", min: 0, max: 120, step: 10, def: 100 },
      { key: "glow", type: "range", label: "Сияние у края, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "planet", type: "select", label: "Планета перед солнцем", options: [["one", "проходит"], ["moon", "проходит с луной"], ["no", "нет"]], def: "one" },
      { key: "psize", type: "range", label: "Размер планеты, %", min: 50, max: 300, step: 10, def: 100 },
      { key: "pevery", type: "range", label: "Планета проходит раз в, с", min: 30, max: 600, step: 10, def: 90 },
      { key: "pdur", type: "range", label: "Проход планеты длится, с", min: 6, max: 60, step: 2, def: 24 },
      { key: "sky", type: "select", label: "Движение неба", options: [["drift", "плывёт мимо"], ["turn", "вращается вокруг солнца"], ["still", "только мерцает"]], def: "drift" },
      { key: "bgspeed", type: "range", label: "Скорость фона, %", min: 0, max: 300, step: 5, def: 100 },
      { key: "bgbright", type: "range", label: "Яркость фона, %", min: 0, max: 200, step: 5, def: 100 },
      { key: "stars", type: "range", label: "Звёзд", min: 0, max: 400, step: 10, def: 130 },
      { key: "dust", type: "range", label: "Млечный путь, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "meteor", type: "bool", label: "Падающие звёзды", def: true },
      { key: "mevery", type: "range", label: "Падающая звезда раз в, с", min: 10, max: 300, step: 5, def: 45 },
      { key: "mlen", type: "range", label: "След падающей звезды, %", min: 30, max: 200, step: 10, def: 100 },
      { key: "place", type: "select", label: "На широком экране", options: [["center", "солнце по центру"], ["left", "солнце левее"]], def: "center" },
      { key: "area", type: "select", label: "Небо движется", options: [["step", "шагами, солнце плавнее"], ["all", "плавно, но кадров меньше"]], def: "step" },
      { key: "fps", type: "select", label: "Кадров в секунду (не больше, чем успевает плата)", options: [["auto", "авто (под плату)"], [10, "10"], [15, "15"], [20, "20"], [30, "30"]], def: "auto" },
    ],
    period: () => 1000,
    draw(c, st, p, th, W, H, mem) {
      const now = st.now, L = suLayout(W, H, p), tn = Math.min(W, H) >= 320, [X, Y, w, h] = L.rect;
      const fall = suMeteor(W, H, L, p, now), share = p.$share > 0 ? p.$share : 1, erase = !!mem.suFl;
      mem.suFl = !!fall;
      // пока летит звезда, уходит весь экран: частота — сколько успевает плата
      const fps = L.all || (!fall && !erase) ? L.fps : Math.min(L.fps, [15, 10].find((v) => v * suMs(W * H * share) <= 770) || Math.max(2, Math.floor(700 / suMs(W * H * share))));
      const out = (full) => lvRet(1000 / fps, { until: Infinity, fps, rect: full ? [0, 0, W, H] : L.rect, steady: true });
      if (typeof OffscreenCanvas === "undefined") {                            // без холстов (тесты) — простой диск
        c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
        c.fillStyle = suStops(p)[4][1]; lvCircle(c, L.cx, L.cy, L.R); c.fill();
        return out(L.all);
      }
      // небо: свой холст, перерисовывается на шаге tick; между шагами меняется только рамка солнца
      const bs = Math.max(0, (p.bgspeed ?? 100) / 100), step = L.all ? now : Math.floor(now / L.tick) * L.tick, skyKey = [bs ? step : 0, bs, p.bgbright, p.stars, p.dust, p.sky, L.cx, L.cy, L.R, W, H].join();
      if (mem.suW !== W || mem.suH !== H) { mem.suW = W; mem.suH = H; mem.suBg = new OffscreenCanvas(W, H); mem.suKey = null; }
      const moved = mem.suKey !== skyKey;
      if (moved) { mem.suKey = skyKey; suSky(mem.suBg.getContext("2d"), W, H, L, p, (step / 1000) * bs, tn, mem); }
      // солнце
      const geo = [X, Y, w, h, L.cx, L.cy, L.R, p.tilt].join(), lut = [p.hue, p.color, p.bright, tn].join();
      if (mem.suGk !== geo) {
        mem.suGk = geo; mem.suG = suGeo(L, (-(p.tilt ?? 15) * Math.PI) / 180);
        mem.suCv = new OffscreenCanvas(w, h); mem.suCx = mem.suCv.getContext("2d"); mem.suIm = mem.suCx.createImageData(w, h);
      }
      if (mem.suLk !== lut) { mem.suLk = lut; mem.suT = suTables(p, tn); }
      suSun(mem.suIm, L, mem.suG, mem.suT, p, now);
      mem.suCx.putImageData(mem.suIm, 0, 0);
      c.save();
      c.drawImage(mem.suBg, 0, 0);
      if (fall) suFall(c, L, fall, p, tn);
      c.globalCompositeOperation = "lighter";                                  // звёзды просвечивают сквозь плазму, диск их закрывает
      c.drawImage(mem.suCv, X, Y);
      c.restore();
      suPlanet(c, L, p, now, tn);
      return out(L.all || moved || !!fall || erase);
    },
  },
  {
    id: "lampsnow", name: "Фонарь: снегопад",
    params: [
      { key: "bright", type: "range", label: "Яркость фонаря, %", min: 0, max: 200, step: 5, def: 100 },
      { key: "hue", type: "select", label: "Цвет фонаря", options: [["warm", "тёплая лампа"], ["sodium", "натриевая, оранжевая"], ["white", "белая"], ["mercury", "ртутная, холодная"], ["own", "свой цвет"]], def: "warm" },
      { key: "color", type: "color", label: "Свой цвет фонаря", theme: "accent" },
      { key: "speed", type: "range", label: "Скорость снега, %", min: 5, max: 300, step: 5, def: 100 },
      { key: "events", type: "range", label: "Скорость событий, % (0 — нет)", min: 0, max: 400, step: 10, def: 100 },
      { key: "kind", type: "select", label: "Вид фонаря", options: [["cap", "плафон под колпаком"], ["old", "старинный"], ["arc", "колокол на дуге"]], def: "cap" },
      { key: "size", type: "range", label: "Приближение, %", min: 50, max: 250, step: 5, def: 100 },
      { key: "place", type: "select", label: "На широком экране", options: [["right", "фонарь справа"], ["left", "фонарь слева"], ["center", "фонарь по центру"]], def: "right" },
      { key: "amount", type: "range", label: "Количество снега, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "flake", type: "range", label: "Размер снежинок, %", min: 40, max: 300, step: 10, def: 100 },
      { key: "streak", type: "range", label: "Длина штриха снежинки, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "far", type: "range", label: "Яркость снега вдали, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "cold", type: "select", label: "Цвет ночи и снега вдали", options: [["blue", "холодный синий"], ["white", "бело-серый"], ["violet", "сиреневый"], ["lamp", "под цвет фонаря"]], def: "blue" },
      { key: "bokeh", type: "range", label: "Размытые ближние хлопья, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "wind", type: "range", label: "Ветер: влево − / вправо +, %", min: -150, max: 150, step: 5, def: -35 },
      { key: "swirl", type: "range", label: "Завихрения, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "eGust", type: "bool", label: "Порывы ветра", def: true },
      { key: "gust", type: "range", label: "Сила порывов, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "eSquall", type: "bool", label: "Белая мгла", def: true },
      { key: "eLull", type: "bool", label: "Затишье с крупными хлопьями", def: true },
      { key: "eBlink", type: "bool", label: "Моргание фонаря", def: true },
      { key: "eDrop", type: "bool", label: "Снег падает с колпака", def: true },
      { key: "cap", type: "range", label: "Шапка снега на фонаре, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "haze", type: "range", label: "Светлый воздух у лампы, % (IPS)", min: 0, max: 300, step: 10, def: 100 },
      { key: "floor", type: "select", label: "Земля", options: [["drift", "сугробы"], ["flat", "ровный снег"], ["no", "не выделять"]], def: "drift" },
      { key: "fpower", type: "range", label: "Яркость земли, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "tone", type: "select", label: "Свет на земле (большой экран)", options: [["soft", "плавно, мелким узором"], ["flat", "плоскими ступенями"]], def: "soft" },
      { key: "bank", type: "range", label: "Высота сугроба, %", min: 30, max: 200, step: 10, def: 100 },
      { key: "area", type: "select", label: "Где идёт снег", options: [["all", "по всему экрану"], ["lamp", "только у фонаря"]], def: "all" },
      { key: "fps", type: "select", label: "Кадров в секунду (не больше, чем успевает плата)", options: [["auto", "авто (под плату)"], [10, "10"], [15, "15"], [20, "20"], [30, "30"]], def: "auto" },
    ],
    period: () => 1000,
    draw: laDraw,
  },
  {
    id: "lampyard", name: "Фонарь: окраина",
    params: [
      { key: "bright", type: "range", label: "Яркость фонаря, %", min: 0, max: 200, step: 5, def: 100 },
      { key: "hue", type: "select", label: "Цвет фонаря", options: [["warm", "тёплая лампа"], ["sodium", "натриевая, оранжевая"], ["white", "белая"], ["cold", "ртутная, холодная"], ["own", "свой цвет"]], def: "warm" },
      { key: "color", type: "color", label: "Свой цвет фонаря", theme: "accent" },
      { key: "speed", type: "range", label: "Скорость снега, %", min: 5, max: 300, step: 5, def: 100 },
      { key: "events", type: "range", label: "Скорость событий, %", min: 0, max: 400, step: 10, def: 100 },
      { key: "size", type: "range", label: "Приближение, %", min: 50, max: 250, step: 5, def: 100 },
      { key: "place", type: "select", label: "На широком экране", options: [["wide", "панорама"], ["close", "ближе к фонарю"]], def: "wide" },
      { key: "area", type: "select", label: "Где идёт снег", options: [["all", "по всему экрану"], ["lamp", "только у фонаря"]], def: "all" },
      { key: "snow", type: "range", label: "Количество снега, %", min: 0, max: 250, step: 10, def: 100 },
      { key: "flake", type: "range", label: "Размер хлопьев, %", min: 50, max: 250, step: 10, def: 100 },
      { key: "streak", type: "range", label: "Длина штриха снежинки, %", min: 20, max: 200, step: 10, def: 100 },
      { key: "snowdark", type: "range", label: "Яркость снега вдали от лампы, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "bokeh", type: "select", label: "Размытые ближние хлопья", options: [["no", "нет"], ["few", "немного"], ["many", "много"]], def: "no" },
      { key: "wind", type: "range", label: "Сила ветра, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "gusts", type: "bool", label: "Порывы ветра", def: true },
      { key: "sway", type: "range", label: "Качание лампы, %", min: 0, max: 150, step: 10, def: 100 },
      { key: "creep", type: "range", label: "Позёмка в порыв, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "blink", type: "select", label: "Моргание фонаря", options: [["all", "моргает и гаснет"], ["soft", "только моргает"], ["no", "нет"]], def: "all" },
      { key: "shed", type: "bool", label: "Снег осыпается с ели", def: true },
      { key: "pane", type: "select", label: "Свет в окне", options: [["auto", "зажигается и гаснет"], ["on", "горит"], ["off", "не горит"]], def: "auto" },
      { key: "glow", type: "range", label: "Сияние вокруг лампы, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "spot", type: "range", label: "Яркость света на земле, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "tone", type: "select", label: "Свет на земле (большой экран)", options: [["soft", "плавно, мелким узором"], ["flat", "плоскими ступенями"]], def: "soft" },
      { key: "shadow", type: "range", label: "Плотность теней, %", min: 0, max: 100, step: 10, def: 100 },
      { key: "ground", type: "range", label: "Яркость земли в темноте, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "sky", type: "range", label: "Яркость ночного неба, %", min: 0, max: 100, step: 10, def: 50 },
      { key: "spruce", type: "select", label: "Ели", options: [["wood", "несколько"], ["one", "одна"], ["no", "нет"]], def: "wood" },
      { key: "fence", type: "bool", label: "Забор", def: true },
      { key: "house", type: "bool", label: "Дом", def: true },
      { key: "wires", type: "bool", label: "Провода", def: true },
      { key: "trail", type: "bool", label: "Тропинка со следами", def: true },
      { key: "caps", type: "bool", label: "Снег на ветках, крыше и колпаке", def: true },
      { key: "fps", type: "select", label: "Кадров в секунду", options: [["auto", "авто (под плату)"], [10, "10"], [15, "15"], [20, "20"], [30, "30"]], def: "auto" },
    ],
    period: () => 1000,
    draw: lbDraw,
  },
  {
    id: "lampfield", name: "Фонарь: один в поле",
    params: [
      { key: "bright", type: "range", label: "Яркость фонаря, %", min: 0, max: 200, step: 5, def: 100 },
      { key: "hue", type: "select", label: "Цвет фонаря", options: [["warm", "тёплая лампа"], ["sodium", "натриевая, оранжевая"], ["white", "белая"], ["mercury", "ртутная, холодная"], ["own", "свой цвет"]], def: "warm" },
      { key: "color", type: "color", label: "Свой цвет фонаря", theme: "accent" },
      { key: "speed", type: "range", label: "Скорость снега, %", min: 5, max: 300, step: 5, def: 100 },
      { key: "events", type: "range", label: "Скорость событий, % (0 — без событий)", min: 0, max: 400, step: 10, def: 100 },
      { key: "size", type: "range", label: "Приближение, %", min: 50, max: 250, step: 5, def: 100 },
      { key: "place", type: "select", label: "Где стоит фонарь", options: [["auto", "авто (под экран)"], ["left", "слева"], ["right", "справа"], ["center", "по центру"]], def: "auto" },
      { key: "tall", type: "range", label: "Высота фонаря, %", min: 60, max: 130, step: 5, def: 100 },
      { key: "cone", type: "range", label: "Ширина луча, %", min: 40, max: 200, step: 5, def: 100 },
      { key: "haze", type: "range", label: "Свет в воздухе, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "spill", type: "range", label: "Свет вокруг луча, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "amount", type: "range", label: "Количество снега, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "beam", type: "range", label: "Снега в луче, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "flake", type: "range", label: "Размер хлопьев, %", min: 50, max: 300, step: 10, def: 100 },
      { key: "trail", type: "range", label: "Длина штриха снега, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "cool", type: "range", label: "Яркость снега вдали от лампы, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "blur", type: "range", label: "Размытые ближние хлопья, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "area", type: "select", label: "Где идёт снег", options: [["all", "по всему экрану"], ["lamp", "только у фонаря"]], def: "all" },
      { key: "wind", type: "range", label: "Постоянный ветер, %", min: 0, max: 300, step: 10, def: 100 },
      { key: "gusts", type: "bool", label: "Порывы ветра и позёмка", def: true },
      { key: "gust", type: "range", label: "Сила порывов, %", min: 20, max: 250, step: 10, def: 100 },
      { key: "blink", type: "bool", label: "Моргание фонаря", def: true },
      { key: "big", type: "bool", label: "Крупные хлопья время от времени", def: true },
      { key: "slide", type: "bool", label: "Снег срывается с колпака", def: true },
      { key: "animal", type: "select", label: "Кто пробегает", options: [["both", "лиса и заяц"], ["fox", "только лиса"], ["hare", "только заяц"], ["no", "никто"]], def: "both" },
      { key: "tracks", type: "range", label: "Следы заметает за, с", min: 5, max: 120, step: 5, def: 45 },
      { key: "far", type: "bool", label: "Огонёк за лесом", def: true },
      { key: "ground", type: "range", label: "Яркость земли без фонаря, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "tone", type: "select", label: "Свет на земле (большой экран)", options: [["soft", "плавно, мелким узором"], ["flat", "плоскими ступенями"]], def: "soft" },
      { key: "relief", type: "range", label: "Сугробы, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "sky", type: "range", label: "Яркость неба и леса, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "cap", type: "range", label: "Снега на колпаке, %", min: 0, max: 200, step: 10, def: 100 },
      { key: "bench", type: "bool", label: "Скамейка", def: true },
      { key: "fps", type: "select", label: "Кадров в секунду", options: [["auto", "авто (под плату)"], [10, "10"], [15, "15"], [20, "20"], [30, "30"]], def: "auto" },
    ],
    period: () => 1000,
    draw: lcDraw,
  },
];

// ---------- переходы между сценами ----------
// TRANSITIONS: {id, name, dur (мс), fps, draw(c, from, to, k, W, H)} — from и to: холсты W×H (canvas или
// OffscreenCanvas) со старой и новой сценой, k — 0..1. На k = 1 картинка — ровно to. Переход — короткое движение на
// весь экран: рантайм шлёт его как motion {kind: "transition"}, а последний кадр — key. Дешевле всех — «Плиточная
// волна»: идёт ровно по сетке передачи 16×16 и меняет за кадр только фронт волны.

const LV_AMBER = "#ffb000";
const LV_BAYER8 = [0, 32, 8, 40, 2, 34, 10, 42, 48, 16, 56, 24, 50, 18, 58, 26, 12, 44, 4, 36, 14, 46, 6, 38, 60, 28, 52, 20, 62, 30, 54, 22,
  3, 35, 11, 43, 1, 33, 9, 41, 51, 19, 59, 27, 49, 17, 57, 25, 15, 47, 7, 39, 13, 45, 5, 37, 63, 31, 55, 23, 61, 29, 53, 21].map((v) => (v + 0.5) / 64);
/** Пиксели холста (RGBA) или null, если их не прочитать. */
function lvPixels(cv, W, H) {
  try { return cv.getContext?.("2d", { willReadFrequently: true })?.getImageData(0, 0, W, H)?.data ?? null; } catch { return null; }
}
const lvDust = new WeakMap();  // пылинки старой сцены: снимок цвета на начало перехода

export const TRANSITIONS = [
  {
    id: "tiles", name: "Плиточная волна", dur: 800, fps: 30,
    draw(c, from, to, k, W, H) {
      // плитки 16×16 раскрываются диагональной волной из угла; за кадр меняется только фронт волны
      c.drawImage(k >= 1 ? to : from, 0, 0);
      if (k <= 0 || k >= 1) return;
      const cols = Math.ceil(W / 16), rows = Math.ceil(H / 16);
      for (let ty = 0; ty < rows; ty++) for (let tx = 0; tx < cols; tx++) {
        const dl = ((tx / cols + ty / rows) / 2) * 0.62 + lvRnd(tx * 31 + ty) * 0.1, q = lvClamp((k - dl) / 0.26);
        if (q <= 0) continue;
        const s = q >= 1 ? 16 : Math.max(2, Math.round((lvOut3(q) * 16) / 2) * 2), o = (16 - s) / 2, x = tx * 16 + o, y = ty * 16 + o;
        const w = Math.min(s, W - x), h = Math.min(s, H - y);
        if (w > 0 && h > 0) c.drawImage(to, x, y, w, h, x, y, w, h);
        if (q < 1) { c.globalAlpha = 1 - q; c.strokeStyle = LV_AMBER; c.lineWidth = 1; c.strokeRect(x + 0.5, y + 0.5, s - 1, s - 1); c.globalAlpha = 1; }
      }
    },
  },
  {
    id: "blinds", name: "Жалюзи", dur: 900, fps: 30,
    draw(c, from, to, k, W, H) {
      // 10 ламелей переворачиваются волной сверху вниз; на ребре — тень
      if (k <= 0 || k >= 1) { c.drawImage(k >= 1 ? to : from, 0, 0); return; }
      c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
      const N = 10, SH = H / N;
      for (let i = 0; i < N; i++) {
        const q = lvClamp((k - (i / N) * 0.5) / 0.5), a = lvInOut(q) * Math.PI, cs = Math.cos(a);
        const src = cs >= 0 ? from : to, hh = Math.max(1, Math.abs(cs) * SH), y = i * SH + (SH - hh) / 2;
        c.drawImage(src, 0, i * SH, W, SH, 0, y, W, hh);
        c.globalAlpha = Math.sin(a) * 0.65; c.fillStyle = "#000000"; c.fillRect(0, y, W, hh); c.globalAlpha = 1;
        if (q > 0 && q < 1) { c.fillStyle = "#5a6270"; c.fillRect(0, Math.round(y), W, 1); }
      }
    },
  },
  {
    id: "bayer", name: "Растворение по Байеру", dur: 1000, fps: 30,
    draw(c, from, to, k, W, H) {
      // пиксели сменяются по матрице Байера 8×8 (зерно 2 px) — родное для дизера RGB565; только что сменившиеся
      // вспыхивают янтарём. Без доступа к пикселям — смена на середине
      if (k <= 0 || k >= 1) { c.drawImage(k >= 1 ? to : from, 0, 0); return; }
      const A = lvPixels(from, W, H), B = lvPixels(to, W, H), out = A && B && c.createImageData?.(W, H);
      if (!out) { c.drawImage(k < 0.5 ? from : to, 0, 0); return; }
      const O = out.data, kk = k * 1.08;
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const th = LV_BAYER8[((y >> 1) & 7) * 8 + ((x >> 1) & 7)], i = (y * W + x) * 4;
        if (th < kk - 0.04) { O[i] = B[i]; O[i + 1] = B[i + 1]; O[i + 2] = B[i + 2]; }
        else if (th < kk) { O[i] = (B[i] + 255) >> 1; O[i + 1] = (B[i + 1] + 176) >> 1; O[i + 2] = B[i + 2] >> 1; }
        else { O[i] = A[i]; O[i + 1] = A[i + 1]; O[i + 2] = A[i + 2]; }
        O[i + 3] = 255;
      }
      c.putImageData(out, 0, 0);
    },
  },
  {
    id: "cube", name: "Куб", dur: 900, fps: 30,
    draw(c, from, to, k, W, H) {
      // сцены — грани куба: поворот на 90° с перспективой и затенением дальней грани
      if (k <= 0 || k >= 1) { c.drawImage(k >= 1 ? to : from, 0, 0); return; }
      c.fillStyle = "#000000"; c.fillRect(0, 0, W, H);
      const a = (lvInOut(k) * Math.PI) / 2, s = W / 2, D = W * 1.6, N = 60, cs = Math.cos(a), sn = Math.sin(a);
      const proj = (x, z) => { const X = x * cs + z * sn, Z = -x * sn + z * cs, sc = D / (Z + s + D); return [W / 2 + X * sc, sc]; };
      const face = (img, pt, light) => {
        for (let j = 0; j < N; j++) {
          const [x0, s0] = pt(j / N), [x1, s1] = pt((j + 1) / N);
          if (x1 <= x0) continue;
          const hh = H * (s0 + s1) / 2;
          c.drawImage(img, (j / N) * W, 0, W / N, H, x0, H / 2 - hh / 2, x1 - x0 + 0.6, hh);
          if (light < 1) { c.globalAlpha = (1 - light) * 0.75; c.fillStyle = "#000000"; c.fillRect(x0, H / 2 - hh / 2, x1 - x0 + 0.6, hh); c.globalAlpha = 1; }
        }
      };
      face(from, (u) => proj(-s + 2 * s * u, -s), cs);
      face(to, (u) => proj(s, -s + 2 * s * u), sn);
    },
  },
  {
    id: "dust", name: "Пиксельная пыль", dur: 1300, fps: 30,
    draw(c, from, to, k, W, H) {
      // старая сцена рассыпается на пылинки 4×4, ветер уносит их вправо и вверх, открывая новую
      if (k <= 0 || k >= 1) { c.drawImage(k >= 1 ? to : from, 0, 0); return; }
      const BS = 4, NX = Math.ceil(W / BS), NY = Math.ceil(H / BS);
      let m = lvDust.get(from);
      if (!m || k < m.k || m.W !== W || m.H !== H) {  // новый переход — снимок цвета старой сцены
        const d = lvPixels(from, W, H), pp = [];
        for (let y = 0; y < NY; y++) for (let x = 0; x < NX; x++) {
          const i = ((Math.min(H - 1, y * BS + 2) * W) + Math.min(W - 1, x * BS + 2)) * 4;
          pp.push({ x: x * BS, y: y * BS, c: d ? `rgb(${d[i]},${d[i + 1]},${d[i + 2]})` : "#808080", dl: (x / NX) * 0.5 + lvRnd(x * 7 + y * 131) * 0.18, r: lvRnd(x * 3 + y * 17) });
        }
        m = { pp, W, H, k };
        lvDust.set(from, m);
      }
      m.k = k;
      c.drawImage(to, 0, 0);
      c.save(); c.beginPath();
      for (const q of m.pp) if (k <= q.dl) c.rect(q.x, q.y, BS, BS);
      c.clip(); c.drawImage(from, 0, 0); c.restore();
      for (const q of m.pp) {
        const f = (k - q.dl) / 0.45;
        if (f <= 0 || f >= 1) continue;
        const e = f * f, sz = BS * (1 - f * 0.7);
        c.globalAlpha = 1 - f; c.fillStyle = q.c;
        c.fillRect(q.x + e * W * 0.9 + Math.sin(f * 6 + q.r * 9) * 10, q.y - e * (40 + q.r * 80) + Math.cos(f * 5 + q.r * 7) * 6, sz, sz);
      }
      c.globalAlpha = 1;
    },
  },
];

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
  sensors: (now) => ({ ...clockPart(now), mode: "ok", age: 0, time: now, cpu: 37, ram: 62, gpu: 58, cpuTemp: 67, gpuTemp: 58, netDown: 4.2, netUp: 0.4,
    hist: { cpu: Array.from({ length: 240 }, (_, i) => 36 + 20 * Math.sin(i / 17) + 7 * Math.sin(i / 5)),
      sec: Array.from({ length: 240 }, (_, i) => 55 + 18 * Math.sin(i / 23 + 1)), net: Array.from({ length: 240 }, (_, i) => 3 + 2.5 * Math.sin(i / 9) ** 2) } }),
};

// ---------- источники ----------
// later — источник появится позже (карточка во вкладке «Источник» неактивна). state(now, data) — состояние для скинов:
// data — то, что страница передала в Scene.feed (у часов данных нет). sample(now) — образец для миниатюр скинов.
// live — данные приходят от start_web.py (/api/events): странице нужен EventSource; feeds — какие ленты событий просить
// (по умолчанию [id]). overlay — не экран, а вид и правила
// уведомлений поверх других источников («Динамические уведомления»): на плату сам не выходит.

export const SOURCES = [
  { id: "clock", name: "Часы", skins: CLOCK_SKINS, state: (now) => clockPart(now) },
  { id: "notify", name: "Уведомления", skins: NOTIFY_SKINS, state: notifyState, sample: SAMPLES.notify, live: true },
  { id: POPUP_ID, name: "Динамические уведомления", skins: POPUP_SKINS, overlay: true },
  { id: "sensors", name: "Сенсоры ПК", skins: SENSOR_SKINS, state: sensorsState, sample: SAMPLES.sensors, live: true },
  { id: "media", name: "Сейчас играет", skins: MEDIA_SKINS, state: mediaState, sample: SAMPLES.media, live: true },
  { id: "ambient", name: "Заставки", skins: AMBIENT_SKINS, state: (now) => clockPart(now) },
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
const OVERLAY_DEF = { ...Object.fromEntries(POPUP_RULES.map((d) => [d.key, d.def])), style: "shade", theme: "", bg: "scene", demo: "real" };
export const OVERLAY_KEY = "espd.scene.overlay";
// было до «Динамических уведомлений» (bottom, top) и до крупных скинов (мелкие полосы и карточки не читались на 1,3"):
// прежний скин -> ближайший новый
const LEGACY_STYLE = { bottom: "strip", top: "strip", toast: "strip", pill: "strip", ringtoast: "strip", chat: "pager",
  frame: "shade", island: "shade", group: "shade" };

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

/** Старый вид «полоса сверху/снизу» -> скин «Половина» (id strip) с параметром pos. force — перезаписать (импорт файла). */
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
    // Кадр последней отрисовки для Presenter: {next, motion, sharp, key} (normFrame) — скин ∪ уведомление поверх
    this.frame = null;
    // Сколько движения позволено: "full" | "reduced" | "off" — скин видит его как p.$motion (деградация Presenter)
    this.motionLevel = "full";
    this.share = 1;  // доля пикселей экрана в кадре на плату («Разрешение кадра»): скины выбирают по ней частоту «авто»
    this._popK = null;  // доля выезда уведомления на прошлом кадре (null — не было): оседание при встал/ушёл
  }

  /** Последний кадр — движение (страница шлёт его тиками fps). */
  get anim() { return !!this.frame?.motion; }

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

  /** Нарисовать уведомление v; вернуть ответ его скина (как у draw скинов сцен: число, объект Frame или ничего). */
  _drawPop(c, W, H, v, o, skin = this.popSkin) {
    c.save();
    c.textBaseline = "alphabetic";
    c.textAlign = "left";
    const ret = skin.draw(c, v, this.params(skin, POPUP_ID), this.popTheme, W, H);
    c.restore();
    return ret;
  }

  /** Кадр уведомления поверх: ответ его скина + выезд (v.k < 1) — движение «transition» до следующего кадра выезда. */
  _popFrame(ret, v, o, now, W, H) {
    const f = normFrame(ret, now, this.pops.next(now, o), W, H);
    if (v.k < 1 && !f.motion) f.motion = { until: now + Math.max(f.next, ANIM_MS) + 1, fps: MOTION_FPS, rect: null, kind: "transition" };
    return f;
  }

  /** Края показа уведомления — ключевые кадры: встало на место (или появилось без выезда) и ушло. Тогда его область
   *  сразу уходит без потерь (оседание), а не ждёт досылки после JPEG. */
  _popEdge(f, v) {
    const k = v ? v.k : null, was = this._popK;
    this._popK = k;
    if ((k !== null && k >= 1 && !(was !== null && was >= 1)) || (k === null && was !== null)) f.key = true;
    return f;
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
   *  или рабочий стол и уведомления по кругу (demo — неподвижный образец).
   *  Для страницы (Presenter) кадр сцены на плате описан подробнее в this.frame: {next, motion, sharp, key} —
   *  ответ скина (normFrame), слитый с выездом уведомления поверх (mergeFrames). */
  draw(c, W, H, now = Date.now(), skin = this.skin, mem = this.mem, demo = false) {
    if (this.source.overlay) return this._popPreview(c, W, H, now, skin, demo);
    const o = this.overlay, live = !demo && skin === this.skin, v = live ? this.popping(now, o) : null;
    let f;
    if (popCovers(v, this.popSkin)) f = normFrame(undefined, now, 60000, W, H);  // под уведомлением на весь экран сцену не рисуем
    else f = this._paint(c, W, H, now, this.source, skin, this.params(skin), mem, demo);
    if (v) f = mergeFrames(f, this._popFrame(this._drawPop(c, W, H, v, o), v, o, now, W, H));
    if (live) this.frame = this._popEdge(f, v);
    return f.next;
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
    if (!popCovers(v, skin)) {
      if (o.bg === "screen") { c.save(); drawDesk(c, W, H); c.restore(); }
      else {
        const src = SOURCES.find((x) => x.id === this.sceneSource), sk = src.skins.find((k) => k.id === this.skinIds[src.id]);
        this._paint(c, W, H, now, src, sk, this.params(sk, src.id), this.bgMem, true);
      }
    }
    if (v) this._drawPop(c, W, H, v, o, skin);
    const next = 1000 - (now % 1000) + 15;  // фон — часы: раз в секунду
    const ms = still ? next : Math.max(15, Math.min(next, tl.wake, tl.pops.next(now, o) ?? Infinity));
    // превью на плату не уходит, но кадр — по тому же контракту: выезд — движение
    if (!still) this.frame = { next: ms, motion: v && v.k < 1 ? { until: now + ms + 1, fps: MOTION_FPS, rect: null, kind: "transition" } : null, sharp: [], key: false };
    return ms;
  }

  /** Фон темы и скин; вернуть кадр normFrame (срок — из ответа draw и period скина). */
  _paint(c, W, H, now, src, skin, p, mem, demo) {
    const th = this.theme;
    const st = demo && src.sample ? src.sample(now) : src.state(now, this.data[src.id]);
    p.$motion = demo ? "full" : this.motionLevel;
    p.$share = demo ? 1 : this.share;
    if (skin.pull) {  // скин рисует чужие скины (камин — часы): их сохранённые настройки — из своего источника
      const from = SOURCES.find((x) => x.id === skin.pull.src);
      p.$pull = Object.fromEntries(skin.pull.skins.map((id) => [id, this.params(from.skins.find((k) => k.id === id), from.id)]));
    }
    c.save();
    c.fillStyle = th.bg;
    c.fillRect(0, 0, W, H);
    c.textBaseline = "alphabetic";
    const ret = skin.draw(c, st, p, th, W, H, mem);
    c.restore();
    const per = skin.period?.(p, st) ?? 1000;
    return normFrame(ret, now, per - (now % per) + 15, W, H);  // покой: чуть позже границы секунды или минуты
  }
}

// ---------- контракт кадра скина ----------
// skin.draw(c, st, p, th, W, H, mem) может вернуть:
//   undefined (или 0) — покой: перерисовать на границе period(p, st);
//   число N — перерисовать через N мс (но не позже границы period); N < ANIM_MS — движение «до следующего кадра»
//     (как Scene.anim в main: кадры подряд, fps ≤ MOTION_FPS);
//   объект Frame — { next?: мс, motion?: { until: мс эпохи, fps?: 30, rect?: [x, y, w, h] | null,
//     kind?: "anim" | "transition", steady?: boolean }, sharp?: [[x, y, w, h], …], key?: boolean }:
//     motion — анимация до until (Infinity — петля); rect — где движется (по возможности рамка за весь переход);
//     steady — большой неподвижный фон вокруг: под нагрузкой снижать только fps (STEADY_LADDER), иначе фон мигает;
//     sharp — мелкий текст: при изменении всегда без потерь; key — финальный кадр: оседание сразу.
// Прямоугольники можно и объектами {x, y, w, h}. normFrame приводит всё к одному виду; Scene.draw сливает его
// с выездом уведомления (mergeFrames) и кладёт в Scene.frame — его читает Presenter.

/** Срок раньше стольких мс в ответе-числе — движение (Scene.anim): кадры тиками fps, промежуточные — JPEG. */
export const ANIM_MS = 100;
/** fps движения, если скин не назвал свой. */
export const MOTION_FPS = 30;

/** Прямоугольник [x, y, w, h] или {x, y, w, h} -> {x, y, w, h} в целых пикселях (наружу), обрезанный экраном W×H;
 *  null — пустой или не прямоугольник. */
export function toRect(r, W = Infinity, H = Infinity) {
  if (!r || typeof r !== "object") return null;
  const [x, y, w, h] = Array.isArray(r) ? r : [r.x, r.y, r.w, r.h];
  if (![x, y, w, h].every(Number.isFinite)) return null;
  const x0 = Math.max(0, Math.floor(x)), y0 = Math.max(0, Math.floor(y));
  const x1 = Math.min(W, Math.ceil(x + w)), y1 = Math.min(H, Math.ceil(y + h));
  return x1 > x0 && y1 > y0 ? { x: x0, y: y0, w: x1 - x0, h: y1 - y0 } : null;
}

/** Ответ skin.draw (undefined | число | объект) -> Frame {next, motion, sharp, key}. idle — срок покоя (мс,
 *  по period скина), now — момент отрисовки (мс эпохи). next — через сколько мс перерисовать (в движении — шаг fps,
 *  для совместимости со старыми вызывающими), motion — null или {until, fps, rect, kind}. */
export function normFrame(ret, now, idle, W = Infinity, H = Infinity) {
  const f = { next: Math.max(1, Math.ceil(idle)), motion: null, sharp: [], key: false };
  if (typeof ret === "number") {
    if (!(ret > 0) || !Number.isFinite(ret)) return f;
    f.next = Math.max(1, Math.ceil(Math.min(ret, idle)));
    // число < ANIM_MS — «следующий кадр скоро»: движение до следующей отрисовки (она сама скажет, длится ли оно)
    if (ret < ANIM_MS) f.motion = { until: now + Math.max(ret, ANIM_MS) + 1, fps: Math.min(MOTION_FPS, Math.round(1000 / ret)), rect: null, kind: "anim" };
    return f;
  }
  if (!ret || typeof ret !== "object") return f;
  if (ret.next > 0 && Number.isFinite(ret.next)) f.next = Math.max(1, Math.ceil(Math.min(ret.next, idle)));
  const m = ret.motion;
  if (m && typeof m === "object" && +m.until > now) {
    const fps = Math.max(1, Math.min(60, Number.isFinite(+m.fps) && +m.fps > 0 ? +m.fps : MOTION_FPS));
    f.motion = { until: +m.until, fps, rect: toRect(m.rect, W, H), kind: m.kind === "transition" ? "transition" : "anim" };
    if (m.steady) f.motion.steady = true;
    f.next = Math.min(f.next, Math.ceil(1000 / fps));
  }
  if (Array.isArray(ret.sharp)) f.sharp = ret.sharp.map((r) => toRect(r, W, H)).filter(Boolean);
  f.key = !!ret.key;
  return f;
}

/** Два кадра в один (скин и уведомление поверх): срок — ближний; движение — до позднего until, fps — больший,
 *  рамка — общая (null у одного — неизвестно где, null и у суммы); sharp — оба; key — у любого. */
export function mergeFrames(a, b) {
  if (!a) return b;
  if (!b) return a;
  let motion = a.motion ?? b.motion;
  if (a.motion && b.motion) {
    const ra = a.motion.rect, rb = b.motion.rect;
    motion = { until: Math.max(a.motion.until, b.motion.until), fps: Math.max(a.motion.fps, b.motion.fps),
      rect: ra && rb ? unionRect(ra, rb) : null,
      kind: a.motion.kind === "transition" || b.motion.kind === "transition" ? "transition" : "anim" };
    if (a.motion.steady || b.motion.steady) motion.steady = true;
  }
  return { next: Math.min(a.next, b.next), motion, sharp: [...a.sharp, ...b.sharp], key: a.key || b.key };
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

// Значения канала, точные в RGB565: (l << 3) | (l >> 2) для R и B, (l << 2) | (l >> 4) для G. Их rgb565 не дизерит:
// ровная заливка таким цветом уходит без «зерна».
const EXACT5 = new Int8Array(256).fill(-1), EXACT6 = new Int8Array(256).fill(-1);
for (let l = 0; l < 32; l++) EXACT5[(l << 3) | (l >> 2)] = l;
for (let l = 0; l < 64; l++) EXACT6[(l << 2) | (l >> 4)] = l;
// Ближайший уровень 5 бит для значения 8 бит (как exact565) — RAW565 у платы 555
const LV5 = Uint8Array.from({ length: 256 }, (_, v) => Math.round((v * 31) / 255));

/** Область r кадра RGBA (ширина W) в RGB565 big-endian — ESPD_ENC_RAW565.
 *  dither (по умолчанию) — дизеринг шумом с синим спектром по абсолютным x, y кадра (стыки кусков и областей совпадают):
 *  плавный градиент не рассыпается на полосы RGB565 (R, B — 32 уровня, G — 64), а даёт мелкое зерно. Значения, точные
 *  в RGB565 (0, 255 и другие уровни сетки, EXACT5/EXACT6), не дизерятся. Уровень = floor(v·n/255 + порог): плата получает
 *  ровно его, ничего не отбрасывая. Плата 555 (setBoard555) — без дизера, ближайший уровень 5 бит во всех каналах. */
export function rgb565(px, W, r, dither = true) {
  const out = new Uint8Array(r.w * r.h * 2);
  let o = 0;
  if (board555) {  // плата 555: ближайший уровень 5 бит у всех каналов, G в 6 бит — повтором старшего, без дизера
    for (let y = r.y; y < r.y + r.h; y++)
      for (let i = (y * W + r.x) * 4, e = i + r.w * 4; i < e; i += 4) {
        const g5 = LV5[px[i + 1]], v = (LV5[px[i]] << 11) | (((g5 << 1) | (g5 >> 4)) << 5) | LV5[px[i + 2]];
        out[o++] = v >> 8;
        out[o++] = v & 0xff;
      }
    return out;
  }
  for (let y = r.y; y < r.y + r.h; y++) {
    const rr = (y & 31) << 5, rg = ((y + 7) & 31) << 5, rb = ((y + 19) & 31) << 5;
    for (let i = (y * W + r.x) * 4, e = i + r.w * 4, x = r.x; i < e; i += 4, x++) {
      let v;
      if (dither) {
        const R = px[i], G = px[i + 1], B = px[i + 2], lr = EXACT5[R], lg = EXACT6[G], lb = EXACT5[B];
        v = ((lr >= 0 ? lr : ((R * 31 + DITHER_T[rr | (x & 31)]) / 255) | 0) << 11) |
          ((lg >= 0 ? lg : ((G * 63 + DITHER_T[rg | ((x + 13) & 31)]) / 255) | 0) << 5) |
          (lb >= 0 ? lb : ((B * 31 + DITHER_T[rb | ((x + 23) & 31)]) / 255) | 0);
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

/** Забыть область r в dst (RGBA ширины W): нули с альфой 0 не совпадут ни с одним пикселем сцены — при следующем
 *  сравнении область уйдёт снова. */
export function forgetRect(dst, W, r) {
  for (let y = r.y; y < r.y + r.h; y++) dst.fill(0, (y * W + r.x) * 4, (y * W + r.x + r.w) * 4);
}

// ---------- прямоугольники и плитки ----------

export const rectArea = (r) => (r ? r.w * r.h : 0);
export const overlaps = (a, b) => !!a && !!b && a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h;

/** Общая рамка двух прямоугольников (null — нет ни одного). */
export function unionRect(a, b) {
  if (!a) return b ?? null;
  if (!b) return a;
  const x = Math.min(a.x, b.x), y = Math.min(a.y, b.y);
  return { x, y, w: Math.max(a.x + a.w, b.x + b.w) - x, h: Math.max(a.y + a.h, b.y + b.h) - y };
}

/** Рамка r, расширенная наружу до сетки a px и обрезанная экраном W×H. */
export function alignRect(r, W, H, a = 16) {
  const x0 = Math.max(0, Math.floor(r.x / a) * a), y0 = Math.max(0, Math.floor(r.y / a) * a);
  const x1 = Math.min(W, Math.ceil((r.x + r.w) / a) * a), y1 = Math.min(H, Math.ceil((r.y + r.h) / a) * a);
  return { x: x0, y: y0, w: Math.max(0, x1 - x0), h: Math.max(0, y1 - y0) };
}

/** Карта изменившихся плиток tile×tile: cur против prev (RGBA ширины W); prev = null — изменилось всё.
 *  {map (1 — плитка изменилась), cols, rows, count, tile, W, H}. */
export function dirtyTiles(cur, prev, W, H, tile = 16) {
  const cols = Math.ceil(W / tile), rows = Math.ceil(H / tile), map = new Uint8Array(cols * rows);
  let count = 0;
  if (!prev) { map.fill(1); count = map.length; }
  else {
    const a = new Uint32Array(cur.buffer, cur.byteOffset, W * H), b = new Uint32Array(prev.buffer, prev.byteOffset, W * H);
    for (let ty = 0; ty < rows; ty++) for (let tx = 0; tx < cols; tx++) {
      const x0 = tx * tile, x1 = Math.min(W, x0 + tile), y1 = Math.min(H, (ty + 1) * tile);
      scan: for (let y = ty * tile; y < y1; y++) for (let i = y * W + x0, e = y * W + x1; i < e; i++) {
        if (a[i] !== b[i]) { map[ty * cols + tx] = 1; count++; break scan; }
      }
    }
  }
  return { map, cols, rows, count, tile, W, H };
}

/** Рамка изменившихся плиток (по сетке плиток) без тех, что целиком внутри skip (прямоугольники sharp); null — нет. */
export function tilesBox(d, skip = []) {
  const t = d.tile;
  let x0 = Infinity, y0 = Infinity, x1 = -1, y1 = -1;
  for (let ty = 0; ty < d.rows; ty++) for (let tx = 0; tx < d.cols; tx++) {
    if (!d.map[ty * d.cols + tx]) continue;
    const px = tx * t, py = ty * t, ex = Math.min(d.W, px + t), ey = Math.min(d.H, py + t);
    if (skip.some((r) => px >= r.x && py >= r.y && ex <= r.x + r.w && ey <= r.y + r.h)) continue;
    x0 = Math.min(x0, tx); y0 = Math.min(y0, ty); x1 = Math.max(x1, tx); y1 = Math.max(y1, ty);
  }
  return x1 < 0 ? null : { x: x0 * t, y: y0 * t, w: Math.min(d.W, (x1 + 1) * t) - x0 * t, h: Math.min(d.H, (y1 + 1) * t) - y0 * t };
}

/** Есть ли среди плиток, которых касается r, изменившиеся. */
export function tilesTouch(d, r) {
  const t = d.tile, tx1 = Math.min(d.cols, Math.ceil((r.x + r.w) / t)), ty1 = Math.min(d.rows, Math.ceil((r.y + r.h) / t));
  for (let ty = Math.max(0, Math.floor(r.y / t)); ty < ty1; ty++) for (let tx = Math.max(0, Math.floor(r.x / t)); tx < tx1; tx++) {
    if (d.map[ty * d.cols + tx]) return true;
  }
  return false;
}

/** RGBA w×h -> вдвое меньше (среднее 2×2): кадр с FRAME.flags = 1, плата растянет обратно. */
export function halfRgba(rgba, w, h) {
  const hw = w >> 1, hh = h >> 1, out = new Uint8ClampedArray(hw * hh * 4);
  for (let y = 0; y < hh; y++) for (let x = 0; x < hw; x++) {
    const i = (2 * y * w + 2 * x) * 4, j = i + w * 4, o = (y * hw + x) * 4;
    for (let c = 0; c < 4; c++) out[o + c] = (rgba[i + c] + rgba[i + 4 + c] + rgba[j + c] + rgba[j + 4 + c] + 2) >> 2;
  }
  return { rgba: out, w: hw, h: hh };
}

/** Сторона кадра n при растяжении платой s (FRAME.flags): 1, 2 — в 2^s раз, 3 — в 1.5 — как espd.scaledSrc. */
const srcSide = (n, s) => (s === 3 ? Math.floor((n * 2) / 3) : n >> s);

/** RGBA w×h в кадр для растяжения s. При s = 3 — выборка: кадр уже на сетке (scaleGrid), пары пикселей плата делает тройками. */
export function downRgba(rgba, w, h, s) {
  if (!s) return { rgba, w, h };
  if (s !== 3) { const a = halfRgba(rgba, w, h); return s === 2 ? halfRgba(a.rgba, a.w, a.h) : a; }
  const sw = srcSide(w, 3), sh = srcSide(h, 3), src = new Uint32Array(rgba.buffer, rgba.byteOffset, w * h), out = new Uint32Array(sw * sh);
  for (let y = 0; y < sh; y++) for (let x = 0, o = y * sw, i = Math.ceil(y * 1.5) * w; x < sw; x++) out[o + x] = src[i + Math.ceil(x * 1.5)];
  return { rgba: new Uint8ClampedArray(out.buffer), w: sw, h: sh };
}

/** Привести кадр px (RGBA W×H, на месте) к разрешению s: средний цвет — повтором пикселей, как растянет плата. После
 *  этого любая область выглядит одинаково, ушла она уменьшенной или в полном размере (RAW565, рамка при ×1.5). */
export function scaleGrid(px, W, H, s) {
  if (!s) return px;
  const a = new Uint32Array(px.buffer, px.byteOffset, W * H);
  if (s !== 3) {
    const n = 1 << s, d = downRgba(px, W, H, s), b = new Uint32Array(d.rgba.buffer);
    for (let y = 0; y < d.h * n; y++) for (let x = 0; x < d.w * n; x++) a[y * W + x] = b[(y >> s) * d.w + (x >> s)];
    return px;
  }
  // тройка пикселей — пара: первый = 2/3 первого + 1/3 среднего, второй — зеркально; на экране первый занимает два места
  const line = (o, step, n) => {
    for (let k = 0; k < n; k += 3, o += 3 * step) {
      const p1 = k + 1 < n ? o + step : o, p2 = k + 2 < n ? o + 2 * step : p1;
      for (let c = 0; c < 3; c++) {
        const m = px[p1 + c], u = (2 * px[o + c] + m) / 3, v = (m + 2 * px[p2 + c]) / 3;
        if (p2 !== p1) px[p2 + c] = v;
        px[o + c] = px[p1 + c] = u;
      }
    }
  };
  for (let y = 0; y < H; y++) line(y * W * 4, 4, W);
  for (let x = 0; x < W; x++) line(x * 4, W * 4, H);
  return px;
}

// ---------- Presenter: как кадры сцены уходят на плату ----------
// Режим выбирается на каждый кадр по Scene.frame ({next, motion, sharp, key}):
//   покой     — motion нет: изменившиеся области (dirtyRects ≤ 6): до RAW_SPLIT — без потерь, крупнее — JPEG
//               качества пользователя; ушедшее JPEG через JPEG_QUIET мс досылается без потерь (до FIX_BYTES за виток);
//   движение  — motion есть: ОДНА рамка (изменившиеся плитки ∪ motion.rect, по сетке 16) — JPEG q движения или без
//               потерь, если по модели стоимости это не дороже; изменившиеся sharp — всегда без потерь; досылка —
//               только вне рамки и не больше RAW_ANIM за тик. Темп — тик fps (страница); окно занято — тик пропущен;
//   видео     — изменилось больше VIDEO_SHARE плиток или рамка больше VIDEO_BOX экрана: весь кадр одной частью
//               (на нижних ступенях деградации JPEG вполовину, FRAME.flags = 1);
//   оседание  — key или движение кончилось: изменившееся и всё, что на плате JPEG, сразу без потерь (до RAW_SETTLE),
//               чтобы картинка стала точной за ~0,1 с, а не после досылки через 0,5–1,5 с.
// «Без потерь» — RAW565.
// Конвейер: части идут в окне min(2, rx_buffers) (io.send ждёт место), ACK разбирается потом. expected — что будет на
// экране платы, когда дойдёт отправленное (с ним сравнивается следующий кадр), confirmed — что точно на экране (ACK OK),
// lossy — время отправки JPEG по плиткам (0 — точные пиксели). DROPPED, потеря, ошибка приёма — откат
// expected ← confirmed: следующий кадр сам отправит область снова, со свежим содержимым; DECODE_ERROR — то же через REDO_SLOW.

export const ENC_RAW565 = 0, ENC_JPEG = 1;  // как в espd.js (ESPD_ENC_*)
const ACK_OK = 0, ACK_DECODE_ERROR = 1;                     // как в espd.js (ESPD_ACK_*)

export const RAW_MAX = 12 * 1024;     // один FRAME RAW565 — до стольких байт (и не больше max_payload)
export const RAW_SPLIT = 32 * 1024;   // покой: область до стольких байт уходит без потерь, крупнее — JPEG + досылка
export const RAW_SETTLE = 48 * 1024;  // оседание: без потерь до стольких байт (USB ~0,6 МБ/с — ≈ 80 мс, оценка)
export const RAW_ANIM = 4 * 1024;     // движение: досылка вне рамки — не больше стольких байт за тик
export const FIX_BYTES = 48 * 1024;   // покой: досылка за один виток
export const JPEG_QUIET = 500;        // ушедшее JPEG досылается после стольких мс без изменений
export const REDO_SLOW = 300;         // DECODE_ERROR (кадр плате не по силам) — повтор не раньше
export const VIDEO_SHARE = 0.5, VIDEO_BOX = 0.7;

/** Классы fps движения: скин просит fps, страница округляет вниз до класса. */
export const FPS_CLASSES = [60, 30, 20, 15, 10];
export const fpsClass = (f) => (f >= FPS_CLASSES.at(-1) ? FPS_CLASSES.find((c) => c <= f) : Math.max(1, f));

/** Ступени деградации движения: сначала fps, потом q, потом полуразрешение (видео), в конце — урезать само движение
 *  (скин видит p.$motion = "reduced"). Задержка не растёт: лишние тики пропускаются, а не копятся. */
export const LADDER = [
  { fps: 60, q: 80, half: false, level: "full" },
  { fps: 30, q: 80, half: false, level: "full" },
  { fps: 20, q: 80, half: false, level: "full" },
  { fps: 15, q: 80, half: false, level: "full" },
  { fps: 15, q: 70, half: false, level: "full" },
  { fps: 15, q: 70, half: true, level: "full" },
  { fps: 15, q: 70, half: true, level: "reduced" },
];
/** То же для motion.steady: только fps. Смена качества, разрешения или состава сцены видна на неподвижном фоне как
 *  мигание, поэтому их не трогаем. */
export const STEADY_LADDER = [60, 30, 20, 15, 10].map((fps) => ({ fps, q: 80, half: false, level: "full" }));
export const UP_WAIT = 3, UP_WAIT_MAX = 120;  // с: запас перед ступенью вверх; после каждой неудачной пробы — втрое дольше

/** Модель стоимости части кадра — оценка до замера на плате (research/redesign-240, отчёт 02, §2.5): плата —
 *  fixedMs + px · usPx[enc] мкс (декод + SPI), канал — байты / bytesPerMs. План из частей в окне 2 стоит
 *  max(Σ плата, Σ канал). usPx уточняется по ACK.decode_us, байт на пиксель JPEG — по закодированным кадрам. */
export class CostModel {
  constructor(o = {}) {
    this.fixedMs = 1.5;
    this.usPx = { [ENC_RAW565]: 0.4, [ENC_JPEG]: 0.85 };
    this.bytesPerMs = o.bytesPerMs ?? 600;  // USB ~0,6 МБ/с (оценка)
    this.jpegBpp = 0.2;                     // UI-сцена при q80 — 0,1–0,25 Б/px (бенчмарк)
  }
  devMs(enc, px) { return this.fixedMs + px * (this.usPx[enc] ?? 0.85) / 1000; }
  linkMs(bytes) { return (bytes + 32) / this.bytesPerMs; }
  /** parts: [{enc, px, bytes}] */
  cost(parts) {
    let d = 0, l = 0;
    for (const p of parts) { d += this.devMs(p.enc, p.px); l += this.linkMs(p.bytes); }
    return Math.max(d, l);
  }
  observeJpeg(bytes, px) { if (px >= 1024) this.jpegBpp = 0.8 * this.jpegBpp + 0.2 * (bytes / px); }
  observeDecode(enc, px, us) {
    if (!(px >= 4096 && us > 0) || !(enc in this.usPx)) return;
    const v = Math.max(0.05, ((us / 1000 - this.fixedMs) * 1000) / px);
    this.usPx[enc] = 0.9 * this.usPx[enc] + 0.1 * v;
  }
}

const mkPart = (r, enc, payload, scale = 0, w = r.w, h = r.h) => ({ r, enc, payload, w, h, scale, bytes: payload.length });
const bytesOf = (parts) => parts.reduce((s, p) => s + p.bytes, 0);
const newPresStats = () => ({ modes: { idle: 0, motion: 0, video: 0, settle: 0 }, parts: { [ENC_RAW565]: 0, [ENC_JPEG]: 0 },
  bytes: 0, motionBytes: 0, motionFrames: 0, fix: 0, ok: 0, lost: 0, settleMs: [] });

export class Presenter {
  /** io — связь со страницей:
   *   send(part) → Promise<{fid, ack: Promise<статус ACK | null>} | null> — дождаться места в окне и отправить FRAME;
   *     part = {r: {x, y, w, h} на экране, enc, payload, w, h (размер payload), scale (FRAME.flags)};
   *     null — слать нельзя (стоп, нет связи, поворот): кадр прерывается;
   *   jpeg(rgba, w, h, q, scale) → Promise<Uint8Array>; scale — кадр уменьшен (FRAME.flags);
   *   maxPayload?() — max_payload платы; wake?() — разбудить цикл (откат: отправить снова). */
  constructor(W, H, io, cost = new CostModel()) {
    this.io = io;
    this.cost = cost;
    this.gen = 0;
    this.step = 0;  // ступень LADDER
    this._scale = 0;      // «Разрешение кадра» прошлого кадра
    this.steady = false;  // ступени — STEADY_LADDER (motion.steady последнего кадра движения)
    this._want = 0;
    this._fresh();
    this._meta = new Map();  // fid -> {enc, n}: модель платы по ACK.decode_us
    this.stats = newPresStats();
    this.resize(W, H);
  }

  resize(W, H) { this.W = W; this.H = H; this.reset(); }

  /** Что на экране платы — неизвестно (переподключение, поворот, был захват): следующий кадр уйдёт целиком. */
  reset() {
    this.gen++;
    this.expected = this.confirmed = this.lossy = null;
    this.redo = [];
    this.wasMotion = false;
    this._settle = null;
  }

  get rungs() { return this.steady ? STEADY_LADDER : LADDER; }
  get ladder() { return this.rungs[this.step]; }

  /** Забыть историю деградации: счётчики и отсрочку пробы вверх. */
  _fresh() { this._bad = this._good = 0; this._upWait = UP_WAIT; this._sinceUp = Infinity; }

  /** Сцена сменила вид движения — другая лестница: та же частота, история — с нуля. */
  _setSteady(on) {
    if (on === this.steady) return;
    const { fps } = this.ladder;
    this.steady = on;
    const i = this.rungs.findIndex((s) => s.fps <= fps);
    this.step = i >= 0 ? i : this.rungs.findLastIndex((s) => !s.half);
    this._want = 0;
    this._fresh();
  }

  /** fps тика для движения m: класс того, что просит скин, но не выше ступени деградации. */
  fpsFor(m) { return Math.min(fpsClass(m?.fps ?? MOTION_FPS), this.ladder.fps); }

  takeStats() { const s = this.stats; this.stats = newPresStats(); return s; }

  /** ACK части fid пришёл со временем декода (link.takeAcks) — уточнить модель платы. */
  observeAck(fid, decodeUs, status = ACK_OK) {
    const m = this._meta.get(fid);
    if (m && status === ACK_OK) this.cost.observeDecode(m.enc, m.n, decodeUs);
  }

  /** Раз в секунду: тиков движения ticks за motionMs мс при желаемых want fps, загрузка (0..1, плата или окно) load.
   *  Не успеваем 2 с подряд — ступень вниз; UP_WAIT с с запасом — вверх. Проба вверх сорвалась сразу — следующая втрое
   *  позже, иначе на границе возможностей платы картинка менялась бы каждые несколько секунд. Возвращает ступень.
   *  steady: судим только по fps (частоту выбрал человек — занятость платы сама по себе не повод её снижать),
   *  а сменили fps — начинаем сверху. */
  adapt({ motionMs = 0, ticks = 0, want = MOTION_FPS, load = 0 } = {}) {
    if (motionMs < 700) return this.step;
    if (this.steady && want !== this._want) {
      const first = !this._want;
      this._want = want;
      if (!first) { this.step = 0; this._fresh(); return this.step; }  // эта секунда — ещё со старой частотой
    }
    this._sinceUp++;
    if (Number.isFinite(this._sinceUp) && this._sinceUp > UP_WAIT_MAX) this._upWait = UP_WAIT;  // на новой ступени держимся давно
    const target = this.fpsFor({ fps: want }), fps = (ticks * 1000) / motionMs;
    if (this.steady ? fps < 0.93 * target : fps < 0.9 * target || load > 0.9) {
      this._good = 0;
      if (++this._bad >= 2) {
        this._bad = 0;
        if (this._sinceUp <= 8) this._upWait = Math.min(UP_WAIT_MAX, this._upWait * 3);
        this._sinceUp = Infinity;
        this._move(1, fpsClass(want));
      }
    } else if (this.step > 0 && load < this._room(fpsClass(want))) {
      this._bad = 0;
      if (++this._good >= this._upWait) { this._good = 0; this._sinceUp = 0; this._move(-1, fpsClass(want)); }
    } else this._bad = this._good = 0;
    return this.step;
  }

  /** Загрузка, ниже которой есть смысл пробовать ступень вверх. Меняется только fps — нагрузка растёт во столько же раз:
   *  после шага должно остаться не больше 0,85. Остальное заранее не посчитать — половина. */
  _room(want) {
    const a = this.ladder, b = this.rungs[this._next(-1, want)];
    if (a.q !== b.q || a.half !== b.half || a.level !== b.level) return 0.5;
    return 0.85 * Math.min(a.fps, want) / Math.min(b.fps, want);
  }

  /** На ступень вверх или вниз, пропуская ступени, которые для fps want ничего не меняют. */
  _move(dir, want) { this.step = this._next(dir, want); }
  _next(dir, want) {
    const eff = (s) => `${Math.min(s.fps, want)}/${s.q}/${s.half}/${s.level}`, L = this.rungs, cur = eff(L[this.step]);
    let i = this.step;
    while (i + dir >= 0 && i + dir < L.length) { i += dir; if (eff(L[i]) !== cur) break; }
    return i;
  }

  _maxPayload() { return Math.max(1024, this.io.maxPayload?.() ?? 24 * 1024); }
  _rawPx() { return Math.floor(Math.min(RAW_MAX, this._maxPayload()) / 2); }

  /** Область r без потерь: RAW565 кусками до RAW_MAX. */
  _lossless(px, r) {
    return rawParts(r, this._rawPx()).map((p) => mkPart(p, ENC_RAW565, rgb565(px, this.W, p)));
  }

  /** Область r в JPEG качества q (scale — растяжение платой, FRAME.flags); не влез в max_payload — пополам по высоте.
   *  ×1.5 плата растягивает только целым кадром: не влез — ниже качество, в крайнем случае — частями в полном размере. */
  async _jpeg(px, r, q, scale = 0) {
    const { rgba, w, h } = downRgba(cropRgba(px, this.W, r), r.w, r.h, scale);
    const data = await this.io.jpeg(rgba, w, h, q, scale);
    this.cost.observeJpeg(data.length, w * h);
    if (scale === 3 && data.length > this._maxPayload()) return q > 40 ? this._jpeg(px, r, Math.max(40, q - 12), 3) : this._jpeg(px, r, q, 0);
    const a = 16 << scale;
    if (data.length <= this._maxPayload() || r.h <= a) return [mkPart(r, ENC_JPEG, data, scale, w, h)];
    const h1 = Math.max(a, Math.round(r.h / (2 * a)) * a);
    return [...await this._jpeg(px, { ...r, h: h1 }, q, scale), ...await this._jpeg(px, { x: r.x, y: r.y + h1, w: r.w, h: r.h - h1 }, q, scale)];
  }

  /** Движущаяся область r: без потерь, если по модели это дороже JPEG не больше чем на четверть (или укладывается
   *  в четверть тика), иначе JPEG q (scale — растяжение платой). */
  async _moving(px, r, q, scale, jpegOnly, periodMs) {
    if (!jpegOnly) {
      const n = r.w * r.h, c = this.cost;
      const llCost = c.cost([{ enc: ENC_RAW565, px: n, bytes: n * 2 }]);
      const jCost = c.cost([{ enc: ENC_JPEG, px: scale ? n / 2 : n, bytes: srcSide(r.w, scale) * srcSide(r.h, scale) * c.jpegBpp }]);
      if (llCost <= Math.max(1.25 * jCost, 0.25 * periodMs)) return this._lossless(px, r);
    }
    return this._jpeg(px, r, q, scale);
  }

  async _out(parts, px, ctx) {
    for (const p of parts) if (!(await this._send(p, px, ctx))) return false;
    return true;
  }

  async _send(p, px, ctx) {
    const gen = this.gen, res = await this.io.send(p);
    if (!res || gen !== this.gen) return false;
    copyRect(this.expected, px, this.W, p.r);
    markTiles(this.lossy, this.W, p.r, p.enc === ENC_JPEG ? Date.now() : 0);
    const st = this.stats, info = { r: p.r, px, gen, settle: ctx.settle ? this._settle : null };
    st.parts[p.enc] = (st.parts[p.enc] ?? 0) + 1;
    st.bytes += p.bytes;
    ctx.bytes += p.bytes; ctx.parts++;
    this._meta.set(res.fid, { enc: p.enc, n: p.w * p.h });
    if (this._meta.size > 64) this._meta.delete(this._meta.keys().next().value);
    info.settle?.wait.add(res.fid);
    res.ack.then((s) => this._ack(res.fid, info, s));
    return true;
  }

  _ack(fid, info, s) {
    if (info.gen !== this.gen) return;  // экран с тех пор сброшен
    const st = this.stats;
    if (s === ACK_OK) {
      st.ok++;
      copyRect(this.confirmed, info.px, this.W, info.r);
      const se = info.settle;
      if (se && se.wait.delete(fid) && !se.wait.size && se.sent) this._settled(se);
      return;
    }
    st.lost++;
    if (info.settle && info.settle === this._settle) this._settle = null;  // оседание не удалось: время не считаем
    if (s === ACK_DECODE_ERROR) this.redo.push({ r: info.r, at: Date.now() + REDO_SLOW });
    else copyRect(this.expected, this.confirmed, this.W, info.r);
    this.io.wake?.();
  }

  _settled(se) {
    if (se !== this._settle) return;
    this.stats.settleMs.push(Date.now() - se.t0);
    this._settle = null;
  }

  /** Досылка без потерь плиток, ушедших JPEG не позже until, кроме касающихся avoid; не больше budget байт. */
  async _fix(px, until, budget, avoid, ctx) {
    for (const r of lossyRects(this.lossy, this.W, this.H, until, this._rawPx())) {
      if (avoid && overlaps(r, avoid)) continue;
      const parts = this._lossless(px, r), b = bytesOf(parts);
      if (b > budget) break;
      if (!(await this._out(parts, px, ctx))) return false;
      budget -= b;
      this.stats.fix++;
    }
    return true;
  }

  /** Отправить кадр px (RGBA W×H) с описанием fr (Scene.frame). o: {jpegOnly — всё JPEG, без досылки и оседания
   *  («Сцены как видео»), q — качество JPEG покоя (пользователя), periodMs — шаг тика движения, scale — «Разрешение
   *  кадра» (FRAME.flags 0–3): движение идёт уменьшенным; px уже приведён к этой сетке (scaleGrid)}.
   *  Возвращает {ok, mode, bytes, parts, box, wake}: wake — через сколько мс снова (досылка, повтор; Infinity — незачем). */
  async push(px, fr, o = {}) {
    const { W, H } = this, now = Date.now();
    if (!this.expected) {
      this.expected = new Uint8ClampedArray(W * H * 4);  // нули с альфой 0: не совпадут ни с чем — уйдёт весь экран
      this.confirmed = new Uint8ClampedArray(W * H * 4);
      this.lossy = new Float64Array(Math.ceil(W / 16) * Math.ceil(H / 16));
    }
    this.redo = this.redo.filter((x) => { if (x.at > now) return true; copyRect(this.expected, this.confirmed, W, x.r); return false; });
    const m = fr?.motion ?? null;
    if (m) this._setSteady(!!m.steady);
    const sc = o.scale ?? 0;
    if (sc !== this._scale) { this._scale = sc; this.step = 0; this._fresh(); }  // другой вес кадра — частоту подбираем заново
    const jpegOnly = !!o.jpegOnly, q = o.q ?? 92, lad = this.ladder;
    const settle = !jpegOnly && (!!fr?.key || (this.wasMotion && !m));
    this.wasMotion = !!m;
    const d = dirtyTiles(px, this.expected, W, H);
    const ctx = { bytes: 0, parts: 0, settle: false };
    let mode = m ? "motion" : "idle", box = null, ok = true;

    if (settle) {
      mode = "settle";
      ctx.settle = true;
      const se = (this._settle = { t0: now, wait: new Set(), sent: false });
      let budget = RAW_SETTLE;
      if (d.count) for (const r of dirtyRects(px, this.expected, W, H)) {
        const ll = this._lossless(px, r), b = bytesOf(ll);
        const parts = b <= budget ? ll : await this._jpeg(px, r, q);
        if (b <= budget) budget -= b;
        if (!(ok = await this._out(parts, px, ctx))) break;
      }
      if (ok) ok = await this._fix(px, Infinity, budget, null, ctx);
      se.sent = true;
      if (!ok || !ctx.parts) { if (this._settle === se) this._settle = null; }
      else if (!se.wait.size) this._settled(se);
    } else if (m && d.count) {
      const sharp = jpegOnly ? [] : (fr.sharp ?? []).map((r) => alignRect(r, W, H)).filter((r) => r.w && r.h && tilesTouch(d, r));
      const moved = tilesBox(d, sharp);
      box = moved && alignRect(unionRect(moved, m.rect), W, H);
      const periodMs = o.periodMs ?? 1000 / this.fpsFor(m), qm = Math.min(lad.q, q);
      // steady: рамка меньше экрана — только она, сколько бы плиток в ней ни менялось: фон вокруг остаётся точным
      if ((!m.steady && d.count > VIDEO_SHARE * d.cols * d.rows) || rectArea(box) > VIDEO_BOX * W * H) {
        mode = "video";
        box = { x: 0, y: 0, w: W, h: H };
        ok = await this._out(await this._moving(px, box, qm, sc || (lad.half ? 1 : 0), jpegOnly, periodMs), px, ctx);
      } else if (box) {
        let s = sc;
        if (s === 3) {  // ×1.5 — только целый кадр: выгоден, если рамка больше него в пикселях, иначе рамка в полном размере
          if (rectArea(box) > srcSide(W, 3) * srcSide(H, 3)) box = { x: 0, y: 0, w: W, h: H }; else s = 0;
        } else if (s) box = alignRect(box, W, H, 16 << s);  // целые блоки JPEG в уменьшенном кадре
        ok = await this._out(await this._moving(px, box, qm, s, jpegOnly, periodMs), px, ctx);
      }
      // мелкий текст — без потерь, после рамки: если они пересеклись, на экране останется чёткий
      for (const r of sharp) if (ok) ok = await this._out(this._lossless(px, r), px, ctx);
      if (ok && !jpegOnly && mode !== "video") ok = await this._fix(px, now - JPEG_QUIET, RAW_ANIM, box, ctx);
      if (ctx.parts) { this.stats.motionBytes += ctx.bytes; this.stats.motionFrames++; }
    } else {
      if (d.count) for (const r of dirtyRects(px, this.expected, W, H)) {
        let parts = null;
        if (!jpegOnly && r.w * r.h * 2 <= RAW_SPLIT) parts = this._lossless(px, r);
        parts ??= await this._jpeg(px, r, q);
        if (!(ok = await this._out(parts, px, ctx))) break;
      }
      if (ok && !jpegOnly) ok = await this._fix(px, now - JPEG_QUIET, m ? RAW_ANIM : FIX_BYTES, m?.rect ?? null, ctx);
    }
    if (ctx.parts || mode === "motion") this.stats.modes[mode]++;

    let fixAt = Infinity, redoAt = Infinity;
    if (!jpegOnly) for (const t of this.lossy) if (t && t < fixAt) fixAt = t;
    for (const x of this.redo) redoAt = Math.min(redoAt, x.at);
    const wake = Math.min(fixAt + JPEG_QUIET, redoAt) - Date.now();
    return { ok, mode, bytes: ctx.bytes, parts: ctx.parts, box, wake: Math.max(0, wake) };
  }
}
