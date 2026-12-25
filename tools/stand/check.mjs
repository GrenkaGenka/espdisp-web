// Проверка черновика сцены без браузера: запреты, схема, контракт движения, границы экрана, кегли, бюджет движения.
//   node tools/stand/check.mjs ПУТЬ/черновик.js [--json]
// Код выхода 1 — есть нарушения. Нагрузку на плату по настоящим кадрам считает стенд (stand.measure()).
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { BOARDS, DRAFT_SOURCES, HOOK, LIMITS, motionBudget, wrapDraft } from "./limits.js";

const file = process.argv[2], asJson = process.argv.includes("--json");
if (!file) { console.error("node tools/stand/check.mjs ПУТЬ/черновик.js [--json]"); process.exit(2); }
const code = fs.readFileSync(file, "utf8"), name = path.basename(file);
const errors = new Map(), warns = new Map(), info = {};
/** Одинаковые нарушения — одной строкой: первое место и сколько раз. */
const add = (to, rule, where) => { const x = to.get(rule); if (x) x.n++; else to.set(rule, { where, n: 1 }); };
const bad = (rule, where = "") => add(errors, rule, where), warn = (rule, where = "") => add(warns, rule, where);

function finish() {
  const list = (m) => [...m].map(([rule, x]) => ({ rule, where: x.where, count: x.n }));
  const out = { draft: name, ok: !errors.size, errors: list(errors), warnings: list(warns), ...info };
  if (asJson) console.log(JSON.stringify(out, null, 2));
  else {
    for (const e of out.errors) console.log(`✗ ${e.rule}${e.where ? ` — ${e.where}` : ""}${e.count > 1 ? ` (всего ${e.count})` : ""}`);
    for (const e of out.warnings) console.log(`! ${e.rule}${e.where ? ` — ${e.where}` : ""}${e.count > 1 ? ` (всего ${e.count})` : ""}`);
    for (const m of info.motion ?? []) console.log(`  ${m.board} · ${m.scene}: рамка до ${m.maxPx} px, плата до ${Math.round(m.load * 100)} %, в среднем движется ${(m.share * 100).toFixed(1)} % экрана`);
    console.log(out.ok ? `OK: ${name}, отрисовок ${info.drawn}` : `Нарушений: ${out.errors.length}`);
  }
  process.exit(out.ok ? 0 : 1);
}

// ---------- запреты в тексте ----------
const bare = code.replace(/\/\*[\s\S]*?\*\//g, (s) => s.replace(/[^\n]/g, " ")).replace(/(^|[^:"'`])\/\/.*$/gm, "$1");
const BANNED = [
  [/Math\.random/, "Math.random — картинка обязана повторяться: hash01 или lvRnd"],
  [/Date\.now|new Date\(\s*\)|performance\.now/, "свои часы — время только из st.now"],
  [/\b(fetch|XMLHttpRequest|WebSocket|EventSource|importScripts)\b|\bimport\b/, "сеть и import — черновик самодостаточен"],
  [/\b(setTimeout|setInterval|requestAnimationFrame)\b/, "таймеры — темп задаёт ответ draw"],
  [/\b(document|window|localStorage|globalThis)\b/, "DOM и глобальные объекты"],
  [/\bexport\b/, "export — черновик отдаёт сцену через const DRAFT"],
  [/\.filter\s*=/, "ctx.filter — медленно и не проверяется"],
];
bare.split("\n").forEach((line, i) => { for (const [re, why] of BANNED) if (re.test(line)) bad(`Запрещено: ${why}`, `${name}:${i + 1}`); });

// ---------- загрузка: черновик внутри настоящего scenes.js ----------
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "espdisp-check-"));
let sc, D;
try {
  const mod = path.join(tmp, "scenes.mjs");
  fs.writeFileSync(mod, fs.readFileSync(path.join(root, "web/scenes.js"), "utf8") + HOOK);
  sc = await import(pathToFileURL(mod).href);
  D = sc.__draft(wrapDraft(code, name));
} catch (e) {
  bad("Черновик не загрузился", String(e?.stack ?? e).split("\n").slice(0, 2).join(" "));
  info.drawn = 0;
} finally { fs.rmSync(tmp, { recursive: true, force: true }); }
if (!D) finish();

// ---------- схема ----------
if (!DRAFT_SOURCES.includes(D.source)) bad(`source — ${DRAFT_SOURCES.join(" или ")}`, String(D.source));
if (!/^[a-z][a-z0-9]{1,15}$/.test(D.id ?? "")) bad("id — латиница и цифры, 2–16 знаков", String(D.id));
const src = sc.SOURCES.find((s) => s.id === D.source);
if (src?.skins.some((k) => k.id === D.id)) warn("id уже занят сценой проекта (правка существующей — нормально)", D.id);
if (!D.name || typeof D.name !== "string") bad("name — название по-русски");
if (!D.concept || typeof D.concept !== "string") bad("concept — замысел одной фразой");
if (typeof D.draw !== "function") bad("draw — функция");
if (typeof D.period !== "function") bad("period — функция, 1000 или 60000");
else if (D.source === "clock" && Array.isArray(D.params) && ![1000, 60000].includes(D.period(Object.fromEntries(D.params.map((d) => [d.key, d.def]))))) bad("period часов — 1000 или 60000");
if (!Array.isArray(D.params)) bad("params — массив (можно пустой)");
for (const d of Array.isArray(D.params) ? D.params : []) {
  const at = `параметр ${d.key}`;
  if (!d.key || !d.label) bad("у параметра нужны key и label", at);
  if (!["bool", "select", "range", "color", "text"].includes(d.type)) bad("тип параметра: bool, select, range, color, text", at);
  if (d.type === "color" ? !(d.theme in sc.THEMES.night) : d.def === undefined) bad("нет значения по умолчанию (у цвета — theme)", at);
  if (d.type === "select" && !d.options?.some(([o]) => o === d.def)) bad("def не входит в options", at);
  if (d.type === "range" && !(d.min <= d.def && d.def <= d.max)) bad("def вне min…max", at);
}
if (errors.size && (typeof D.draw !== "function" || typeof D.period !== "function" || !src || !Array.isArray(D.params))) { info.drawn = 0; finish(); }

// ---------- заглушка 2D-контекста: матрица, обрезка, текст ----------
/** lean — без методов, которых нет в заглушках тестов проекта: сцена обязана обходиться (lvRadial, lvLinear, lvRot). */
function ctx(W, H, where, lean) {
  let m = [1, 0, 0, 1, 0, 0], clip = [0, 0, W, H], box = null;
  const st = [], pt = (x, y) => [m[0] * x + m[2] * y + m[4], m[1] * x + m[3] * y + m[5]];
  const mul = (a, b, c, d, e, f) => { const [A, B, C, D2, E, F] = m; m = [A * a + C * b, B * a + D2 * b, A * c + C * d, B * c + D2 * d, A * e + C * f + E, B * e + D2 * f + F]; };
  const nums = (fn, v) => { if (v.some((x) => typeof x !== "number" || !Number.isFinite(x))) bad(`NaN или Infinity в ${fn}`, where); };
  const grow = (x0, y0, x1, y1) => { for (const [x, y] of [pt(x0, y0), pt(x1, y0), pt(x0, y1), pt(x1, y1)]) box = box ? [Math.min(box[0], x), Math.min(box[1], y), Math.max(box[2], x), Math.max(box[3], y)] : [x, y, x, y]; };
  const cut = (a, b) => [Math.max(a[0], b[0]), Math.max(a[1], b[1]), Math.min(a[2], b[2]), Math.min(a[3], b[3])];
  const c = {
    font: "10px sans", fillStyle: "#000", strokeStyle: "#000", lineWidth: 1, lineCap: "butt", lineJoin: "miter", textAlign: "left", textBaseline: "alphabetic",
    globalAlpha: 1, globalCompositeOperation: "source-over", letterSpacing: "0px", shadowBlur: 0, shadowColor: "#000", imageSmoothingEnabled: true,
    save() { st.push([m.slice(), clip.slice(), c.font, c.textAlign, c.globalAlpha]); },
    restore() { if (st.length) [m, clip, c.font, c.textAlign, c.globalAlpha] = st.pop(); else bad("restore без save", where); },
    depth: () => st.length,
    translate(x, y) { nums("translate", [x, y]); mul(1, 0, 0, 1, x, y); },
    scale(x, y) { nums("scale", [x, y]); mul(x, 0, 0, y, 0, 0); },
    rotate(a) { nums("rotate", [a]); mul(Math.cos(a), Math.sin(a), -Math.sin(a), Math.cos(a), 0, 0); },
    transform(...v) { nums("transform", v); mul(...v); },
    beginPath() { box = null; },
    clip() { clip = cut(clip, box ?? [0, 0, 0, 0]); },
    measureText(t) {
      const px = +/(\d+(?:\.\d+)?)px/.exec(this.font)?.[1] || 10;
      return { width: [...String(t)].length * px * 0.55, actualBoundingBoxAscent: px * 0.7, actualBoundingBoxDescent: px * 0.2 };
    },
    fillText(t, x, y) {
      nums("fillText", [x, y]);
      if (!(this.globalAlpha > 0.02) || !String(t).trim()) return;
      const px = +/(\d+(?:\.\d+)?)px/.exec(this.font)?.[1] || 10, w = this.measureText(t).width, al = this.textAlign;
      const x0 = al === "center" ? x - w / 2 : al === "right" || al === "end" ? x - w : x, ps = [pt(x0, y - px * 0.7), pt(x0 + w, y - px * 0.7), pt(x0, y), pt(x0 + w, y)];
      const b = [Math.min(...ps.map((q) => q[0])), Math.min(...ps.map((q) => q[1])), Math.max(...ps.map((q) => q[0])), Math.max(...ps.map((q) => q[1]))], v = cut(b, clip);
      if (v[0] >= v[2] || v[1] >= v[3]) return;
      const real = px * Math.hypot(m[0], m[1]), min = (LIMITS.minText * Math.min(W, H)) / 240;
      if (real < min - 0.01) bad(`текст мельче ${min} px на ${W}×${H}`, `«${t}» ${real.toFixed(1)} px, ${where}`);
      const whole = clip[0] <= 0 && clip[1] <= 0 && clip[2] >= W && clip[3] >= H;
      if (whole && (b[0] < -1 || b[1] < -1 || b[2] > W + 1 || b[3] > H + 1)) bad(`текст за краем ${W}×${H}`, `«${t}» ${b.map(Math.round)}, ${where}`);
    },
    createLinearGradient: (...v) => { nums("createLinearGradient", v); return grad(); },
    createRadialGradient: (...v) => { nums("createRadialGradient", v); if (v[2] < 0 || v[5] < 0) bad("отрицательный радиус градиента", where); return grad(); },
    createConicGradient: (...v) => { nums("createConicGradient", v); return grad(); },
    createPattern: () => ({}),
    createImageData: (w, h) => ({ width: w, height: h, data: new Uint8ClampedArray(w * h * 4) }),
    getImageData: (x, y, w, h) => ({ width: w, height: h, data: new Uint8ClampedArray(w * h * 4) }),
  };
  const grad = () => ({ addColorStop(o, col) { if (!(o >= 0 && o <= 1) || !/^(#|rgb|hsl)/.test(col)) bad("неверная точка градиента", `${o} ${col}, ${where}`); } });
  const radii = (fn, r) => { for (const x of r) if (x < 0) bad(`отрицательный радиус ${fn}`, where); };
  const shape = {
    arc: (x, y, r) => { radii("arc", [r]); grow(x - r, y - r, x + r, y + r); }, ellipse: (x, y, a, b) => { radii("ellipse", [a, b]); grow(x - a, y - b, x + a, y + b); },
    rect: (x, y, w, h) => grow(x, y, x + w, y + h), roundRect: (x, y, w, h) => grow(x, y, x + w, y + h),
    moveTo: (x, y) => grow(x, y, x, y), lineTo: (x, y) => grow(x, y, x, y), fillRect() {}, strokeRect() {}, clearRect() {},
    quadraticCurveTo: (a, b, x, y) => { grow(a, b, a, b); grow(x, y, x, y); }, bezierCurveTo: (a, b, d, e, x, y) => { grow(a, b, d, e); grow(x, y, x, y); }, arcTo: (a, b, x, y) => grow(a, b, x, y),
  };
  for (const [fn, f] of Object.entries(shape)) c[fn] = (...v) => { nums(fn, v.slice(0, 4).filter((x) => typeof x !== "object")); f(...v); };
  for (const fn of ["closePath", "fill", "stroke", "strokeText", "drawImage", "putImageData", "setLineDash"]) c[fn] = () => {};
  if (lean) for (const fn of ["rotate", "createLinearGradient", "createRadialGradient", "createConicGradient", "createPattern", "quadraticCurveTo", "bezierCurveTo", "arcTo", "createImageData", "getImageData", "setLineDash"]) delete c[fn];
  return c;
}

// ---------- отрисовка: варианты настроек × темы × экраны × моменты ----------
const params = (th, v = {}) => ({ $motion: "full", ...Object.fromEntries(D.params.map((d) => [d.key, d.type === "color" ? th[d.theme] : d.def])), ...v });
const variants = [{}, { $motion: "reduced" }];
for (const d of D.params) {
  if (d.type === "bool") variants.push({ [d.key]: !d.def });
  if (d.type === "select") for (const [o] of d.options) if (o !== d.def) variants.push({ [d.key]: o });
  if (d.type === "range") variants.push({ [d.key]: d.min }, { [d.key]: d.max });
  if (d.type === "color") variants.push({ [d.key]: "#123456" });
  if (d.type === "text") variants.push({ [d.key]: "" }, { [d.key]: "Очень длинная строка ".repeat(8) }, { [d.key]: "78.2, 15.6" });
}
const T = [[2026, 10, 1, 12, 34, 56, 120], [2026, 11, 31, 23, 59, 59, 990], [2026, 0, 5, 3, 0, 0, 5], [2026, 5, 21, 9, 59, 59, 600], [2026, 8, 23, 20, 8, 8, 0]].map((a) => new Date(...a).getTime());
let drawn = 0;

function frame(now, p, th, W, H, mem, where, lean) {
  const c = ctx(W, H, where, lean);
  let r;
  drawn++;
  c.save();
  try { r = D.draw(c, src.state(now), p, th, W, H, mem); }
  catch (e) { bad(lean ? "падает без градиентов, кривых и rotate (нужны lvRadial, lvLinear, lvRot)" : "draw падает", `${e.message}, ${where}`); return null; }
  if (c.depth() !== 1) bad("save без restore", where);
  if (r !== undefined && typeof r !== "number" && (typeof r !== "object" || r === null)) bad("ответ draw не по контракту", where);
  if (r && typeof r === "object") {
    for (const k of Object.keys(r)) if (!["next", "motion", "sharp", "key"].includes(k)) bad(`лишнее поле ответа: ${k}`, where);
    const rects = [...(r.sharp ?? []).map((q) => [q, "sharp"]), ...(r.motion?.rect ? [[r.motion.rect, "motion.rect"]] : [])];
    for (const [q, what] of rects) if (!Array.isArray(q) || q.length !== 4 || !q.every(Number.isInteger) || q[0] < 0 || q[1] < 0 || q[2] < 1 || q[3] < 1 || q[0] + q[2] > W || q[1] + q[3] > H) bad(`${what} — целые пиксели в пределах экрана`, `${JSON.stringify(q)}, ${where}`);
    if (r.motion && !(r.motion.until > now)) bad("motion.until в прошлом", where);
    const top = D.source === "clock" ? (p.$motion === "reduced" ? 15 : 30) : 60;  // как в web/tests/skins-clock.test.mjs
    if (r.motion && !(r.motion.fps >= 1 && r.motion.fps <= top)) bad(`motion.fps — 1…${top}`, `${r.motion.fps}, ${where}`);
    if (r.motion && !sc.FPS_CLASSES.includes(r.motion.fps)) warn(`пульт ведёт движение только на ${sc.FPS_CLASSES.join(", ")} кадрах/с и округляет вниз`, `${r.motion.fps}, ${where}`);
    if (r.motion && D.source === "clock" && p.$motion === "reduced" && r.motion.until === Infinity) bad("часы при $motion = reduced: без вечного движения", where);
    if (r.motion && D.source === "clock" && r.motion.until !== Infinity && r.motion.until - now > 10000) bad("переход часов — не дольше 10 с (или until: Infinity)", where);
  }
  return sc.normFrame(r, now, 60000, W, H);
}

for (const v of variants) for (const thId of ["night", "term", "paper"]) for (const [W, H] of [[240, 240], [480, 320], [320, 480]]) {
  const th = sc.THEMES[thId], p = params(th, v), mem = {};
  for (const t of T) for (const dt of [0, 40, 500, 1500]) frame(t + dt, p, th, W, H, mem, `${W}×${H}, ${thId}, ${JSON.stringify(v)}, ${new Date(t + dt).toLocaleTimeString("ru")}`);
}
for (const b of BOARDS) for (const t of T) frame(t, params(sc.THEMES.night), sc.THEMES.night, b.W, b.H, {}, `${b.W}×${b.H}`, true);

// ---------- бюджет движения по объявленным рамкам ----------
/** Прогон [t0, t1] по ответам сцены: как её вёл бы пульт. */
function run(b, t0, t1, v) {
  const th = sc.THEMES.night, p = params(th, v), mem = {}, log = [];
  for (let now = t0; now < t1 && log.length < 20000;) {
    const f = frame(now, p, th, b.W, b.H, mem, `${b.W}×${b.H}, прогон`);
    if (!f) return log;
    const step = Math.max(1, Math.min(t1 - now, f.motion ? Math.round(1000 / f.motion.fps) : f.next));
    log.push({ now, step, f, px: f.motion ? (f.motion.rect ? sc.rectArea(sc.alignRect(f.motion.rect, b.W, b.H)) : b.W * b.H) : 0 });
    now += step;
  }
  return log;
}
info.motion = [];
const H0 = new Date(2026, 10, 27, 14, 0, 0).getTime();
for (const b of BOARDS) for (const [scene, t0, t1] of [["покой", H0 + 20000, H0 + 50000], ["смена часа", H0 - 5000, H0 + 10000]]) {
  const log = run(b, t0, t1), full = b.W * b.H;
  let maxPx = 0, load = 0, over = 0, worst = null;
  for (const x of log) {
    const fps = x.f.motion?.fps ?? 0, big = x.px > 0.7 * full, px = big ? full : x.px;
    maxPx = Math.max(maxPx, x.px);
    if (px) load = Math.max(load, (fps * (b.fixedMs + (px * b.usPx[1]) / 1000)) / 1000);
    // короткому переходу превышение прощается: пульт пропускает кадры, но не успевает снизить частоту
    over = px && (big || px > motionBudget(b, fps)) ? over + x.step : 0;
    if (over > (worst?.ms ?? 0)) worst = { ms: over, px: x.px, fps };
  }
  if (D.source === "clock" && scene === "смена часа") {
    const after = log.filter((x) => x.now >= H0), endless = after.some((x) => x.f.motion?.until === Infinity);
    if (!after.some((x) => x.f.motion)) bad("часы отмечают смену минуты движением 0,4–1,2 с", `${b.W}×${b.H}`);
    else if (!endless && !after.some((x) => x.f.key)) bad("переход заканчивается кадром key: true", `${b.W}×${b.H}`);
  }
  if (worst) {
    const at = `${worst.px} px (рамка по сетке 16) при ${worst.fps} кадрах/с ${worst.ms > 1e4 ? "всё время" : `${worst.ms} мс`}, можно ${motionBudget(b, worst.fps)} px и не больше 70 % экрана (${scene})`;
    if (worst.ms > LIMITS.transitionMs) bad(`движение больше бюджета дольше ${LIMITS.transitionMs} мс на ${b.W}×${b.H}`, at);
    else warn(`переход больше бюджета, часть кадров пропадёт на ${b.W}×${b.H}`, at);
  }
  const share = log.reduce((s, x) => s + (x.px / full) * x.step, 0) / (t1 - t0);
  if (D.source === "clock" && scene === "покой" && share > LIMITS.clockLoop) bad(`часы в покое двигают больше ${LIMITS.clockLoop * 100} % экрана`, `${(share * 100).toFixed(1)} % на ${b.W}×${b.H}, рамка по сетке 16 до ${maxPx} px`);
  else if (D.source === "clock" && scene === "покой" && share > LIMITS.clockIdle) warn(`часы в покое двигают больше ${LIMITS.clockIdle * 100} % экрана: допустимо, только если движение — смысл сцены`, `${(share * 100).toFixed(1)} % на ${b.W}×${b.H}`);
  info.motion.push({ board: `${b.W}×${b.H}`, scene, maxPx, load: +load.toFixed(2), share: +share.toFixed(3) });
  const cost = (l) => l.reduce((s, x) => s + (x.px ? (b.fixedMs + (x.px * b.usPx[1]) / 1000) * x.step * x.f.motion.fps / 1000 : 0), 0);
  const full0 = cost(log), red = cost(run(b, t0, t1, { $motion: "reduced" }));
  if (full0 > 0.25 * (t1 - t0) && red > 0.6 * full0) bad(`$motion = "reduced" почти не разгружает плату на ${b.W}×${b.H}`, `${Math.round((red / full0) * 100)} % от полной нагрузки (${scene})`);
}
info.drawn = drawn;
finish();
