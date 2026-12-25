// Стенд черновиков: сцена идёт через настоящие web/scenes.js (Scene, Presenter) и web/encoder.js, а плату заменяет
// модель из limits.js: время канала и декода, окно ACK, RGB565 с дизером или 555, JPEG 4:2:0 или 4:4:4. На холсте — то,
// что показала бы плата, вместе с артефактами JPEG. Управление для агентов — window.stand (DESIGN.md, «Стенд»).
import { BOARDS, DRAFT_SOURCES, LIMITS, wrapDraft } from "./limits.js";

const $ = (id) => document.getElementById(id), realNow = Date.now.bind(Date);
const url = new URLSearchParams(location.search);

// ---------- Worker: JPEG и таймеры (в фоновой вкладке не урезаются) ----------
const worker = new Worker("/web/encoder.js", { type: "module" });
const waits = new Map();
let seq = 0;
worker.onmessage = ({ data }) => { waits.get(data.id)?.(data); waits.delete(data.id); };
const ask = (msg, move = []) => new Promise((r) => { const id = ++seq; waits.set(id, r); worker.postMessage({ id, ...msg }, move); });
const sleep = (ms) => ask({ sleep: Math.max(0, Math.round(ms)) });

// ---------- часы: живые и виртуальные (замер не зависит от скорости компьютера) ----------
const live = { now: realNow, until: (t) => sleep(t - realNow()), at: (t, f) => { sleep(t - realNow()).then(f); } };
class Virtual {
  constructor(t) { this.t = t; this.q = []; this.now = () => this.t; }
  at(t, f) { this.q.push({ t, f }); this.q.sort((a, b) => a.t - b.t); }
  async until(t) {
    while (this.q.length && this.q[0].t <= t) { const x = this.q.shift(); this.t = Math.max(this.t, x.t); x.f(); for (let i = 0; i < 4; i++) await null; }
    this.t = Math.max(this.t, t);
  }
}

// ---------- модель платы ----------
class Board {
  constructor(spec, sc, clock) {
    Object.assign(this, { spec, sc, clock, fid: 0, linkFree: 0, devFree: 0, fly: [], acks: [], devMs: 0, linkMs: 0, bytes: 0, wait: 0 });
    this.px = new Uint8ClampedArray(spec.W * spec.H * 4).fill(255);
    this.cv = new OffscreenCanvas(spec.W, spec.H);
    this.c = this.cv.getContext("2d", { willReadFrequently: true });
  }
  async room() {
    const t0 = this.clock.now();
    while (this.fly.length >= this.spec.window) await this.clock.until(Math.max(this.fly[0], this.clock.now() + 1));
    this.wait += this.clock.now() - t0;
  }
  async send(p) {
    await this.room();
    const s = this.spec, now = this.clock.now(), fid = ++this.fid, link = (p.bytes + 32) / s.bytesPerMs, dev = s.fixedMs + (p.w * p.h * s.usPx[p.enc]) / 1000;
    this.linkFree = Math.max(this.linkFree, now) + link;
    this.devFree = Math.max(this.devFree, this.linkFree) + dev;
    this.linkMs += link; this.devMs += dev; this.bytes += p.bytes;
    const done = this.devFree;
    this.fly.push(done);
    await this.show(p);
    const ack = new Promise((r) => this.clock.at(done, () => { this.fly.splice(this.fly.indexOf(done), 1); this.acks.push([fid, dev * 1000]); r(0); }));
    return { fid, ack };
  }
  /** Область на экране платы: RAW565 — как пришло, JPEG — через декодер и тот же переход в 565 (дизер) или 555 (обрезка). */
  async show(p) {
    const { W, b555 } = this.spec, r = p.r;
    let raw = p.payload;
    if (p.enc === 1) {
      const bmp = await createImageBitmap(new Blob([p.payload], { type: "image/jpeg" }));
      this.c.imageSmoothingEnabled = false;
      this.c.drawImage(bmp, r.x, r.y, r.w, r.h);
      const d = this.c.getImageData(0, 0, W, this.spec.H).data;
      if (b555) { for (let y = r.y; y < r.y + r.h; y++) for (let i = (y * W + r.x) * 4, e = i + r.w * 4; i < e; i++) this.px[i] = (i & 3) === 3 ? 255 : (d[i] & 0xf8) | (d[i] >> 5); return; }
      raw = this.sc.rgb565(d, W, r);
    }
    for (let y = 0, o = 0; y < r.h; y++) for (let i = ((r.y + y) * W + r.x) * 4, e = i + r.w * 4; i < e; i += 4) {
      const v = (raw[o++] << 8) | raw[o++], R = v >> 11, G = (v >> 5) & 63, B = v & 31;
      this.px[i] = (R << 3) | (R >> 2); this.px[i + 1] = (G << 2) | (G >> 4); this.px[i + 2] = (B << 3) | (B >> 2);
    }
  }
}

// ---------- прогон сцены: тот же порядок, что sceneLoop в web/index.html ----------
class Run {
  constructor(panel, clock, sceneTime) {
    const { spec, sc } = panel, { W, H } = spec;
    this.clock = clock; this.panel = panel; this.time = sceneTime;
    this.scene = panel.scene();
    this.board = new Board(spec, sc, clock);
    this.cv = new OffscreenCanvas(W, H);
    this.c = this.cv.getContext("2d", { willReadFrequently: true });
    this.pres = new sc.Presenter(W, H, {
      send: (p) => this.board.send(p), maxPayload: () => spec.maxPayload, wake: () => {},
      jpeg: async (rgba, w, h, q) => new Uint8Array((await ask({ w, h, q, pixels: rgba.buffer, maxBytes: spec.maxPayload, qMin: 30, s444: spec.s444, grid: spec.b555 ? 555 : 0 }, [rgba.buffer])).jpeg),
    });
    this.seconds = []; this.on = true; this.maxBox = 0; this.moves = 0; this.leaks = 0; this.videoMs = 0; this.video = 0; this.drawMs = 0; this.draws = 0;
    this.fresh(clock.now());
  }
  fresh(t) { this.sec = t; this.acc = { ticks: 0, motionMs: 0, want: 0 }; Object.assign(this.board, { devMs: 0, linkMs: 0, bytes: 0, wait: 0 }); this.pres.takeStats(); }
  second(dt) {
    const b = this.board, a = this.acc, st = this.pres.takeStats();
    for (const [fid, us] of b.acks.splice(0)) this.pres.observeAck(fid, us);
    const x = { dev: b.devMs / dt, link: b.linkMs / dt, kbs: b.bytes / 1.024 / dt, modes: st.modes, want: a.want,
      fps: a.motionMs > 900 ? (a.ticks * 1000) / a.motionMs : 0, kbFrame: st.motionFrames ? st.motionBytes / st.motionFrames / 1024 : 0 };
    this.pres.adapt({ motionMs: a.motionMs, ticks: a.ticks, want: a.want || 30, load: Math.max(x.dev, a.motionMs ? b.wait / a.motionMs : 0) });
    x.step = this.pres.step; x.level = this.pres.ladder.level;
    this.seconds.push(x);
    if (this.seconds.length > 240) this.seconds.shift();
    this.fresh(this.clock.now());
  }
  async go(end = Infinity, onFrame = () => {}) {
    const { clock, pres, scene, panel } = this, { W, H } = panel.spec;
    let tick = 0, prev = clock.now();
    while (this.on && clock.now() < end) {
      const was = scene.frame?.motion;
      if (was) await this.board.room();
      const at = clock.now();
      if (was) this.acc.motionMs += at - prev;
      const dt = at - prev;
      prev = at;
      scene.motionLevel = pres.ladder.level;
      const T = this.time(at), t0 = performance.now();
      const next = scene.draw(this.c, W, H, T.now);
      this.drawMs += performance.now() - t0; this.draws++;
      const fr = scene.frame, px = this.c.getImageData(0, 0, W, H).data;
      const r = await pres.push(px, fr, { q: panel.spec.q });
      this.last = { px, fr, box: r.box, mode: r.mode };
      if (r.box && this.seconds.length) this.maxBox = Math.max(this.maxBox, r.box.w * r.box.h);
      if (r.box && fr.motion?.rect && this.seconds.length) {  // рамка вышла больше объявленной — менялось что-то вне её
        this.moves++;
        if (r.box.w * r.box.h > panel.sc.rectArea(panel.sc.alignRect(fr.motion.rect, W, H))) this.leaks++;
      }
      this.videoMs = r.mode === "video" ? this.videoMs + dt : 0;
      this.video = Math.max(this.video, this.videoMs);
      let due = at + (T.speed ? next / T.speed : 250);
      if (fr.motion) {
        this.acc.ticks++; this.acc.want = fr.motion.fps;
        const P = 1000 / pres.fpsFor(fr.motion), left = T.speed ? (fr.motion.until - T.now) / T.speed : Infinity;
        tick = was && tick && at - tick < P ? tick + P : at + P;
        due = Math.min(tick, at + Math.max(0, left));
      } else { tick = 0; if (r.wake < Infinity) due = Math.min(due, clock.now() + r.wake); }
      onFrame(this);
      if (clock.now() - this.sec >= 1000) this.second(clock.now() - this.sec);
      await clock.until(Math.min(Math.max(due, clock.now() + 1), end));
    }
  }
}

// ---------- экран на странице ----------
class Panel {
  constructor(spec, sc) {
    this.spec = spec; this.sc = sc; this.store = new Map();
    sc.setBoard555(spec.b555);
    const el = document.createElement("section");
    el.innerHTML = `<h2></h2><div class="screen"><canvas class="lcd"></canvas><canvas class="over"></canvas></div><pre></pre>`;
    el.querySelector("h2").textContent = spec.name;
    [this.lcd, this.over] = el.querySelectorAll("canvas");
    for (const c of [this.lcd, this.over]) { c.width = spec.W; c.height = spec.H; }
    this.lcd.setAttribute("role", "img");
    this.lcd.setAttribute("aria-label", `Экран ${spec.name}`);
    this.pre = el.querySelector("pre");
    this.pre.textContent = "загрузка…";
    $("panels").append(el);
  }
  scene() {
    const s = new this.sc.Scene({ get: (k) => this.store.get(k) ?? "", set: (k, v) => this.store.set(k, v) });
    s.setSource(ui.source); s.setSkin(ui.skin); s.setTheme(ui.theme);
    for (const [k, v] of Object.entries(ui.params)) s.setParam(k, v);
    return s;
  }
  size() {
    const { W, H, mm } = this.spec, k = ui.zoom === "mm" ? (mm[0] * 96) / 25.4 / W : +ui.zoom;
    for (const c of [this.lcd, this.over]) { c.style.width = `${W * k}px`; c.style.height = `${H * k}px`; }
  }
  start() {
    if (this.run) this.run.on = false;
    const run = (this.run = new Run(this, live, sceneClock));
    let shown = 0;
    run.go(Infinity, () => {
      if (run !== this.run) return;
      this.lcd.getContext("2d").putImageData(new ImageData(run.board.px.slice(), this.spec.W, this.spec.H), 0, 0);
      this.marks(run.last);
      if (realNow() - shown > 500) { shown = realNow(); this.text(run); }
    }).catch((e) => fail(e, this.spec.id));
  }
  marks({ px, fr, box }) {
    const c = this.over.getContext("2d"), { W, H } = this.spec;
    c.clearRect(0, 0, W, H);
    if ($("risk").checked && this.spec.tn) {
      const im = c.createImageData(W, H);
      for (let i = 0; i < px.length; i += 4) if (risky(px, i)) im.data.set([255, 0, 200, 255], i);
      c.putImageData(im, 0, 0);
    }
    if (!$("grid").checked) return;
    const box1 = (r, col) => { if (r) { c.strokeStyle = col; c.strokeRect(r.x + 0.5, r.y + 0.5, r.w - 1, r.h - 1); } };
    box1(box, "#ff2020"); box1(fr.motion?.rect, "#ffff00");
    for (const r of fr.sharp) box1(r, "#00ffff");
  }
  text(run) {
    const x = run.seconds.at(-1), l = run.last;
    this.pre.textContent = x ? `плата ${pct(x.dev)}, канал ${pct(x.link)}, ${x.kbs.toFixed(0)} КБ/с, ${x.want ? `${x.fps.toFixed(0)} из ${x.want} кадров/с, ` : ""}ступень ${x.step}\n` +
      `режим ${l.mode}${l.box ? `, рамка ${l.box.w}×${l.box.h} (${pct((l.box.w * l.box.h) / (this.spec.W * this.spec.H))} экрана)` : ""}` : "…";
  }
}
const pct = (v) => `${Math.round(v * 100)} %`;
/** Видимый пиксель, у которого ни один канал не близок к максимуму: на TN он выцветает и плывёт под углом. */
const risky = (d, i) => { const m = Math.max(d[i], d[i + 1], d[i + 2]); return m > 16 && m < 240; };

// ---------- состояние и интерфейс ----------
const ui = { source: "clock", skin: "", theme: url.get("theme") ?? "night", zoom: url.get("zoom") ?? "1", params: {} };
const base = { real: realNow(), scene: realNow(), speed: +(url.get("speed") ?? 1) };
const sceneClock = (t) => ({ now: Math.round(base.scene + (t - base.real) * base.speed), speed: base.speed });
/** "12:59:50" → миллисекунды эпохи, сегодня. */
const clockMs = (s) => { const [h, m, x = 0] = s.split(":").map(Number), d = new Date(realNow()); d.setHours(h, m, x, 0); return d.getTime(); };
const setTime = (ms, speed = base.speed) => Object.assign(base, { real: realNow(), scene: ms, speed });

const panels = [];
let drafts = new Map();   // имя файла → mtime
const fail = (e, where) => { $("err").textContent = `${where}: ${e?.stack ?? e}`; console.error(e); };
const restart = () => { for (const p of panels) { p.size(); p.start(); } };
const skinOf = () => panels[0].sc.SOURCES.find((s) => s.id === ui.source)?.skins.find((k) => k.id === ui.skin);

/** Загрузить черновик в оба экземпляра scenes.js: сцена встаёт в список источника, как после внедрения. */
async function loadDraft(name) {
  const code = await (await fetch(`/drafts/${encodeURIComponent(name)}`)).text();
  let D;
  for (const p of panels) {
    D = p.sc.__draft(wrapDraft(code, name));
    if (!DRAFT_SOURCES.includes(D?.source)) throw new Error(`source — ${DRAFT_SOURCES.join(" или ")}`);
    const list = p.sc.SOURCES.find((s) => s.id === D.source).skins, i = list.findIndex((k) => k.id === D.id);
    if (i >= 0) list[i] = D; else list.push(D);
  }
  return D;
}
function fillSkins() {
  const sel = $("skin");
  sel.replaceChildren();
  const group = (title, items) => { if (items.length) { const g = document.createElement("optgroup"); g.label = title; for (const [v, t] of items) g.append(new Option(t, v)); sel.append(g); } };
  group("Черновики", [...drafts.keys()].map((n) => [`draft:${n}`, n]));
  for (const id of DRAFT_SOURCES) { const s = panels[0].sc.SOURCES.find((x) => x.id === id); group(`В проекте: ${s.name}`, s.skins.filter((k) => !k.concept).map((k) => [`${id}:${k.id}`, k.name])); }
}
async function select(value) {
  $("err").textContent = "";
  const [a, ...b] = value.split(":"), id = b.join(":");
  let keep = false;
  if (a === "draft") { const D = await loadDraft(id); keep = ui.skin === D.id; ui.source = D.source; ui.skin = D.id; } else { ui.source = a; ui.skin = id; }
  if (!keep) ui.params = {};
  if (!skinOf()) throw new Error(`нет сцены ${value}`);
  ui.value = $("skin").value = value;
  form();
  restart();
}
function form() {
  const f = $("params"), th = panels[0].sc.THEMES[ui.theme];
  f.replaceChildren();
  for (const d of skinOf().params) {
    const l = document.createElement("label"), v = ui.params[d.key] ?? (d.type === "color" ? th[d.theme] : d.def);
    let i;
    if (d.type === "select") { i = document.createElement("select"); d.options.forEach(([, t], n) => i.append(new Option(t, n))); i.value = d.options.findIndex(([o]) => o === v); }
    else { i = document.createElement("input"); i.type = { bool: "checkbox", range: "range", color: "color", text: "text" }[d.type]; if (d.type === "range") { i.min = d.min; i.max = d.max; } if (d.type === "bool") i.checked = v; else i.value = v; }
    i.oninput = () => { ui.params[d.key] = d.type === "bool" ? i.checked : d.type === "range" ? +i.value : d.type === "select" ? d.options[+i.value][0] : i.value; restart(); };
    l.append(`${d.label} `, i);
    f.append(l);
  }
}

// ---------- замер: два отрезка на виртуальных часах ----------
const SPANS = [["смена часа", "12:59:50", 20], ["покой", "10:08:05", 20]];
async function measure() {
  for (const p of panels) if (p.run) p.run.on = false;
  await sleep(100);
  const out = { scene: ui.skin, source: ui.source, theme: ui.theme, params: { ...ui.params }, model: "оценка, не замер на плате", boards: [], errors: [] };
  try {
    for (const p of panels) for (const [span, at, sec] of SPANS) {
      const start = clockMs(at) - 1000, clock = new Virtual(start);
      Date.now = clock.now;  // Presenter ведёт досылку и оседание по Date.now
      const run = new Run(p, clock, (t) => ({ now: Math.round(t), speed: 1 })), { W, H } = p.spec;
      let n = 0, risk = 0;
      await run.go(start + (sec + 1) * 1000, (r) => { if (r.draws % 10 === 1) { const d = r.last.px; let k = 0; for (let i = 0; i < d.length; i += 4) k += risky(d, i); risk += k / (W * H); n++; } });
      const s = run.seconds.slice(1), max = (f) => Math.max(0, ...s.map(f)),   // первая секунда — вывод всего экрана
        pair = (f) => Math.max(0, ...s.slice(1).map((x, i) => (f(x) + f(s[i])) / 2)), share = (x) => x.fps / p.sc.fpsClass(x.want),
        got = s.slice(1).flatMap((x, i) => (x.fps && s[i].fps ? [(share(x) + share(s[i])) / 2] : []));  // как и занятость — по двум секундам подряд
      out.boards.push({ board: p.spec.id, span, devMax: +pair((x) => x.dev).toFixed(2), devAvg: +(s.reduce((a, x) => a + x.dev, 0) / s.length).toFixed(2), linkMax: +pair((x) => x.link).toFixed(2),
        kbsMax: Math.round(max((x) => x.kbs)), kbFrame: +max((x) => x.kbFrame).toFixed(1), fpsWant: max((x) => x.want), fpsGot: +Math.min(1, ...got).toFixed(2),
        stepMax: max((x) => x.step), motionBox: +(run.maxBox / (W * H)).toFixed(3), leak: +(run.moves ? run.leaks / run.moves : 0).toFixed(2), videoMs: Math.round(run.video), tnRisk: p.spec.tn ? +(risk / n).toFixed(3) : null, drawMs: +(run.drawMs / run.draws).toFixed(2) });
    }
  } finally { Date.now = realNow; }
  for (const b of out.boards) {
    const at = `${b.board}, ${b.span}`;
    if (Math.max(b.devMax, b.linkMax) > LIMITS.load) out.errors.push(`занятость ${pct(Math.max(b.devMax, b.linkMax))} > ${pct(LIMITS.load)} (${at})`);
    if (b.stepMax) out.errors.push(`пульт снизил частоту или качество, ступень ${b.stepMax} (${at})`);
    else if (b.fpsGot < LIMITS.fps) out.errors.push(`кадров ${pct(b.fpsGot)} от обещанных (${at})`);
    if (b.leak > LIMITS.leak) out.errors.push(`в ${pct(b.leak)} кадров движения что-то меняется вне motion.rect (${at})`);
    if (b.videoMs > LIMITS.transitionMs) out.errors.push(`движение на весь экран ${b.videoMs} мс > ${LIMITS.transitionMs} (${at})`);
  }
  out.ok = !out.errors.length;
  table(out);
  restart();
  return out;
}
function table(r) {
  const cols = [["board", "Экран"], ["span", "Отрезок"], ["devMax", "Плата, макс.", pct], ["devAvg", "Плата, средн.", pct], ["linkMax", "Канал, макс.", pct], ["kbsMax", "КБ/с"], ["kbFrame", "КБ/кадр"], ["fpsWant", "Кадров/с просит"],
    ["fpsGot", "Выполнено", pct], ["motionBox", "Рамка", pct], ["leak", "Вне рамки", pct], ["videoMs", "Весь экран, мс"], ["tnRisk", "Риск TN", pct], ["drawMs", "draw, мс"]];
  const t = document.createElement("table"), row = (tag, xs) => { const tr = document.createElement("tr"); for (const x of xs) { const c = document.createElement(tag); c.textContent = x; tr.append(c); } t.append(tr); };
  row("th", cols.map((c) => c[1]));
  for (const b of r.boards) row("td", cols.map(([k, , f]) => (b[k] === null ? "—" : f ? f(b[k]) : b[k])));
  const v = document.createElement("p");
  v.className = r.ok ? "yes" : "no";
  v.textContent = r.ok ? "Замер пройден (модель платы, не сама плата)" : `Не пройдено: ${r.errors.join("; ")}`;
  $("out").replaceChildren(v, t);
}

// ---------- раскадровка: кадры подряд одной картинкой ----------
/** Ближайшая смена минуты после времени в поле «Время». */
const minute = () => film({ from: `${($("at").value || "12:34").slice(0, 5)}:59` });
/** from — "ЧЧ:ММ:СС", delay — мс от него, step — мс между кадрами, n — кадров. Память сцены — как при живом ходе. */
async function film({ from = "12:34:59", delay = 900, step = 120, n = 8, cols = 4 } = {}) {
  $("film").replaceChildren();
  for (const p of panels) {
    const { W, H } = p.spec, c = new OffscreenCanvas(W, H), x = c.getContext("2d", { willReadFrequently: true }), sheet = document.createElement("canvas"), s = p.scene();
    sheet.width = cols * (W + 6); sheet.height = Math.ceil(n / cols) * (H + 22);
    const o = sheet.getContext("2d"), t0 = clockMs(from), b = new Board(p.spec, p.sc, live);
    o.fillStyle = "#34383e"; o.fillRect(0, 0, sheet.width, sheet.height);
    o.fillStyle = "#e9ebee"; o.font = "13px ui-monospace, monospace";
    for (let t = t0 + delay - 1500, i = 0; i < n; t += 20) {
      s.draw(x, W, H, t);
      if (t < t0 + delay + i * step) continue;
      const r = { x: 0, y: 0, w: W, h: H };
      await b.show({ r, enc: 0, payload: p.sc.rgb565(x.getImageData(0, 0, W, H).data, W, r) });
      const X = (i % cols) * (W + 6), Y = Math.floor(i / cols) * (H + 22);
      o.putImageData(new ImageData(b.px.slice(), W, H), X, Y);
      o.fillText(`${new Date(t).toLocaleTimeString("ru")}.${String(t % 1000).padStart(3, "0")}`, X + 4, Y + H + 15);
      i++;
    }
    $("film").append(sheet);
  }
  $("film").scrollIntoView();
  return "раскадровка внизу страницы";
}

// ---------- запуск ----------
async function poll() {
  for (;;) {
    await sleep(700);
    try {
      const list = new Map((await (await fetch("/drafts/")).json()).map((f) => [f.name, f.mtime]));
      const names = [...list.keys()].join() !== [...drafts.keys()].join(), cur = ui.value?.startsWith("draft:") ? ui.value.slice(6) : null, changed = cur && list.has(cur) && list.get(cur) !== drafts.get(cur);
      drafts = list;
      if (names) { fillSkins(); $("skin").value = ui.value; }
      if (changed && Date.now === realNow) await select(ui.value);
    } catch (e) { fail(e, "черновик"); }
  }
}

for (const b of BOARDS) panels.push(new Panel(b, await import(`/web/scenes.js?board=${b.id}`)));  // у каждого экрана свой экземпляр: 555 — состояние модуля
for (const [id, t] of Object.entries(panels[0].sc.THEMES)) $("theme").append(new Option(t.name, id));
$("theme").value = ui.theme; $("zoom").value = ui.zoom; $("speed").value = base.speed;
if (url.get("at")) { setTime(clockMs(url.get("at"))); $("at").value = url.get("at"); }
const busy = (f) => async () => { for (const b of document.querySelectorAll("button")) b.disabled = true; try { await f(); } catch (e) { fail(e, "стенд"); } finally { for (const b of document.querySelectorAll("button")) b.disabled = false; } };
$("skin").onchange = () => select($("skin").value).catch((e) => fail(e, "сцена"));
$("theme").onchange = () => { ui.theme = $("theme").value; form(); restart(); };
$("zoom").onchange = () => { ui.zoom = $("zoom").value; for (const p of panels) p.size(); };
$("speed").onchange = () => { setTime(sceneClock(realNow()).now, +$("speed").value); restart(); };
$("at").onchange = () => { if ($("at").value) { setTime(clockMs($("at").value)); restart(); } };
$("params").onsubmit = (e) => e.preventDefault();
$("measure").onclick = busy(measure);
$("film1").onclick = busy(minute);
$("film2").onclick = busy(() => film({ from: "10:08:10", delay: 0, step: 250 }));
drafts = new Map((await (await fetch("/drafts/")).json()).map((f) => [f.name, f.mtime]));
fillSkins();
/** Для агентов: то же, что кнопки, но с ответом. set({skin, theme, at, speed, params}) — сменить состояние. */
window.stand = {
  measure, film,
  report: () => panels.map((p) => ({ board: p.spec.id, ...p.run?.seconds.at(-1), mode: p.run?.last?.mode })),
  async set(o = {}) {
    if (o.theme) $("theme").value = ui.theme = o.theme;
    if (o.at) { setTime(clockMs(o.at)); $("at").value = o.at; }
    if (o.speed !== undefined) { setTime(sceneClock(realNow()).now, o.speed); $("speed").value = o.speed; }
    if (o.skin) await select(o.skin);
    if (o.params) { Object.assign(ui.params, o.params); form(); }
    restart();
    return { ...ui };
  },
};
const want = url.get("skin") ?? (url.get("draft") ? `draft:${url.get("draft")}` : drafts.size ? `draft:${[...drafts.keys()][0]}` : "clock:big");
await select(want).catch((e) => fail(e, "сцена"));
// ?run=measure | minute | idle — сделать сразу при открытии: для снимка и --dump-dom без управления браузером
const auto = { measure, minute, idle: () => film({ from: "10:08:10", delay: 0, step: 250 }) }[url.get("run")];
if (auto) { const r = await auto().catch((e) => fail(e, "стенд")); if (r?.boards) { const j = document.createElement("pre"); j.id = "json"; j.textContent = JSON.stringify(r); $("out").append(j); } document.body.dataset.done = "1"; }
poll();
