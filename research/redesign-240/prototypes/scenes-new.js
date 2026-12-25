// Новые живые сцены для ST7789 240×240 (ESP32-C3).
// Общая идея набора: «инженерные цифры + человеческие слова» — крупные гротескные числа (system-ui)
// и короткие подписи курсивной антиквой (Georgia/serif). Фон — чистый чёрный (IPS), 3–4 цвета на сцену.
// API стенда: draw(ctx, t, S, mem). При переносе в scenes.js: S → state, размеры 240 → w/h.
(() => {
  // ───────────── общие токены и хелперы ─────────────
  const P = {
    bg: "#000000", bone: "#EDE6D6", amber: "#FFA630", cyan: "#5FD3F3", red: "#FF3B4E",
    green: "#8EE06B", violet: "#A58BFF", mute: "#7A8291", dim: "#2C323C", grid: "#161B22",
  };
  const SANS = "system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif";
  const SERIF = "Georgia, 'Times New Roman', serif";
  const F = (w, px) => `${w} ${px}px ${SANS}`;
  const FS = (px, it = true) => `${it ? "italic " : ""}400 ${px}px ${SERIF}`;
  const G = { data: "Новые — данные", amb: "Новые — ambient", st: "Новые — статус", tr: "Переходы" };
  const TAU = Math.PI * 2;
  const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
  const lerp = (a, b, k) => a + (b - a) * k;
  const ease = (k) => (k < 0.5 ? 4 * k * k * k : 1 - Math.pow(-2 * k + 2, 3) / 2);
  const easeOut = (k) => 1 - Math.pow(1 - k, 3);
  const rnd = (s) => { const x = Math.sin(s * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
  const pad2 = (n) => String(n).padStart(2, "0");
  const fmtT = (v) => { const r = Math.round(v); return (r < 0 ? "−" : "") + Math.abs(r) + "°"; };
  const mmss = (sec) => { sec = Math.max(0, Math.ceil(sec)); return pad2(Math.floor(sec / 60)) + ":" + pad2(sec % 60); };
  const hex = (h) => [parseInt(h.slice(1, 3), 16), parseInt(h.slice(3, 5), 16), parseInt(h.slice(5, 7), 16)];
  const mix = (a, b, k) => { const A = hex(a), B = hex(b); return `rgb(${A.map((v, i) => Math.round(lerp(v, B[i], k))).join(",")})`; };
  function clear(c, col = P.bg) { c.fillStyle = col; c.fillRect(0, 0, 240, 240); }
  function text(c, s, x, y, font, col, align = "center", base = "alphabetic") {
    c.font = font; c.fillStyle = col; c.textAlign = align; c.textBaseline = base; c.fillText(s, x, y);
  }
  function fitText(c, s, maxW) { // обрезка с многоточием
    if (c.measureText(s).width <= maxW) return s;
    while (s.length > 1 && c.measureText(s + "…").width > maxW) s = s.slice(0, -1);
    return s.trimEnd() + "…";
  }
  function rrect(c, x, y, w, h, r) { c.beginPath(); c.roundRect(x, y, w, h, r); }
  function dtOf(m, t) { const dt = m._t == null ? 1 / 30 : clamp((t - m._t) / 1000, 0, 0.1); m._t = t; return dt; }
  function buf(w, h) { const cv = new OffscreenCanvas(w, h); return [cv, cv.getContext("2d", { willReadFrequently: true })]; }
  const WD = ["воскресенье", "понедельник", "вторник", "среда", "четверг", "пятница", "суббота"];
  const MON = ["января", "февраля", "марта", "апреля", "мая", "июня", "июля", "августа", "сентября", "октября", "ноября", "декабря"];

  // Погода: строковый код мока или WMO-код Open-Meteo
  function wxKind(code) {
    if (typeof code === "string") return code;
    const c = +code;
    if (c === 0) return "clear"; if (c <= 3) return "cloudy"; if (c === 45 || c === 48) return "fog";
    if ((c >= 51 && c <= 67) || (c >= 80 && c <= 82)) return "rain";
    if ((c >= 71 && c <= 77) || c === 85 || c === 86) return "snow"; if (c >= 95) return "storm";
    return "cloudy";
  }
  const WX_RU = { clear: "ясно", cloudy: "облачно", fog: "туман", rain: "дождь", snow: "снег", storm: "гроза" };

  // Восход/закат (часы, локальное время) — приближённо; в проде брать daily=sunrise,sunset из Open-Meteo
  function sunHours(d, lat = 55.75, lon = null) { // lon не задан — считаем, что город в часовом поясе браузера
    const N = Math.floor((d - new Date(d.getFullYear(), 0, 0)) / 864e5);
    const dec = (23.44 * Math.PI / 180) * Math.sin(TAU * (284 + N) / 365), phi = lat * Math.PI / 180;
    const cw = (Math.sin(-0.833 * Math.PI / 180) - Math.sin(phi) * Math.sin(dec)) / (Math.cos(phi) * Math.cos(dec));
    const w = Math.acos(clamp(cw, -1, 1)) * 180 / Math.PI / 15;
    const noon = lon == null ? 12.5 : 12 + (-d.getTimezoneOffset() / 60) - lon / 15;
    return { rise: noon - w, set: noon + w };
  }
  const hoursOf = (d) => d.getHours() + d.getMinutes() / 60 + d.getSeconds() / 3600;

  // Календарь: события сегодня (+ завтрашние копии), длительность по умолчанию 60 мин
  function events(S) {
    const now = S.now, out = [];
    for (const day of [0, 1]) for (const e of S.calendar || []) {
      const [h, mi] = e.at.split(":").map(Number);
      const s = new Date(now); s.setHours(h, mi, 0, 0); s.setDate(s.getDate() + day);
      out.push({ title: e.title, at: e.at, start: s, end: new Date(+s + (e.durMin || 60) * 6e4) });
    }
    return out.sort((a, b) => a.start - b.start);
  }

  // ───────────── 1. Сенсоры — развёртка (ЭКГ-стиль) ─────────────
  SCENES.push({
    id: "pc-sweep", group: G.data, name: "Сенсоры — развёртка",
    desc: "Луч, как у кардиомонитора, пишет ЦП/ГП/сеть слева направо и стирает старое перед собой. Меняется только узкая полоса у луча и цифры раз в 0,5 с: в среднем ~8 плиток/кадр (≈100 КБ/с RAW565), без потерь.",
    fps: 25,
    draw(c, t, S, m) {
      const MSPX = 50, Y0 = 10, Y1 = 180, GAP = 10, CPU = P.amber, GPU = P.cyan, NET = P.green;
      if (!m.cpu) { m.cpu = new Float32Array(240).fill(NaN); m.gpu = new Float32Array(240).fill(NaN); m.net = new Float32Array(240).fill(NaN); }
      const s = S.sensors, pos = Math.floor(t / MSPX), bx = pos % 240;
      if (m.last == null) m.last = pos - 1;
      for (let p = Math.max(m.last + 1, pos - 239); p <= pos; p++) { const i = p % 240; m.cpu[i] = s.cpu; m.gpu[i] = s.gpu; m.net[i] = s.netDown; }
      m.last = pos;
      clear(c);
      // сетка-«графика»: точки на пересечениях, ось посередине
      c.fillStyle = P.dim;
      for (let x = 0; x <= 240; x += 30) for (let y = Y0; y <= Y1; y += 17) c.fillRect(x, y, 2, 2);
      for (let x = 0; x < 240; x += 6) c.fillRect(x, (Y0 + Y1) >> 1, 2, 1);
      const yOf = (v, max) => Y1 - 3 - clamp(v / max, 0, 1) * (Y1 - Y0 - 6);
      const trace = (arr, max, col, w) => {
        c.strokeStyle = col; c.lineWidth = w; c.lineJoin = "round"; c.beginPath();
        let pen = false;
        for (let i = 0; i < 240; i++) {
          const d = (i - bx + 240) % 240;
          if ((d >= 1 && d <= GAP) || isNaN(arr[i])) { pen = false; continue; }
          const y = yOf(arr[i], max);
          if (!pen || i === 0) { c.moveTo(i, y); pen = true; } else c.lineTo(i, y);
          if (i === 239) pen = false;
        }
        c.stroke();
        const hy = yOf(arr[bx], max);
        c.globalAlpha = 0.25; c.fillStyle = col; c.beginPath(); c.arc(bx, hy, 7, 0, TAU); c.fill();
        c.globalAlpha = 1; c.fillStyle = "#fff"; c.beginPath(); c.arc(bx, hy, 2.5, 0, TAU); c.fill();
      };
      trace(m.net, 10, NET, 1.5); trace(m.gpu, 100, GPU, 2); trace(m.cpu, 100, CPU, 2.5);
      // показания — обновляются 2 раза в секунду, чтобы не дёргать плитки
      if (!m.ro || t - m.roT > 500) { m.ro = [s.cpu, s.gpu, s.netDown]; m.roT = t; }
      c.fillStyle = P.grid; c.fillRect(0, 188, 240, 1);
      const cells = [["ЦП", Math.round(m.ro[0]), "%", CPU], ["ГП", Math.round(m.ro[1]), "%", GPU], ["сеть", m.ro[2].toFixed(1), "МБ/с", NET]];
      cells.forEach(([lab, v, u, col], i) => {
        const x = 8 + i * 80;
        c.fillStyle = col; c.fillRect(x, 198, 3, 34);
        text(c, lab, x + 8, 211, F(600, 14), P.mute, "left");
        text(c, String(v), x + 8, 233, F(700, 22), col, "left");
        const w = c.measureText(String(v)).width;
        text(c, u, x + 10 + w, 233, F(500, i === 2 ? 11 : 14), P.mute, "left");
      });
    },
  });

  // ───────────── 2. Сенсоры — прибор со стрелкой ─────────────
  SCENES.push({
    id: "pc-gauge", group: G.data, name: "Сенсоры — прибор",
    desc: "Стрелочный прибор ЦП с инерцией и перелётом (пружина), внутренняя дуга — ГП, в углах — нагрев и память. Меняются плитки под стрелкой и цифры: ~20 плиток/кадр (≈300 КБ/с RAW565).",
    fps: 30,
    draw(c, t, S, m) {
      const CX = 120, CY = 122, R = 102, A0 = Math.PI * 0.75, SW = Math.PI * 1.5;
      const NEEDLE = P.amber, ZONE = P.red, GPU = P.cyan;
      const s = S.sensors, dt = dtOf(m, t);
      m.n ??= { x: 0, v: 0 }; m.g ??= 0;
      // пружина: перелёт и затухание, как у настоящей стрелки
      m.n.v += ((s.cpu - m.n.x) * 70 - m.n.v * 7) * dt; m.n.x += m.n.v * dt;
      m.g += (s.gpu - m.g) * Math.min(1, dt * 4);
      clear(c);
      const ang = (v) => A0 + SW * clamp(v / 100, 0, 1.03);
      // красная зона
      c.lineWidth = 6; c.strokeStyle = ZONE; c.beginPath(); c.arc(CX, CY, R - 3, ang(80), ang(100)); c.stroke();
      // шкала
      for (let v = 0; v <= 100; v += 5) {
        const a = ang(v), big = v % 10 === 0, r0 = R - (big ? 16 : 9);
        c.strokeStyle = v >= 80 ? ZONE : big ? P.bone : P.mute; c.lineWidth = big ? 3 : 1.5;
        c.beginPath(); c.moveTo(CX + Math.cos(a) * r0, CY + Math.sin(a) * r0); c.lineTo(CX + Math.cos(a) * R, CY + Math.sin(a) * R); c.stroke();
      }
      for (const v of [0, 50, 100]) { const a = ang(v); text(c, String(v), CX + Math.cos(a) * (R - 30), CY + Math.sin(a) * (R - 30), F(600, 14), P.mute, "center", "middle"); }
      // дуга ГП
      c.lineCap = "round"; c.lineWidth = 5;
      c.strokeStyle = P.grid; c.beginPath(); c.arc(CX, CY, R - 46, A0, A0 + SW); c.stroke();
      c.strokeStyle = GPU; c.beginPath(); c.arc(CX, CY, R - 46, A0, ang(m.g)); c.stroke(); c.lineCap = "butt";
      text(c, "ГП " + Math.round(m.g) + "%", CX, CY + 36, F(600, 15), GPU, "center", "middle");
      // стрелка
      const a = ang(m.n.x), ca = Math.cos(a), sa = Math.sin(a);
      c.fillStyle = NEEDLE; c.beginPath();
      c.moveTo(CX + ca * (R - 6), CY + sa * (R - 6));
      c.lineTo(CX - sa * 5 - ca * 18, CY + ca * 5 - sa * 18);
      c.lineTo(CX + sa * 5 - ca * 18, CY - ca * 5 - sa * 18); c.closePath(); c.fill();
      c.fillStyle = P.bone; c.beginPath(); c.arc(CX, CY, 9, 0, TAU); c.fill();
      c.fillStyle = P.bg; c.beginPath(); c.arc(CX, CY, 3, 0, TAU); c.fill();
      // цифры в проёме шкалы
      if (!m.ro || t - m.roT > 500) { m.ro = { cpu: Math.round(s.cpu), temp: s.cpuTemp, ram: s.ram }; m.roT = t; }
      text(c, m.ro.cpu + "%", CX, 222, F(800, 38), P.bone);
      text(c, "процессор", CX, 238, FS(14), P.mute, "center", "bottom");
      const tc = m.ro.temp >= 85 ? ZONE : m.ro.temp >= 70 ? P.amber : P.bone;
      text(c, m.ro.temp + "°", 10, 214, F(700, 22), tc, "left"); text(c, "нагрев", 10, 233, FS(14), P.mute, "left");
      text(c, m.ro.ram + "%", 230, 214, F(700, 22), P.bone, "right"); text(c, "память", 230, 233, FS(14), P.mute, "right");
    },
  });

  // ───────────── 3. Погода — небо ─────────────
  function skyDraw(demo) {
    const KINDS = ["snow", "rain", "clear", "cloudy", "storm", "fog"];
    return function (c, t, S, m) {
      const w = S.weather, dt = dtOf(m, t), now = S.now, h = hoursOf(now), sun = sunHours(now);
      const kind = demo ? KINDS[Math.floor(t / 6000) % KINDS.length] : wxKind(w.code);
      const night = demo ? Math.floor(t / 36000) % 2 === 1 : h < sun.rise || h > sun.set;
      const BG = {
        clear: night ? "#050914" : "#0F3558", cloudy: night ? "#0A0E16" : "#1E2733", fog: night ? "#0C0F14" : "#262B31",
        rain: night ? "#060B12" : "#151D27", snow: night ? "#07101C" : "#1A2636", storm: "#0A0A14",
      }[kind];
      clear(c, BG);
      const wind = clamp(w.wind || 0, 0, 20);
      // частицы: 3 слоя глубины
      if (!m.p) m.p = Array.from({ length: 150 }, (_, i) => ({ x: rnd(i) * 240, y: rnd(i + 99) * 240, z: [0.35, 0.65, 1][i % 3], ph: rnd(i + 7) * TAU }));
      const layer = (zs) => {
        for (const p of m.p) {
          if (p.z !== zs) continue;
          if (kind === "snow") {
            c.fillStyle = zs < 0.5 ? "#6E7F95" : zs < 0.8 ? "#B9C6D6" : "#F2F5FA";
            const r = zs < 0.5 ? 1 : zs < 0.8 ? 1.6 : 2.6;
            c.beginPath(); c.arc(p.x, p.y, r, 0, TAU); c.fill();
          } else if (kind === "rain" || kind === "storm") {
            c.strokeStyle = zs < 0.5 ? "#2E4A66" : zs < 0.8 ? "#4F7CA6" : "#8FC2EE"; c.lineWidth = zs < 0.8 ? 1 : 1.6;
            const L = 6 + 12 * zs, sl = 0.15 + wind * 0.03;
            c.beginPath(); c.moveTo(p.x, p.y); c.lineTo(p.x - sl * L, p.y - L); c.stroke();
          }
        }
      };
      const step = () => {
        for (const p of m.p) {
          if (kind === "snow") { p.y += (14 + 34 * p.z) * dt; p.x += (wind * 3 * p.z + Math.sin(t / 900 + p.ph) * 10 * p.z) * dt; }
          else { p.y += (220 + 260 * p.z) * dt; p.x += (wind * 6 + 30) * p.z * dt * 0.6; }
          if (p.y > 244) { p.y = -6; p.x = Math.random() * 260 - 20; }
          if (p.x > 246) p.x -= 252; if (p.x < -6) p.x += 252;
        }
      };
      if (kind === "snow" || kind === "rain" || kind === "storm") step();
      // небесные тела / облака / туман (за текстом)
      if (kind === "clear") {
        if (night) {
          for (let i = 0; i < 40; i++) {
            const a = 0.35 + 0.65 * Math.max(0, Math.sin(t / (700 + rnd(i) * 900) + i));
            c.globalAlpha = a; c.fillStyle = P.bone; c.fillRect((rnd(i * 3) * 240) | 0, (rnd(i * 5) * 130) | 0, 2, 2);
          }
          c.globalAlpha = 1; c.fillStyle = "#F4EBD0"; c.beginPath(); c.arc(184, 60, 24, 0, TAU); c.fill();
          c.fillStyle = BG; c.beginPath(); c.arc(196, 52, 22, 0, TAU); c.fill();
        } else {
          c.save(); c.translate(184, 62); c.rotate(t / 9000);
          c.strokeStyle = P.amber; c.lineWidth = 4; c.lineCap = "round";
          for (let i = 0; i < 12; i++) { const a = i * TAU / 12, r0 = 34 + (i % 2) * 4; c.beginPath(); c.moveTo(Math.cos(a) * r0, Math.sin(a) * r0); c.lineTo(Math.cos(a) * (r0 + 12), Math.sin(a) * (r0 + 12)); c.stroke(); }
          c.restore(); c.fillStyle = "#FFC24A"; c.beginPath(); c.arc(184, 62, 26, 0, TAU); c.fill();
        }
      }
      if (kind === "cloudy" || kind === "storm" || kind === "rain") {
        const cloud = (x, y, s, col) => { c.fillStyle = col; c.beginPath(); for (const [dx, dy, r] of [[0, 0, 22], [26, -10, 26], [54, 0, 20], [26, 8, 22]]) { c.moveTo(x + dx * s + r * s, y + dy * s); c.arc(x + dx * s, y + dy * s, r * s, 0, TAU); } c.fill(); };
        const drift = (sp, off) => ((t / 1000 * sp + off) % 340) - 90;
        cloud(drift(4, 0), 40, 1.1, night ? "#1A2230" : "#3A4656");
        cloud(drift(7, 170), 78, 0.8, night ? "#222B3A" : "#526070");
        if (kind === "cloudy") cloud(drift(5.5, 260), 22, 0.7, night ? "#151C28" : "#2E3846");
      }
      if (kind === "fog") {
        for (let i = 0; i < 6; i++) {
          const y = 20 + i * 36, x = Math.sin(t / 4000 + i * 1.7) * 50;
          c.globalAlpha = 0.1; c.fillStyle = "#AEB6C0"; rrect(c, x - 60, y, 360, 26, 13); c.fill(); rrect(c, x - 20 - i * 9, y + 6, 220, 14, 7); c.fill();
        }
        c.globalAlpha = 1;
      }
      // молния
      if (kind === "storm") {
        const ph = (t % 4200) / 4200;
        if (ph < 0.03 || (ph > 0.05 && ph < 0.07)) {
          clear(c, "#C9D4FF");
          c.strokeStyle = "#fff"; c.lineWidth = 3; c.beginPath();
          let x = 150 + rnd(Math.floor(t / 4200)) * 50, y = 0; c.moveTo(x, y);
          for (let i = 1; i < 8; i++) { x += (rnd(i + Math.floor(t / 4200)) - 0.5) * 30; y += 22; c.lineTo(x, y); }
          c.stroke();
        }
      }
      layer(0.35); layer(0.65);
      // текст
      const city = demo ? WX_RU[kind] + (night ? ", ночь" : ", день") : w.city;
      text(c, city, 14, 30, F(600, 16), P.bone, "left");
      text(c, fmtT(w.temp), 6, 170, F(300, 100), P.bone, "left");
      text(c, `${WX_RU[kind]}, ощущается ${fmtT(w.feels)}`, 14, 200, FS(17), "#C9D2DE", "left");
      text(c, `↑${fmtT(w.hi)}  ↓${fmtT(w.lo)}`, 14, 228, F(600, 16), P.bone, "left");
      text(c, `${w.wind} м/с`, 226, 228, F(600, 16), P.bone, "right");
      layer(1);
    };
  }
  SCENES.push({
    id: "wx-sky", group: G.data, name: "Погода — небо",
    desc: "Небо по коду погоды: снег в три слоя глубины со сносом по ветру, дождь, солнце с вращающимися лучами, луна и мерцающие звёзды, облака, туман, молнии. Снег/дождь меняют почти весь кадр (~140 плиток) — JPEG 15–20 fps; ясно, облачно, туман — 10–40 плиток.",
    fps: 24, draw: skyDraw(false),
  });
  SCENES.push({
    id: "wx-sky-demo", group: G.data, name: "Погода — небо (все состояния)",
    desc: "Та же сцена, перебирает снег → дождь → ясно → облачно → гроза → туман каждые 6 с, день и ночь по очереди.",
    fps: 24, draw: skyDraw(true),
  });

  // ───────────── 4. Погода — 12 часов ─────────────
  SCENES.push({
    id: "wx-hours", group: G.data, name: "Погода — 12 часов",
    desc: "Почасовой график: при входе линия прорисовывается, потом курсор шагает по часам и показывает температуру. В среднем ~3 плитки/кадр (шаг курсора — до 20), ≈25 КБ/с RAW565.",
    fps: 20,
    draw(c, t, S, m) {
      const w = S.weather, hrs = w.hours, n = hrs.length, X0 = 20, X1 = 220, GY0 = 118, GY1 = 194;
      const LINE = Math.max(...hrs) > 0 ? P.amber : P.cyan, AREA = Math.max(...hrs) > 0 ? "#3A2508" : "#0E2A3C";
      m.t0 ??= t;
      clear(c);
      text(c, fmtT(w.temp), 8, 84, F(300, 76), P.bone, "left");
      text(c, WX_RU[wxKind(w.code)], 230, 40, FS(22), LINE, "right");
      text(c, `ветер ${w.wind} м/с`, 230, 64, F(500, 15), P.bone, "right");
      text(c, `влажность ${w.humidity}%`, 230, 84, F(500, 15), P.bone, "right");
      let lo = Math.min(...hrs), hi = Math.max(...hrs); if (hi - lo < 4) { const mid = (hi + lo) / 2; lo = mid - 2; hi = mid + 2; }
      const px = (i) => X0 + (i * (X1 - X0)) / (n - 1), py = (v) => GY1 - ((v - lo) / (hi - lo)) * (GY1 - GY0);
      const draw = clamp((t - m.t0) / 1400, 0, 1), upto = ease(draw) * (n - 1);
      // заливка под кривой — вертикальные штрихи (ровный цвет, без градиента)
      c.fillStyle = AREA;
      for (let x = X0; x <= px(upto); x += 4) {
        const f = (x - X0) / (X1 - X0) * (n - 1), i = Math.min(n - 2, Math.floor(f)), y = lerp(py(hrs[i]), py(hrs[i + 1]), f - i);
        c.fillRect(x, y + 4, 2, GY1 + 4 - y);
      }
      c.strokeStyle = LINE; c.lineWidth = 3; c.lineJoin = "round"; c.beginPath();
      for (let i = 0; i <= Math.floor(upto); i++) i ? c.lineTo(px(i), py(hrs[i])) : c.moveTo(px(i), py(hrs[i]));
      const fi = Math.floor(upto); if (fi < n - 1) c.lineTo(lerp(px(fi), px(fi + 1), upto - fi), lerp(py(hrs[fi]), py(hrs[fi + 1]), upto - fi));
      c.stroke();
      // курсор: шаг раз в 1,6 с с плавным доездом
      const H0 = S.now.getHours();
      if (draw >= 1) {
        const st = (t - m.t0 - 1400) / 1600, idx = Math.floor(st) % n, k = easeOut(clamp((st % 1) / 0.25, 0, 1));
        const prev = (idx + n - 1) % n, cur = idx === 0 ? idx : lerp(prev, idx, k);
        const cx = px(cur), ci = Math.min(n - 2, Math.floor(cur)), cy = lerp(py(hrs[ci]), py(hrs[ci + 1]), cur - ci);
        c.fillStyle = P.bone; c.fillRect(Math.round(cx) - 1, cy, 2, GY1 + 6 - cy);
        c.globalAlpha = 0.3; c.fillStyle = LINE; c.beginPath(); c.arc(cx, cy, 9, 0, TAU); c.fill();
        c.globalAlpha = 1; c.fillStyle = P.bone; c.beginPath(); c.arc(cx, cy, 4.5, 0, TAU); c.fill();
        const lab = fmtT(hrs[idx]); c.font = F(700, 18);
        const lx = clamp(cx, 24, 216);
        text(c, lab, lx, cy - 14, F(700, 18), P.bone);
        m.cur = idx;
      }
      c.fillStyle = P.dim; c.fillRect(X0 - 4, GY1 + 6, X1 - X0 + 8, 1);
      for (let i = 0; i < n; i++) {
        const hh = (H0 + i) % 24, on = m.cur === i;
        const near = m.cur != null && !on && Math.abs(px(i) - px(m.cur)) < (i === 0 ? 44 : 30);
        if ((i % 3 === 0 && !near) || on) text(c, i === 0 ? "сейчас" : pad2(hh), clamp(px(i), 26, 214), 222, on ? F(700, 15) : F(500, 14), on ? P.bone : P.mute);
      }
    },
  });

  // ───────────── 5. Ближайшее событие — лента времени ─────────────
  SCENES.push({
    id: "cal-tape", group: G.data, name: "Ближайшее событие",
    desc: "Обратный отсчёт до события и лента времени: события едут к линии «сейчас» (1,5 px в минуту). Каждую секунду меняются только цифры (~4 плитки), масштаб ленты сжимается по мере приближения; за 5 минут до начала плашка пульсирует.",
    fps: 10,
    draw(c, t, S, m) {
      const now = S.now, evs = events(S), PX_H = 90, NX = 46, TY = 172;
      const ev = evs.find((e) => e.end > now);
      clear(c);
      if (!ev) { text(c, "свободно", 120, 120, FS(28), P.mute); return; }
      const toStart = (ev.start - now) / 1000, live = toStart <= 0;
      const hot = !live && toStart < 300, pulse = hot ? 0.5 + 0.5 * Math.sin(t / 160) : 0;
      const ACC = live ? P.red : hot ? P.amber : P.bone;
      c.font = FS(22);
      text(c, fitText(c, ev.title, 220), 14, 38, FS(22), P.bone, "left");
      text(c, live ? `идёт с ${ev.at}` : `в ${ev.at}`, 14, 62, F(500, 16), P.mute, "left");
      const PXH = clamp(130 / Math.max(0.5, (ev.start - now) / 3.6e6), 14, PX_H), EVERY = PXH < 20 ? 4 : PXH < 28 ? 3 : PXH < 40 ? 2 : 1;
      let big, small;
      if (live) { big = mmss((now - ev.start) / 1000); small = "уже идёт"; }
      else if (toStart >= 3600) { const mins = Math.floor(toStart / 60); big = Math.floor(mins / 60) + ":" + pad2(mins % 60); small = "часов до начала"; }
      else { big = mmss(toStart); small = "минут до начала"; }
      text(c, small, 226, 62, FS(15), live ? P.red : P.mute, "right");
      if (hot) { c.globalAlpha = 0.25 + 0.35 * pulse; c.fillStyle = P.amber; rrect(c, 8, 76, 224, 74, 10); c.fill(); c.globalAlpha = 1; }
      text(c, big, 14, 136, F(800, 60), hot ? (pulse > 0.5 ? P.bg : P.bone) : ACC, "left");
      // лента
      const nowH = hoursOf(now), xOf = (d) => NX + ((d - now) / 3.6e6) * PXH;
      c.fillStyle = P.grid; c.fillRect(0, TY, 240, 30);
      for (let q = Math.ceil((nowH - 2) * 4); q <= (nowH + 240 / PXH) * 4; q++) {
        const x = Math.round(NX + (q / 4 - nowH) * PXH); if (x < -2 || x > 242) continue;
        const hr = q % 4 === 0; if (!hr && PXH < 40) continue;
        c.fillStyle = hr ? P.mute : P.dim; c.fillRect(x, TY + 30, hr ? 2 : 1, hr ? 10 : 5);
        if (hr && (((q / 4) % EVERY) + EVERY) % EVERY === 0) text(c, pad2(((q / 4) % 24 + 24) % 24), x, 234, F(500, 14), P.mute);
      }
      evs.forEach((e, i) => {
        const x0 = Math.round(xOf(e.start)), x1 = Math.round(xOf(e.end)); if (x1 < 0 || x0 > 240) return;
        const col = e === ev ? (live ? P.red : P.amber) : P.cyan;
        c.fillStyle = col; rrect(c, x0, TY + 3, Math.max(4, x1 - x0 - 2), 24, 5); c.fill();
        c.save(); c.beginPath(); c.rect(x0 + 4, TY, Math.max(0, x1 - x0 - 10), 30); c.clip();
        text(c, e.title, x0 + 6, TY + 20, F(600, 14), P.bg, "left"); c.restore();
      });
      c.fillStyle = P.bone; c.fillRect(NX - 1, TY - 8, 2, 50);
      const pr = 4 + 2 * Math.sin(t / 400);
      c.globalAlpha = 0.3; c.beginPath(); c.arc(NX, TY - 8, pr + 4, 0, TAU); c.fill(); c.globalAlpha = 1;
      c.beginPath(); c.arc(NX, TY - 8, 4, 0, TAU); c.fill();
    },
  });

  // ───────────── 6. Сутки — световой день ─────────────
  SCENES.push({
    id: "day-ring", group: G.data, name: "Сутки",
    desc: "Циферблат на 24 часа: полдень сверху, полночь снизу; светлая дуга — световой день, точки — события. Солнце/луна ползёт по кругу, внутри — сколько осталось до заката или рассвета. ~8 плиток/кадр (вращаются лучи солнца).",
    fps: 10,
    draw(c, t, S, m) {
      const CX = 120, CY = 120, R = 98, now = S.now, h = hoursOf(now), sun = sunHours(now);
      const DAY = "#5C3D0E", NIGHT = "#141A3A", SUN = "#FFC24A", MOON = "#E6E1F4";
      const ang = (hh) => Math.PI / 2 + (hh / 24) * TAU;
      clear(c);
      c.lineWidth = 16;
      c.strokeStyle = NIGHT; c.beginPath(); c.arc(CX, CY, R, 0, TAU); c.stroke();
      c.strokeStyle = DAY; c.beginPath(); c.arc(CX, CY, R, ang(sun.rise), ang(sun.set)); c.stroke();
      // прошедшее за сутки — тонкая линия по внутренней кромке
      c.lineWidth = 2; c.strokeStyle = P.mute; c.beginPath(); c.arc(CX, CY, R - 13, ang(0), ang(h)); c.stroke();
      for (let i = 0; i < 24; i++) {
        const a = ang(i), r0 = i % 6 === 0 ? R - 24 : R - 19;
        c.fillStyle = i % 6 === 0 ? P.bone : P.dim; c.beginPath(); c.arc(CX + Math.cos(a) * r0, CY + Math.sin(a) * r0, i % 6 === 0 ? 2 : 1.3, 0, TAU); c.fill();
      }
      for (const e of events(S).slice(0, (S.calendar || []).length)) {
        const eh = hoursOf(e.start), a = ang(eh), past = e.end < now;
        c.fillStyle = past ? P.dim : P.cyan; c.beginPath(); c.arc(CX + Math.cos(a) * R, CY + Math.sin(a) * R, 4.5, 0, TAU); c.fill();
      }
      // светило
      const isDay = h > sun.rise && h < sun.set, a = ang(h), sx = CX + Math.cos(a) * R, sy = CY + Math.sin(a) * R;
      if (isDay) {
        c.save(); c.translate(sx, sy); c.rotate(t / 2500); c.strokeStyle = SUN; c.lineWidth = 2.5; c.lineCap = "round";
        for (let i = 0; i < 8; i++) { const b = i * TAU / 8; c.beginPath(); c.moveTo(Math.cos(b) * 14, Math.sin(b) * 14); c.lineTo(Math.cos(b) * 19, Math.sin(b) * 19); c.stroke(); }
        c.restore(); c.fillStyle = P.bg; c.beginPath(); c.arc(sx, sy, 11.5, 0, TAU); c.fill();
        c.fillStyle = SUN; c.beginPath(); c.arc(sx, sy, 9.5, 0, TAU); c.fill();
      } else {
        const gl = 0.25 + 0.15 * Math.sin(t / 900);
        c.globalAlpha = gl; c.fillStyle = MOON; c.beginPath(); c.arc(sx, sy, 16, 0, TAU); c.fill(); c.globalAlpha = 1;
        c.fillStyle = P.bg; c.beginPath(); c.arc(sx, sy, 12, 0, TAU); c.fill();
        c.fillStyle = MOON; c.beginPath(); c.arc(sx, sy, 10, 0, TAU); c.fill();
        c.fillStyle = P.bg; c.beginPath(); c.arc(sx + 5, sy - 3, 8.5, 0, TAU); c.fill();
      }
      text(c, WD[now.getDay()], CX, CY - 16, FS(24), P.bone);
      text(c, `${now.getDate()} ${MON[now.getMonth()]}`, CX, CY + 10, F(500, 16), P.mute);
      let left, lab;
      if (isDay) { left = sun.set - h; lab = "до заката"; } else { left = (h < sun.rise ? sun.rise - h : 24 - h + sun.rise); lab = "до рассвета"; }
      const mins = Math.round(left * 60);
      text(c, lab, CX, CY + 36, FS(15), P.mute);
      text(c, mins >= 60 ? `${Math.floor(mins / 60)} ч ${pad2(mins % 60)} мин` : `${mins} мин`, CX, CY + 56, F(700, 17), isDay ? SUN : MOON);
    },
  });

  // ───────────── 7. Помодоро — песочные часы ─────────────
  SCENES.push({
    id: "pomo-sand", group: G.st, name: "Помодоро — песочные часы",
    desc: "Песок пересыпается струйкой зёрен, верх убывает, горка внизу растёт. В конце — часы переворачиваются, вспышка и разлёт песчинок, цвет меняется на «перерыв». Демо: 25 мин сжаты в 40 с. Струйка и уровни на целых пикселях: ~15–25 плиток/кадр, финал — весь кадр ~1,4 с.",
    fps: 30,
    draw(c, t, S, m) {
      const FOCUS = 40000, BRK = 12000, FLIP = 1400, CYC = FOCUS + FLIP + BRK + FLIP;
      const SAND_F = "#FFB347", SAND_F2 = "#C77A1E", SAND_B = "#6FD6C8", SAND_B2 = "#2D8F86", GLASS = "#9AA3B2", CAP = "#3A3F48";
      const p = t % CYC;
      let phase, r, rot = 0, burst = -1;
      if (p < FOCUS) { phase = 0; r = 1 - p / FOCUS; }
      else if (p < FOCUS + FLIP) { phase = 0; r = 0; rot = ease((p - FOCUS) / FLIP); burst = (p - FOCUS) / FLIP; }
      else if (p < FOCUS + FLIP + BRK) { phase = 1; r = 1 - (p - FOCUS - FLIP) / BRK; }
      else { phase = 1; r = 0; rot = ease((p - FOCUS - FLIP - BRK) / FLIP); burst = (p - FOCUS - FLIP - BRK) / FLIP; }
      const sand = phase ? SAND_B : SAND_F, sand2 = phase ? SAND_B2 : SAND_F2;
      const CX = 120, CY = 104;
      clear(c);
      if (burst >= 0) { // вспышка-кольцо
        const k = easeOut(burst);
        c.globalAlpha = 1 - burst; c.strokeStyle = phase ? SAND_F : SAND_B; c.lineWidth = 10 * (1 - k) + 2;
        c.beginPath(); c.arc(CX, CY, 30 + k * 150, 0, TAU); c.stroke(); c.globalAlpha = 1;
      }
      c.save(); c.translate(CX, CY); c.rotate(rot * Math.PI); c.translate(-CX, -CY);
      const top = new Path2D(); top.moveTo(58, 24); top.lineTo(182, 24); top.bezierCurveTo(184, 70, 126, 86, 123, 104); top.lineTo(117, 104); top.bezierCurveTo(114, 86, 56, 70, 58, 24); top.closePath();
      const bot = new Path2D(); bot.moveTo(58, 184); bot.lineTo(182, 184); bot.bezierCurveTo(184, 138, 126, 122, 123, 104); bot.lineTo(117, 104); bot.bezierCurveTo(114, 122, 56, 138, 58, 184); bot.closePath();
      // верх: уровень песка ~ sqrt(объёма)
      const yT = Math.round(104 - 74 * Math.sqrt(r)); // целые — край не «дрожит» и не будит плитки
      c.save(); c.clip(top); c.fillStyle = sand; c.fillRect(0, yT, 240, 104 - yT);
      c.fillStyle = sand2; for (let i = 0; i < 70; i++) { const x = 60 + rnd(i) * 120, y = 26 + rnd(i + 50) * 78; if (y > yT + 2) c.fillRect(x | 0, y | 0, 2, 2); }
      c.restore();
      // низ: горка
      const hp = Math.round(76 * Math.sqrt(1 - r));
      c.save(); c.clip(bot); c.fillStyle = sand; c.beginPath(); c.moveTo(40, 190); c.lineTo(40, 184 - hp * 0.55);
      c.quadraticCurveTo(120, 184 - hp * 1.35, 200, 184 - hp * 0.55); c.lineTo(200, 190); c.fill();
      c.fillStyle = sand2; for (let i = 0; i < 70; i++) { const x = 60 + rnd(i + 200) * 120, y = 106 + rnd(i + 300) * 78; c.fillRect(x | 0, y | 0, 2, 2); }
      c.restore();
      // струйка
      if (rot === 0 && r > 0) {
        const pileTop = 184 - hp * 0.97; c.fillStyle = sand;
        c.fillRect(119, 104, 2, pileTop - 104);
        for (let i = 0; i < 8; i++) { const y = 104 + ((t * 0.09 + i * 11) % (pileTop - 104)); c.fillRect(117 + (i % 3), y | 0, 3, 3); }
      }
      c.lineWidth = 2.5; c.strokeStyle = GLASS; c.stroke(top); c.stroke(bot);
      c.fillStyle = CAP; rrect(c, 46, 14, 148, 10, 4); c.fill(); rrect(c, 46, 184, 148, 10, 4); c.fill();
      c.restore();
      if (burst >= 0) { // разлёт песчинок
        for (let i = 0; i < 46; i++) {
          const a = rnd(i) * TAU, v = 40 + rnd(i + 9) * 140, k = easeOut(burst);
          c.globalAlpha = 1 - burst; c.fillStyle = i % 2 ? SAND_F : SAND_B;
          c.fillRect(CX + Math.cos(a) * v * k - 2, CY + Math.sin(a) * v * k - 2 + burst * burst * 40, 4, 4);
        }
        c.globalAlpha = 1;
      }
      const total = phase ? 5 * 60 : 25 * 60;
      text(c, phase ? "перерыв" : "фокус", 14, 230, FS(20), sand, "left");
      text(c, mmss(total * r), 228, 232, F(700, 36), P.bone, "right");
    },
  });

  // ───────────── 8. Таймер — уровень воды ─────────────
  SCENES.push({
    id: "timer-fill", group: G.st, name: "Таймер — заливка",
    desc: "Экран наполняется водой с двумя волнами и пузырьками; цифры под водой инвертируются. Полный — вспышка, круги и «готово», затем слив. Демо: 10 мин в 30 с. Меняется полоса волны, пузырьки и цифры у кромки: ~65 плиток/кадр — 20 fps (≈650 КБ/с RAW565, можно JPEG).",
    fps: 20,
    draw(c, t, S, m) {
      const RUN = 30000, DONE = 3600, DRAIN = 700, CYC = RUN + DONE + DRAIN, TOTAL = 600;
      const WATER = "#1A7A94", BACK = "#0F4A5C", DEEP = "#04161C", DONEC = P.amber;
      const p = t % CYC;
      let frac, done = 0;
      if (p < RUN) frac = p / RUN; else if (p < RUN + DONE) { frac = 1.06; done = (p - RUN) / DONE; } else frac = 1.06 * (1 - easeOut((p - RUN - DONE) / DRAIN));
      clear(c);
      const top = 240 - 240 * frac, amp = done ? 7 * (1 - done) + 2 : 4;
      const wave = (ph, a1, a2) => { const pth = new Path2D(); pth.moveTo(0, 240); for (let x = 0; x <= 240; x += 6) pth.lineTo(x, top + a1 * Math.sin(x / 24 + t / 420 + ph) + a2 * Math.sin(x / 13 - t / 270 + ph * 2)); pth.lineTo(240, 240); pth.closePath(); return pth; };
      const wb = wave(2, amp, amp * 0.5), wf = wave(0, amp, amp * 0.6);
      const col = done ? (Math.floor(done * 6) % 2 ? DONEC : "#FFC24A") : WATER;
      c.fillStyle = done ? "#8A5410" : BACK; c.fill(wb);
      c.fillStyle = col; c.fill(wf);
      // пузырьки
      if (!done && frac > 0.05) for (let i = 0; i < 7; i++) {
        const x = 20 + rnd(i) * 200, sp = 30 + rnd(i + 3) * 30, y = 240 - ((t / 1000 * sp + rnd(i + 5) * 240) % (240 - top));
        if (y > top + 6) { c.strokeStyle = "#7FD4E8"; c.lineWidth = 1.5; c.beginPath(); c.arc(x, y, 2 + (i % 3), 0, TAU); c.stroke(); }
      }
      if (done) { // круги
        for (let i = 0; i < 3; i++) { const k = (done * 2 + i / 3) % 1; c.globalAlpha = 1 - k; c.strokeStyle = P.bg; c.lineWidth = 3; c.beginPath(); c.arc(120, 120, 20 + k * 150, 0, TAU); c.stroke(); }
        c.globalAlpha = 1;
      }
      const remain = TOTAL * (1 - Math.min(1, p / RUN));
      const T1 = done ? "готово" : mmss(remain), T2 = done ? "чай заварился" : "чай";
      const draw = (ink) => { text(c, T1, 120, 128, done ? FS(52) : F(800, 64), ink); text(c, T2, 120, 166, FS(22), ink); };
      draw(P.bone);
      c.save(); c.clip(wf); draw(DEEP); c.restore();
    },
  });

  // ───────────── 9–10. В эфире / микрофон выключен ─────────────
  function airDraw(muted) {
    return function (c, t, S, m) {
      const LAMP = "#E0263A", LAMP_HI = "#FF4A5C", TXT = "#FFF3EA", OFF = "#3A0C14";
      const dt = dtOf(m, t);
      m.start ??= t - 12 * 60000 - 4000;
      // уровень микрофона (мок): «речь» — всплески с паузами
      const env = Math.max(0, Math.sin(t / 830) * Math.sin(t / 2100 + 1.3));
      const raw = muted ? 0 : clamp(env * (0.55 + 0.45 * Math.abs(Math.sin(t / 47) * Math.sin(t / 73))), 0, 1);
      m.lv ??= 0; m.lv = raw > m.lv ? lerp(m.lv, raw, 0.6) : m.lv - dt * 1.4; m.lv = Math.max(0, m.lv);
      clear(c);
      // значок микрофона
      const mic = (x, y, col, cross) => {
        c.strokeStyle = col; c.fillStyle = col; c.lineWidth = 2.5; c.lineCap = "round";
        rrect(c, x - 5, y - 12, 10, 16, 5); c.fill();
        c.beginPath(); c.arc(x, y - 2, 9, 0.15 * Math.PI, 0.85 * Math.PI); c.stroke();
        c.beginPath(); c.moveTo(x, y + 7); c.lineTo(x, y + 11); c.stroke();
        if (cross) { c.strokeStyle = P.bg; c.lineWidth = 6; c.beginPath(); c.moveTo(x - 11, y - 13); c.lineTo(x + 11, y + 11); c.stroke(); c.strokeStyle = col; c.lineWidth = 2.5; c.beginPath(); c.moveTo(x - 11, y - 13); c.lineTo(x + 11, y + 11); c.stroke(); }
        c.lineCap = "butt";
      };
      mic(26, 34, muted ? P.mute : LAMP_HI, muted);
      text(c, muted ? "микрофон выключен" : "микрофон включён", 44, 39, F(600, 16), muted ? P.mute : P.bone, "left");
      // табло
      if (!muted) {
        const pul = 0.5 + 0.5 * Math.sin(t / 260);
        c.lineWidth = 2; c.strokeStyle = LAMP_HI;
        for (let i = 1; i <= 2; i++) { c.globalAlpha = (0.2 + 0.8 * pul) / i; rrect(c, 12 - i * 5, 62 - i * 5, 216 + i * 10, 92 + i * 10, 14 + i * 5); c.stroke(); }
        c.globalAlpha = 1; c.fillStyle = LAMP; rrect(c, 12, 62, 216, 92, 14); c.fill();
        c.letterSpacing = "3px"; text(c, "В ЭФИРЕ", 122, 124, F(900, 42), TXT); c.letterSpacing = "0px";
      } else {
        c.fillStyle = OFF; rrect(c, 12, 62, 216, 92, 14); c.fill();
        c.strokeStyle = LAMP; c.lineWidth = 2; rrect(c, 13, 63, 214, 90, 13); c.stroke();
        c.letterSpacing = "2px"; text(c, "БЕЗ ЗВУКА", 121, 122, F(900, 34), LAMP); c.letterSpacing = "0px";
      }
      // индикатор уровня: 20 сегментов
      for (let i = 0; i < 20; i++) {
        const on = !muted && i / 20 < m.lv, col = i >= 17 ? P.red : i >= 13 ? P.amber : P.green;
        c.fillStyle = on ? col : P.grid; c.fillRect(16 + i * 10.4, 174, 8, 18);
      }
      const el = (t - m.start) / 1000;
      text(c, "на созвоне", 16, 228, FS(18), P.mute, "left");
      text(c, `${Math.floor(el / 60)}:${pad2(Math.floor(el % 60))}`, 224, 230, F(700, 26), P.bone, "right");
    };
  }
  SCENES.push({ id: "on-air", group: G.st, name: "В эфире", fps: 15, draw: airDraw(false),
    desc: "Табло «В ЭФИРЕ» с пульсирующим ореолом (читается через комнату) и индикатор уровня микрофона. Меняются ореол и сегменты: ~55 плиток/кадр, 15 fps ≈ 400 КБ/с RAW565." });
  SCENES.push({ id: "on-air-muted", group: G.st, name: "На созвоне, без звука", fps: 10, draw: airDraw(true),
    desc: "Тот же созвон, микрофон выключен: табло гаснет до контура, без пульсации. Меняется только счётчик длительности: <1 плитки/кадр." });

  // ───────────── 11. Не беспокоить ─────────────
  SCENES.push({
    id: "dnd", group: G.st, name: "Не беспокоить",
    desc: "Знак «не беспокоить» и медленные круги, расходящиеся от него, как по воде. Круги шагают 2 раза в секунду (12 шагов за цикл), между шагами кадр не меняется.",
    fps: 8,
    draw(c, t, S, m) {
      const BG = "#0B0714", RING = "#E0436A", BAR = "#F6E9EE";
      const CX = 120, CY = 96;
      clear(c, BG);
      for (let i = 0; i < 3; i++) {
        const k = Math.floor((((t / 6000) + i / 3) % 1) * 12) / 12, r = 58 + Math.round(k * 48); // 12 шагов за цикл — плитки меняются 2 раза в секунду
        c.globalAlpha = (1 - k) * 0.55; c.strokeStyle = RING; c.lineWidth = 2;
        c.beginPath(); c.arc(CX, CY, r, 0, TAU); c.stroke();
      }
      c.globalAlpha = 1; c.fillStyle = RING; c.beginPath(); c.arc(CX, CY, 54, 0, TAU); c.fill();
      c.fillStyle = BAR; rrect(c, CX - 34, CY - 8, 68, 16, 8); c.fill();
      const ev = events(S).find((e) => e.start > S.now);
      text(c, "не беспокоить", 120, 196, FS(28), P.bone);
      text(c, ev ? `до ${ev.at}` : "до конца дня", 120, 224, F(600, 17), "#B9A3B0");
    },
  });

  // ───────────── 12. Лава-лампа ─────────────
  SCENES.push({
    id: "lava", group: G.amb, name: "Лава-лампа",
    desc: "Метаболы на сетке 80×80, увеличенной в 3 раза со сглаживанием: капли всплывают, сливаются и рвутся. Четыре плоских уровня цвета — без полос RGB565. ~130 плиток/кадр — JPEG 12–15 fps.",
    fps: 15,
    draw(c, t, S, m) {
      const N = 80, PAL = [[18, 4, 28], [52, 10, 54], [190, 36, 78], [255, 84, 82], [255, 170, 70]];
      if (!m.img) { [m.cv, m.cx] = buf(N, N); m.img = m.cx.createImageData(N, N); }
      const s = t / 1000, B = [];
      for (let i = 0; i < 7; i++) {
        const ax = 0.07 + rnd(i) * 0.08, ay = 0.05 + rnd(i + 11) * 0.06;
        B.push([40 + 26 * Math.sin(s * ax * TAU / 3 + i * 2.1), 40 + 36 * Math.sin(s * ay * TAU / 3 + i * 1.3), (5 + rnd(i + 4) * 4) * (1 + 0.15 * Math.sin(s * 0.9 + i))]);
      }
      const d = m.img.data;
      for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
        let f = 0;
        for (const [bx, by, r] of B) { const dx = x - bx, dy = y - by; f += (r * r) / (dx * dx + dy * dy + 1); }
        const lv = f < 0.5 ? 0 : f < 0.85 ? 1 : f < 1 ? 2 : f < 2.6 ? 3 : 4, col = PAL[lv], o = (y * N + x) * 4;
        d[o] = col[0]; d[o + 1] = col[1]; d[o + 2] = col[2]; d[o + 3] = 255;
      }
      m.cx.putImageData(m.img, 0, 0);
      c.imageSmoothingEnabled = true; c.imageSmoothingQuality = "high"; c.drawImage(m.cv, 0, 0, 240, 240);
    },
  });

  // ───────────── 13. Варп по сети ─────────────
  SCENES.push({
    id: "warp", group: G.amb, name: "Варп",
    desc: "Полёт сквозь звёзды; скорость — входящий трафик сети (качаешь — летишь быстрее). ~170 плиток/кадр — только JPEG 20–25 fps; на чёрном фоне сжимается хорошо.",
    fps: 25,
    draw(c, t, S, m) {
      const dt = dtOf(m, t), COLS = [P.bone, P.bone, P.bone, P.bone, P.cyan, "#B8A6FF", P.amber];
      if (!m.st) m.st = Array.from({ length: 200 }, (_, i) => ({ x: rnd(i) * 2 - 1, y: rnd(i + 500) * 2 - 1, z: rnd(i + 900), c: COLS[i % COLS.length] }));
      m.v ??= 0.2; m.v = lerp(m.v, 0.12 + clamp(S.sensors.netDown / 10, 0, 1) * 0.9, dt * 1.5);
      const cx = 120 + 10 * Math.sin(t / 4000), cy = 120 + 8 * Math.cos(t / 5300);
      clear(c);
      c.lineCap = "round";
      for (const p of m.st) {
        const z0 = p.z; p.z -= m.v * dt;
        if (p.z < 0.03) { p.x = Math.random() * 2 - 1; p.y = Math.random() * 2 - 1; p.z = 1; continue; }
        const z1 = Math.min(1, p.z + m.v * 0.09);
        const x0 = cx + (p.x / p.z) * 70, y0 = cy + (p.y / p.z) * 70, x1 = cx + (p.x / z1) * 70, y1 = cy + (p.y / z1) * 70;
        if (x0 < -10 || x0 > 250 || y0 < -10 || y0 > 250) { p.z = 0; continue; }
        c.globalAlpha = clamp(1.2 - p.z, 0.15, 1); c.strokeStyle = p.c; c.lineWidth = 0.6 + (1 - p.z) * 2.6;
        c.beginPath(); c.moveTo(x1, y1); c.lineTo(x0 + 0.01, y0); c.stroke();
        void z0;
      }
      c.globalAlpha = 1; c.lineCap = "butt";
    },
  });

  // ───────────── 14. Дыхание «квадрат» ─────────────
  SCENES.push({
    id: "breathe", group: G.amb, name: "Дыхание квадратом",
    desc: "Дыхание 4-4-4-4 для фокуса: точка обходит квадрат экрана (каждая сторона — 4 с), круг в центре растёт на вдохе и сдувается на выдохе. Меняются кромка круга и точка: ~50 плиток/кадр, 20 fps.",
    fps: 20,
    draw(c, t, S, m) {
      const SIDE = 4000, CYC = SIDE * 4, IN = 14, L = 240 - IN * 2;
      const TRACK = "#14262A", LIT = "#6FD6C8", SMALL = "#123E44", BIG = "#2A8C86";
      const p = t % CYC, ph = Math.floor(p / SIDE), k = (p % SIDE) / SIDE;
      const WORDS = ["вдох", "задержка", "выдох", "задержка"];
      clear(c);
      // путь: снизу-слева вверх → вправо → вниз → влево
      const pt = (ph, k) => [[IN, IN + L * (1 - k)], [IN + L * k, IN], [IN + L, IN + L * k], [IN + L * (1 - k), IN + L]][ph];
      c.lineWidth = 4; c.strokeStyle = TRACK; c.strokeRect(IN, IN, L, L);
      c.strokeStyle = LIT; c.lineCap = "round"; c.beginPath();
      const [sx, sy] = pt(ph, 0), [ex, ey] = pt(ph, k); c.moveTo(sx, sy); c.lineTo(ex, ey); c.stroke(); c.lineCap = "butt";
      c.globalAlpha = 0.3; c.fillStyle = LIT; c.beginPath(); c.arc(ex, ey, 11, 0, TAU); c.fill();
      c.globalAlpha = 1; c.fillStyle = "#E9FFFB"; c.beginPath(); c.arc(ex, ey, 6, 0, TAU); c.fill();
      const e = ease(k), rr = [lerp(34, 80, e), 80, lerp(80, 34, e), 34][ph], q = (rr - 34) / 46;
      c.fillStyle = mix(SMALL, BIG, q); c.beginPath(); c.arc(120, 120, rr, 0, TAU); c.fill();
      if (ph === 1 || ph === 3) { c.strokeStyle = LIT; c.globalAlpha = 0.5 + 0.5 * Math.sin(t / 300); c.lineWidth = 2; c.beginPath(); c.arc(120, 120, rr + 6, 0, TAU); c.stroke(); c.globalAlpha = 1; }
      text(c, WORDS[ph], 120, 126, FS(ph % 2 ? 24 : 30), "#E9FFFB", "center", "middle");
      const sec = Math.floor(k * 4);
      for (let i = 0; i < 4; i++) { c.fillStyle = i <= sec ? "#E9FFFB" : "#3B6E70"; c.beginPath(); c.arc(102 + i * 12, 150, 3, 0, TAU); c.fill(); }
    },
  });

  // ───────────── 15. Камин ─────────────
  SCENES.push({
    id: "fire", group: G.amb, name: "Камин",
    desc: "Классический «огонь» из Doom на сетке 80×80 (пиксель 3×3, без сглаживания) с поленьями и искрами; пламя дышит медленной волной. ~155 плиток/кадр — JPEG 20 fps, верх чёрный.",
    fps: 24,
    draw(c, t, S, m) {
      const N = 80;
      const PAL = [0, 0, 0, 31, 7, 7, 47, 15, 7, 71, 15, 7, 87, 23, 7, 103, 31, 7, 119, 31, 7, 143, 39, 7, 159, 47, 7, 175, 63, 7, 191, 71, 7, 199, 71, 7, 223, 79, 7, 223, 87, 7, 223, 87, 7, 215, 95, 7, 215, 95, 7, 215, 103, 15, 207, 111, 15, 207, 119, 15, 207, 127, 15, 207, 135, 23, 199, 135, 23, 199, 143, 23, 199, 151, 31, 191, 159, 31, 191, 159, 31, 191, 167, 39, 191, 167, 39, 191, 175, 47, 183, 175, 47, 183, 183, 47, 183, 183, 55, 207, 207, 111, 223, 223, 159, 239, 239, 199, 255, 255, 255];
      if (!m.f) { m.f = new Uint8Array(N * N); [m.cv, m.cx] = buf(N, N); m.img = m.cx.createImageData(N, N); m.sp = []; }
      const f = m.f, breath = 0.72 + 0.12 * Math.sin(t / 1300) + 0.05 * Math.sin(t / 370);
      for (let x = 0; x < N; x++) { const edge = Math.min(x, N - 1 - x) / 14; f[(N - 1) * N + x] = Math.random() < 0.9 * Math.min(1, edge) ? 36 : 24 + ((Math.random() * 12) | 0); }
      for (let x = 0; x < N; x++) for (let y = 1; y < N; y++) {
        const src = y * N + x, v = f[src];
        if (v === 0) { f[src - N] = 0; continue; }
        const r = (Math.random() * 3.3) | 0, dst = src - N - r + 1;
        if (dst >= 0) f[dst] = Math.max(0, v - (Math.random() < breath ? 1 : 0) - (y < 26 ? 1 : 0));
      }
      const d = m.img.data;
      for (let i = 0; i < N * N; i++) { const p = f[i] * 3; d[i * 4] = PAL[p]; d[i * 4 + 1] = PAL[p + 1]; d[i * 4 + 2] = PAL[p + 2]; d[i * 4 + 3] = 255; }
      m.cx.putImageData(m.img, 0, 0);
      clear(c); c.imageSmoothingEnabled = false; c.drawImage(m.cv, 0, 6, 240, 240);
      // поленья
      c.fillStyle = "#1A0D07"; c.save(); c.translate(120, 228); c.rotate(-0.12); rrect(c, -100, -10, 140, 20, 9); c.fill(); c.restore();
      c.save(); c.translate(120, 230); c.rotate(0.14); rrect(c, -40, -11, 140, 22, 10); c.fill(); c.restore();
      c.fillStyle = "#3A1A0C"; c.beginPath(); c.arc(40, 238, 9, 0, TAU); c.arc(206, 238, 9, 0, TAU); c.fill();
      // искры
      if (Math.random() < 0.35) m.sp.push({ x: 70 + Math.random() * 100, y: 200, vx: (Math.random() - 0.5) * 30, vy: -60 - Math.random() * 70, l: 1 });
      const dt = dtOf(m, t);
      m.sp = m.sp.filter((s) => (s.l -= dt * 0.7) > 0);
      for (const s of m.sp) { s.x += (s.vx + Math.sin(t / 200 + s.y / 20) * 20) * dt; s.y += s.vy * dt; c.globalAlpha = s.l; c.fillStyle = s.l > 0.5 ? "#FFE08A" : "#FF8A2A"; c.fillRect(s.x | 0, s.y | 0, 3, 3); }
      c.globalAlpha = 1;
    },
  });

  // ───────────── 16. Питомец ─────────────
  SCENES.push({
    id: "pet", group: G.amb, name: "Питомец",
    desc: "Пиксельный зверёк у окна. Ночью спит (летят «з»), при нагрузке ЦП ≥ 50% пыхтит и потеет, иначе моргает, смотрит по сторонам и иногда подпрыгивает; за окном небо по времени суток. В среднем ~10 плиток/кадр, прыжок — до 65.",
    fps: 15,
    draw(c, t, S, m) {
      const CELL = 6, WALL = "#17121F", FLOOR = "#231B2C", FRAME = "#3E3654", LINE = "#2A1A10";
      const now = S.now, h = hoursOf(now), sun = sunHours(now), cpu = S.sensors.cpu;
      const sleep = h >= 23 || h < 7, hot = !sleep && cpu >= 50;
      const BODY = hot ? "#FF8A57" : sleep ? "#D8A64C" : "#F5BE4F", BELLY = hot ? "#FFC7A6" : "#FFE6AE", CHEEK = "#FF6F91";
      clear(c, WALL);
      c.fillStyle = FLOOR; c.fillRect(0, 192, 240, 48);
      // окно
      const dusk = Math.abs(h - sun.rise) < 0.7 || Math.abs(h - sun.set) < 0.7, day = h > sun.rise && h < sun.set;
      const SKY = dusk ? "#5B3A6E" : day ? "#3D78B0" : "#0A1030";
      c.fillStyle = FRAME; c.fillRect(134, 22, 92, 80);
      c.fillStyle = SKY; c.fillRect(140, 28, 80, 68);
      if (!day || dusk) { c.fillStyle = "#E8E0C8"; for (let i = 0; i < 6; i++) if (Math.sin(t / 600 + i * 2) > -0.3) c.fillRect(146 + ((rnd(i) * 68) | 0), 32 + ((rnd(i + 3) * 40) | 0), 2, 2); }
      if (day && !dusk) { c.fillStyle = "#FFD36B"; c.beginPath(); c.arc(198, 48, 10, 0, TAU); c.fill(); c.fillStyle = "#DCE8F4"; const cx = 140 + ((t / 400) % 110) - 20; c.beginPath(); c.arc(cx, 76, 8, 0, TAU); c.arc(cx + 10, 72, 10, 0, TAU); c.arc(cx + 21, 77, 7, 0, TAU); c.fill(); }
      else if (dusk) { c.save(); c.beginPath(); c.rect(140, 28, 80, 68); c.clip(); c.fillStyle = "#FF9E5A"; c.beginPath(); c.arc(166, 94, 14, 0, TAU); c.fill(); c.restore(); }
      else { c.fillStyle = "#EDE6D6"; c.beginPath(); c.arc(196, 46, 9, 0, TAU); c.fill(); c.fillStyle = SKY; c.beginPath(); c.arc(201, 42, 8, 0, TAU); c.fill(); }
      c.fillStyle = FRAME; c.fillRect(178, 28, 4, 68); c.fillRect(140, 60, 80, 4);
      c.fillStyle = "#2E2540"; c.fillRect(128, 102, 104, 6);
      // поза
      const brP = sleep ? 1800 : hot ? 260 : 1000, br = Math.sin(t / brP) > 0.35 ? 1 : 0;
      let hop = 0;
      if (!sleep && !hot) { const hp = (t % 8000) / 8000; if (hp > 0.92) hop = -Math.round((Math.sin(((hp - 0.92) / 0.08) * Math.PI) * 30) / CELL) * CELL; }
      const rx = 8 + (hop ? 0 : br ? 0 : 0), ry = 6 + (hop ? 1 : 0) - (sleep ? 1 : 0) + (br && !hop ? 0 : 0);
      const rxe = rx + (br && !hop ? 1 : 0), rye = ry - (br && !hop ? 1 : 0) + 1;
      const cx = 90, floorY = 194, cyc = floorY - rye * CELL + hop;
      const inside = (gx, gy) => {
        const x = gx + 0.5, y = gy + 0.5;
        if ((x * x) / (rxe * rxe) + (y * y) / (rye * rye) <= 1) return true;
        if (sleep) return false; // уши прижаты во сне
        for (const e of [-rxe * 0.55, rxe * 0.55]) { const dx = Math.abs(x - e); if (y < -rye * 0.5 && y > -rye - 2.6 + dx * 1.7 && dx < 2) return true; }
        return false;
      };
      // тень
      c.fillStyle = "#130E18"; c.beginPath(); c.ellipse(cx, floorY + 2, (rxe + 1) * CELL - (hop ? 10 : 0), 6, 0, 0, TAU); c.fill();
      const cell = (gx, gy, col) => { c.fillStyle = col; c.fillRect(cx + gx * CELL, cyc + gy * CELL, CELL, CELL); };
      for (let gy = -rye - 4; gy <= rye; gy++) for (let gx = -rxe - 1; gx <= rxe; gx++) {
        if (!inside(gx, gy)) continue;
        const edge = !inside(gx - 1, gy) || !inside(gx + 1, gy) || !inside(gx, gy - 1) || !inside(gx, gy + 1);
        const bx = (gx + 0.5) / (rxe * 0.6), by = (gy + 0.5 - rye * 0.45) / (rye * 0.5);
        cell(gx, gy, edge ? LINE : bx * bx + by * by <= 1 ? BELLY : BODY);
      }
      // лицо
      const look = sleep || hot ? 0 : [0, 0, 1, 1, 0, -1, 0, 0][Math.floor(t / 1400) % 8];
      const blink = !sleep && (t % 3900) < 150;
      for (const ex of [-4, 2]) {
        const gx = ex + look;
        if (sleep) { cell(gx, -1, LINE); cell(gx + 1, -1, LINE); }
        else if (blink || hot) { cell(gx, -1, LINE); cell(gx + 1, -1, LINE); if (hot) cell(ex === -4 ? gx + 1 : gx, -2, LINE); }
        else { cell(gx, -2, LINE); cell(gx, -1, LINE); c.fillStyle = "#fff"; c.fillRect(cx + gx * CELL + 1, cyc - 2 * CELL + 1, 2, 2); }
      }
      cell(-6 + look, 0, CHEEK); cell(5 + look, 0, CHEEK);
      if (hot) { cell(-1 + look, 0, LINE); cell(0 + look, 0, LINE); cell(-1 + look, 1, LINE); cell(0 + look, 1, CHEEK); }
      else if (!sleep) { cell(-1 + look, 1, LINE); cell(0 + look, 1, LINE); }
      // эффекты
      if (sleep) for (let i = 0; i < 3; i++) {
        const k = ((t / 2400) + i / 3) % 1;
        c.globalAlpha = 1 - k; text(c, "з", cx + 24 + k * 18 + Math.sin(k * 6) * 5, cyc - 34 - k * 64, FS(16 + k * 14), P.bone); c.globalAlpha = 1;
      }
      if (hot) {
        const k = (t / 900) % 1, x = cx + rxe * CELL - 2, y = cyc - 16 + k * 28;
        c.globalAlpha = 1 - k * 0.6; c.fillStyle = P.cyan; c.beginPath(); c.arc(x, y, 4, 0, TAU); c.fill(); c.beginPath(); c.moveTo(x - 4, y - 1); c.lineTo(x, y - 9); c.lineTo(x + 4, y - 1); c.fill();
        for (let i = 0; i < 2; i++) { const q = ((t / 1100) + i / 2) % 1; c.globalAlpha = (1 - q) * 0.6; c.fillStyle = "#C9C2D6"; c.beginPath(); c.arc(cx - 30 - q * 20, cyc - 30 - q * 40, 5 + q * 8, 0, TAU); c.fill(); }
        c.globalAlpha = 1;
      }
      const status = sleep ? "спит" : hot ? `пыхтит: процессор ${Math.round(cpu)}%` : day ? "смотрит в окно" : "скучает";
      text(c, status, 14, 228, FS(18), "#BFB4CF", "left");
    },
  });

  // ───────────── Переходы ─────────────
  // Две «сцены»-источника и общий цикл: показ 2,6 с → переход 1 с → показ → обратный переход
  function srcClock(x, S) {
    clear(x); const n = S.now;
    text(x, `${pad2(n.getHours())}:${pad2(n.getMinutes())}`, 120, 132, F(700, 84), P.bone);
    text(x, `${WD[n.getDay()]}, ${n.getDate()} ${MON[n.getMonth()]}`, 120, 172, FS(19), P.amber);
  }
  function srcWeather(x, S) {
    clear(x, "#0E2236"); const w = S.weather;
    x.strokeStyle = "#BFE6F7"; x.lineWidth = 3; x.lineCap = "round";
    for (let i = 0; i < 6; i++) { const a = i * Math.PI / 3, cx = 120, cy = 62, r = 26; x.beginPath(); x.moveTo(cx, cy); x.lineTo(cx + Math.cos(a) * r, cy + Math.sin(a) * r); x.stroke(); const bx = cx + Math.cos(a) * r * 0.6, by = cy + Math.sin(a) * r * 0.6; for (const s of [-1, 1]) { x.beginPath(); x.moveTo(bx, by); x.lineTo(bx + Math.cos(a + s * 0.8) * 9, by + Math.sin(a + s * 0.8) * 9); x.stroke(); } }
    x.lineCap = "butt";
    text(x, fmtT(w.temp), 120, 172, F(300, 88), P.bone);
    text(x, `${WX_RU[wxKind(w.code)]}, ${w.city}`, 120, 210, FS(20), P.cyan);
  }
  function trCycle(t, S, m, HOLD = 2600, TR = 1000) {
    if (!m.A) { [m.A, m.a] = buf(240, 240); [m.B, m.b] = buf(240, 240); }
    srcClock(m.a, S); srcWeather(m.b, S);
    const per = 2 * (HOLD + TR), p = t % per, n = Math.floor(t / per) * 2;
    if (p < HOLD) return { from: m.A, to: m.B, k: 0, id: n };
    if (p < HOLD + TR) return { from: m.A, to: m.B, k: (p - HOLD) / TR, id: n };
    if (p < 2 * HOLD + TR) return { from: m.B, to: m.A, k: 0, id: n + 1 };
    return { from: m.B, to: m.A, k: (p - 2 * HOLD - TR) / TR, id: n + 1 };
  }

  SCENES.push({
    id: "tr-blinds", group: G.tr, name: "Жалюзи",
    desc: "10 горизонтальных ламелей переворачиваются волной сверху вниз, на ребре — затенение. Пик ~180 плиток ~1 с: переход слать JPEG, затем один RAW-кадр без потерь.",
    fps: 30,
    draw(c, t, S, m) {
      const { from, to, k } = trCycle(t, S, m), N = 10, SH = 24;
      if (k === 0) { c.drawImage(from, 0, 0); return; }
      clear(c);
      for (let i = 0; i < N; i++) {
        const q = clamp((k - (i / N) * 0.5) / 0.5, 0, 1), th = ease(q) * Math.PI, cs = Math.cos(th);
        const src = cs >= 0 ? from : to, hh = Math.max(1, Math.abs(cs) * SH), y = i * SH + (SH - hh) / 2;
        c.drawImage(src, 0, i * SH, 240, SH, 0, y, 240, hh);
        c.globalAlpha = Math.sin(th) * 0.65; c.fillStyle = P.bg; c.fillRect(0, y, 240, hh); c.globalAlpha = 1;
        if (q > 0 && q < 1) { c.fillStyle = "#5A6270"; c.fillRect(0, Math.round(y), 240, 1); }
      }
    },
  });

  SCENES.push({
    id: "tr-bayer", group: G.tr, name: "Растворение по Байеру",
    desc: "Пиксели сменяются по матрице Байера 8×8 (зерно 2 px) — родное для дизера RGB565; только что сменившиеся вспыхивают янтарём. Весь кадр ~1 с, затем без потерь.",
    fps: 30,
    draw(c, t, S, m) {
      const { from, to, k } = trCycle(t, S, m);
      if (k === 0) { c.drawImage(from, 0, 0); return; }
      if (!m.bm) { // матрица Байера 8×8
        const b = [0, 32, 8, 40, 2, 34, 10, 42, 48, 16, 56, 24, 50, 18, 58, 26, 12, 44, 4, 36, 14, 46, 6, 38, 60, 28, 52, 20, 62, 30, 54, 22, 3, 35, 11, 43, 1, 33, 9, 41, 51, 19, 59, 27, 49, 17, 57, 25, 15, 47, 7, 39, 13, 45, 5, 37, 63, 31, 55, 23, 61, 29, 53, 21];
        m.bm = b.map((v) => (v + 0.5) / 64); m.out = c.createImageData(240, 240);
      }
      const A = from.getContext("2d").getImageData(0, 0, 240, 240).data, B = to.getContext("2d").getImageData(0, 0, 240, 240).data, O = m.out.data;
      const kk = k * 1.08;
      for (let y = 0; y < 240; y++) for (let x = 0; x < 240; x++) {
        const th = m.bm[((y >> 1) & 7) * 8 + ((x >> 1) & 7)], i = (y * 240 + x) * 4;
        if (th < kk - 0.04) { O[i] = B[i]; O[i + 1] = B[i + 1]; O[i + 2] = B[i + 2]; }
        else if (th < kk) { O[i] = (B[i] + 255) >> 1; O[i + 1] = (B[i + 1] + 166) >> 1; O[i + 2] = B[i + 2] >> 1; }
        else { O[i] = A[i]; O[i + 1] = A[i + 1]; O[i + 2] = A[i + 2]; }
        O[i + 3] = 255;
      }
      c.putImageData(m.out, 0, 0);
    },
  });

  SCENES.push({
    id: "tr-tiles", group: G.tr, name: "Плиточная волна",
    desc: "Переход идёт ровно по сетке передачи 16×16: плитки раскрываются из центра диагональной волной. За кадр меняется только фронт волны (в среднем по циклу ~17 плиток) — переход можно слать в RAW565 без JPEG.",
    fps: 30,
    draw(c, t, S, m) {
      const { from, to, k } = trCycle(t, S, m);
      c.drawImage(from, 0, 0);
      if (k === 0) return;
      for (let ty = 0; ty < 15; ty++) for (let tx = 0; tx < 15; tx++) {
        const dl = ((tx + ty) / 28) * 0.62 + rnd(tx * 31 + ty) * 0.1, q = clamp((k - dl) / 0.26, 0, 1);
        if (q <= 0) continue;
        const s = q >= 1 ? 16 : Math.max(2, Math.round((easeOut(q) * 16) / 2) * 2), o = (16 - s) / 2, x = tx * 16 + o, y = ty * 16 + o;
        c.drawImage(to, x, y, s, s, x, y, s, s);
        if (q < 1) { c.globalAlpha = 1 - q; c.strokeStyle = P.amber; c.lineWidth = 1; c.strokeRect(x + 0.5, y + 0.5, s - 1, s - 1); c.globalAlpha = 1; }
      }
    },
  });

  SCENES.push({
    id: "tr-cube", group: G.tr, name: "Куб",
    desc: "Сцены — грани куба: поворот на 90° с перспективой и затенением дальней грани. Весь кадр ~1 с — JPEG на время поворота.",
    fps: 30,
    draw(c, t, S, m) {
      const { from, to, k } = trCycle(t, S, m, 2600, 900);
      if (k === 0) { c.drawImage(from, 0, 0); return; }
      clear(c);
      const th = ease(k) * Math.PI / 2, s = 120, D = 380, N = 60, cs = Math.cos(th), sn = Math.sin(th);
      const proj = (x, z) => { const X = x * cs + z * sn, Z = -x * sn + z * cs, sc = D / (Z + s + D); return [120 + X * sc, sc]; };
      const face = (img, pt, light) => {
        for (let j = 0; j < N; j++) {
          const u0 = j / N, u1 = (j + 1) / N, [x0, s0] = pt(u0), [x1, s1] = pt(u1);
          if (x1 <= x0) continue;
          const hh = 240 * (s0 + s1) / 2;
          c.drawImage(img, u0 * 240, 0, 240 / N, 240, x0, 120 - hh / 2, x1 - x0 + 0.6, hh);
          if (light < 1) { c.globalAlpha = (1 - light) * 0.75; c.fillStyle = P.bg; c.fillRect(x0, 120 - hh / 2, x1 - x0 + 0.6, hh); c.globalAlpha = 1; }
        }
      };
      face(from, (u) => proj(-s + 2 * s * u, -s), cs);
      face(to, (u) => proj(s, -s + 2 * s * u), sn);
    },
  });

  SCENES.push({
    id: "tr-dust", group: G.tr, name: "Пиксельная пыль",
    desc: "Старая сцена рассыпается на 3600 «пылинок» 4×4, ветер уносит их слева направо и вверх, открывая новую. Весь кадр ~1,2 с — JPEG.",
    fps: 30,
    draw(c, t, S, m) {
      const { from, to, k, id } = trCycle(t, S, m, 2600, 1300), B = 4, N = 60;
      if (k === 0) { c.drawImage(from, 0, 0); return; }
      if (m.did !== id) { // снимок старой сцены в момент начала
        m.did = id; const d = from.getContext("2d").getImageData(0, 0, 240, 240).data; m.pp = [];
        for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
          const i = ((y * B + 2) * 240 + x * B + 2) * 4;
          m.pp.push({ x: x * B, y: y * B, c: `rgb(${d[i]},${d[i + 1]},${d[i + 2]})`, dl: (x / N) * 0.5 + rnd(x * 7 + y * 131) * 0.18, r: rnd(x * 3 + y * 17) });
        }
      }
      c.drawImage(to, 0, 0);
      const keep = new Path2D(); // ещё не сорвавшиеся блоки — исходная картинка без пикселизации
      for (const p of m.pp) if (k <= p.dl) keep.rect(p.x, p.y, B, B);
      c.save(); c.clip(keep); c.drawImage(from, 0, 0); c.restore();
      for (const p of m.pp) {
        const q = (k - p.dl) / 0.45;
        if (q <= 0 || q >= 1) continue;
        const e = q * q, sz = B * (1 - q * 0.7);
        c.globalAlpha = 1 - q; c.fillStyle = p.c;
        c.fillRect(p.x + e * 220 + Math.sin(q * 6 + p.r * 9) * 10, p.y - e * (40 + p.r * 80) + Math.cos(q * 5 + p.r * 7) * 6, sz, sz);
      }
      c.globalAlpha = 1;
    },
  });
})();
