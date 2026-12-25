// «Сейчас играет», «Уведомления» и «Уведомления поверх» — живые версии для ST7789 240×240 с высоким fps.
// Перенос в web/scenes.js: хелперы из начала IIFE — в общий раздел; draw(ctx, t, S, mem) →
// draw(c, st, p, th, W, H, mem), где t — из mem/performance.now(), а PAL каждой сцены — из темы и params скина.
(() => {
  "use strict";
  const W = 240, H = 240, TAU = Math.PI * 2;
  const SANS = 'system-ui, -apple-system, "Segoe UI", Roboto, sans-serif';
  const SERIF = 'Georgia, "Times New Roman", serif';

  // ---------- общие хелперы ----------
  const clamp = (v, a = 0, b = 1) => Math.max(a, Math.min(b, v));
  const lerp = (a, b, k) => a + (b - a) * k;
  const ease = {
    out3: (k) => 1 - Math.pow(1 - clamp(k), 3),
    in3: (k) => Math.pow(clamp(k), 3),
    inOut: (k) => { k = clamp(k); return k < 0.5 ? 4 * k * k * k : 1 - Math.pow(-2 * k + 2, 3) / 2; },
    back: (k) => { k = clamp(k); const c = 1.4; return 1 + (c + 1) * Math.pow(k - 1, 3) + c * Math.pow(k - 1, 2); },
  };
  /** Затухающая пружина 0→1 (нулевая начальная скорость); ровно 1, когда колебания < 0.4% — кадр замирает и не стоит трафика. */
  const spring = (ms, f = 2.2, z = 0.38) => {
    if (ms <= 0) return 0;
    const s = ms / 1000, e = Math.exp(-z * f * TAU * s);
    if (e < 0.004) return 1;
    const wd = f * TAU * Math.sqrt(1 - z * z);
    return 1 - e * (Math.cos(wd * s) + (z / Math.sqrt(1 - z * z)) * Math.sin(wd * s));
  };
  /** Отскок вокруг 0 — «глоток» значка при +1. */
  const bounce = (ms, dur = 900) => (ms < 0 || ms > dur ? 0 : Math.exp(-ms / 200) * Math.sin((ms / 1000) * TAU * 3));

  const rgb = (h) => { h = h.replace("#", ""); if (h.length === 3) h = [...h].map((x) => x + x).join(""); const n = parseInt(h, 16); return [(n >> 16) & 255, (n >> 8) & 255, n & 255]; };
  const hex = (a) => "#" + a.map((v) => Math.round(clamp(v, 0, 255)).toString(16).padStart(2, "0")).join("");
  const mix = (a, b, k) => { const A = rgb(a), B = rgb(b); return hex(A.map((v, i) => v + (B[i] - v) * k)); };
  const rgba = (h, a) => { const [r, g, b] = rgb(h); return `rgba(${r},${g},${b},${clamp(a)})`; };
  /** Цвет из обложки, поднятый до читаемого на чёрном (тёмный фиолетовый/синий высветляем сильнее). */
  const readable = (h, min = 0.55) => { const [r, g, b] = rgb(h), L = (0.2126 * r + 0.7152 * g + 0.0722 * b) / 255; return L >= min ? h : mix(h, "#ffffff", (min - L) / (1 - L)); };

  const font = (c, px, w = 600, fam = SANS) => { c.font = `${w} ${Math.round(px)}px ${fam}`; };
  const circle = (c, x, y, r) => { c.beginPath(); c.arc(x, y, Math.max(0, r), 0, TAU); };
  const rr = (c, x, y, w, h, r) => { c.beginPath(); c.roundRect(x, y, w, h, Math.max(0, Math.min(r, w / 2, h / 2))); };
  const ellipsize = (c, s, w) => {
    s = String(s);
    if (c.measureText(s).width <= w) return s;
    let lo = 0, hi = s.length;
    while (lo < hi) { const m = (lo + hi + 1) >> 1; if (c.measureText(s.slice(0, m) + "…").width <= w) lo = m; else hi = m - 1; }
    return s.slice(0, lo).trimEnd() + "…";
  };
  /** Перенос по словам; не влезло в max строк — многоточие в последней. */
  const wrap = (c, text, w, max = 9) => {
    const words = String(text).split(/\s+/).filter(Boolean), lines = [];
    let cur = "";
    for (let i = 0; i < words.length; i++) {
      const s = cur ? cur + " " + words[i] : words[i];
      if (!cur || c.measureText(s).width <= w) { cur = s; continue; }
      lines.push(cur); cur = words[i];
      if (lines.length === max) { lines[max - 1] = ellipsize(c, lines[max - 1] + " " + words.slice(i).join(" "), w); return lines; }
    }
    if (cur) lines.push(ellipsize(c, cur, w));
    return lines;
  };
  /** Бегущая строка: помещается — стоит (выравнивание center/left); нет — пауза 2.5 с, затем едет 26 px/с по кругу. */
  const marquee = (c, s, x, y, w, t, o = {}) => {
    const speed = o.speed ?? 26, gap = o.gap ?? 44, pause = o.pause ?? 2500, tw = c.measureText(s).width;
    c.save(); c.textAlign = "left";
    if (tw <= w) { c.fillText(s, Math.round(o.center ? x + (w - tw) / 2 : x), y); c.restore(); return; }
    const cyc = ((tw + gap) / speed) * 1000 + pause, k = t % cyc, off = k < pause ? 0 : Math.round(((k - pause) / 1000) * speed);
    c.beginPath(); c.rect(x, y - 40, w, 56); c.clip();
    c.fillText(s, x - off, y); c.fillText(s, x - off + tw + gap, y);
    if (o.bg) {  // края растворяются в сплошном фоне
      const g = c.createLinearGradient(x + w - 16, 0, x + w, 0); g.addColorStop(0, rgba(o.bg, 0)); g.addColorStop(1, o.bg);
      c.fillStyle = g; c.fillRect(x + w - 16, y - 40, 16, 56);
      if (off > 0) { const g2 = c.createLinearGradient(x, 0, x + 12, 0); g2.addColorStop(0, o.bg); g2.addColorStop(1, rgba(o.bg, 0)); c.fillStyle = g2; c.fillRect(x, y - 40, 12, 56); }
    }
    c.restore();
  };
  const fmtTime = (ms) => { const s = Math.floor(ms / 1000); return `${Math.floor(s / 60)}:${String(s % 60).padStart(2, "0")}`; };
  const agoText = (ms) => (ms < 60000 ? "сейчас" : ms < 3600000 ? `${Math.floor(ms / 60000)} мин` : `${Math.floor(ms / 3600000)} ч`);
  const hash = (s) => { let h = 7; for (const ch of String(s)) h = (h * 31 + ch.codePointAt(0)) | 0; return Math.abs(h); };
  const initials = (s) => { s = String(s).trim(); if (/^[#@]/.test(s)) return s[0]; const p = s.split(/\s+/); return ((p[0]?.[0] || "?") + (p[1]?.[0] || "")).toUpperCase(); };
  const isImportant = (n) => n.important || /срочно|важно|позвони|звонок|urgent/i.test(`${n.title} ${n.body}`);

  // Цвет человека — по имени (стабильный), цвет приложения — appColor: аватар отличим от значка.
  const PEOPLE = ["#d9604c", "#d99a2b", "#4fa866", "#3a91c9", "#8a74e0", "#c9579b", "#2fa596", "#b97f4f"];
  const personColor = (name) => PEOPLE[hash(name) % PEOPLE.length];
  /** Значок приложения: круг appColor с первой буквой (буква — только если круг ≥ 7 px). */
  const appGlyph = (c, n, x, y, r, cut) => {
    if (cut) { c.fillStyle = cut; circle(c, x, y, r + 2); c.fill(); }
    c.fillStyle = n.appColor; circle(c, x, y, r); c.fill();
    if (r >= 7) { font(c, r * 1.2, 800); c.fillStyle = "#fff"; c.textAlign = "center"; c.textBaseline = "middle"; c.fillText(n.app[0].toUpperCase(), x, y + 0.5); c.textBaseline = "alphabetic"; }
  };
  /** Аватар с инициалами и значком приложения в углу; scale — для «выпрыгивания». */
  const avatar = (c, n, x, y, r, o = {}) => {
    if (r <= 0.5) return;
    c.fillStyle = o.color || personColor(n.title); circle(c, x, y, r); c.fill();
    font(c, r * 0.78, 700); c.fillStyle = "#fff"; c.textAlign = "center"; c.textBaseline = "middle";
    c.fillText(initials(n.title), x, y + r * 0.04); c.textBaseline = "alphabetic";
    if (o.badge !== false) appGlyph(c, n, x + r * 0.72, y + r * 0.72, Math.max(5, r * 0.36), o.cut || "#000");
  };
  /** Расходящиеся кольца (важное): n колец за период. */
  const ripples = (c, x, y, r0, r1, t, period, n, col, lw = 2, a0 = 0.6) => {
    for (let i = 0; i < n; i++) {
      const k = (t / period + i / n) % 1;
      c.strokeStyle = rgba(col, (1 - k) * a0); c.lineWidth = lw;
      circle(c, x, y, r0 + (r1 - r0) * ease.out3(k)); c.stroke();
    }
  };
  /** Число «прокручивается» при смене: старое уезжает вверх, новое въезжает снизу. */
  const rollText = (c, from, to, k, x, y, h) => {
    k = ease.out3(k);
    if (k >= 1 || from === to) { c.fillText(to, x, y); return; }
    c.save(); c.beginPath(); c.rect(x - 200, y - h, 400, h * 1.35); c.clip();
    c.globalAlpha = 1 - k; c.fillText(from, x, y - h * k);
    c.globalAlpha = k; c.fillText(to, x, y + h * (1 - k));
    c.restore();
  };

  // Мок: доп. уведомления и треки (для смены трека, групп, важных)
  const EXTRA = [
    { app: "Telegram", appColor: "#2aabee", title: "Мама", body: "Позвони, как освободишься, это важно", ago: 30000, important: true },
    { app: "Календарь", appColor: "#34c759", title: "Созвон с командой", body: "Через 10 минут, в 18:00. Ссылка в описании", ago: 60000 },
    { app: "Slack", appColor: "#e01e5a", title: "Дима Орлов", body: "Глянешь ревью до вечера? Там немного, два файла", ago: 300000 },
  ];
  const pool = (S) => [...S.notes, ...EXTRA];
  const pick = (S, i) => { const p = pool(S); return p[((i % p.length) + p.length) % p.length]; };

  const makeCover = (cols, kind) => {
    const oc = new OffscreenCanvas(240, 240), x = oc.getContext("2d");
    const g = x.createLinearGradient(0, 0, 0, 240); g.addColorStop(0, cols[0]); g.addColorStop(1, cols[2]);
    x.fillStyle = g; x.fillRect(0, 0, 240, 240);
    if (kind === "waves") {
      x.strokeStyle = cols[1]; x.lineWidth = 6;
      for (let j = 0; j < 7; j++) { x.beginPath(); for (let i = 0; i <= 240; i += 6) x.lineTo(i, 70 + j * 22 + 12 * Math.sin(i / 26 + j)); x.stroke(); }
      x.fillStyle = "#fff"; x.font = "800 30px system-ui"; x.fillText("ПОЛЯРНАЯ", 18, 44);
    } else {
      x.fillStyle = cols[1];
      for (let i = 0; i < 6; i++) for (let j = 0; j < 6; j++) { x.beginPath(); x.arc(20 + i * 40, 20 + j * 40, 4 + ((i + j) % 3) * 4, 0, TAU); x.fill(); }
      x.fillStyle = "#111"; x.fillRect(30, 150, 180, 56); x.fillStyle = cols[1]; x.font = "800 34px system-ui"; x.fillText("ТРАМВАЙ", 40, 192);
    }
    return oc;
  };
  const TRACKS = [
    null,  // 0 — живой S.media
    { title: "Полярная станция", artist: "Северный ветер", album: "Сигналы", durationMs: 198000, pos0: 42000,
      coverColors: ["#0f8b8d", "#f2c14e", "#15324f"], cover: makeCover(["#0f8b8d", "#f2c14e", "#15324f"], "waves") },
    { title: "Ночной трамвай до самого конца маршрута", artist: "Огни города", album: "Последний рейс", durationMs: 276000, pos0: 15000,
      coverColors: ["#e4572e", "#ffc914", "#2e282a"], cover: makeCover(["#e4572e", "#ffc914", "#2e282a"], "dots") },
  ];

  // Фоны для «поверх»: условный кадр видео (меняется весь экран) и сцена «Часы» (почти статична)
  const bgVideo = (c, t) => {
    const s = t / 1000;
    const g = c.createLinearGradient(0, 0, 0, 180); g.addColorStop(0, "#1d2b5e"); g.addColorStop(0.55, "#b9507a"); g.addColorStop(1, "#f3a15a");
    c.fillStyle = g; c.fillRect(0, 0, W, H);
    c.fillStyle = "#ffd892"; circle(c, 158, 132 + 3 * Math.sin(s * 0.4), 24); c.fill();
    const layers = [["#8a4470", 22, 150, 7, 0.022], ["#542a5a", 18, 174, 16, 0.031], ["#24132f", 14, 204, 34, 0.05]];
    for (const [col, amp, base, sp, f] of layers) {
      const off = s * sp;
      c.fillStyle = col; c.beginPath(); c.moveTo(0, H);
      for (let x = 0; x <= W; x += 6) c.lineTo(x, base - amp * (0.6 * Math.sin((x + off) * f) + 0.4 * Math.sin((x + off) * f * 2.3 + 1)));
      c.lineTo(W, H); c.fill();
    }
    c.strokeStyle = "#2a1630"; c.lineWidth = 1.5;  // птицы
    for (let i = 0; i < 3; i++) { const bx = (s * 22 + i * 37) % 300 - 30, by = 60 + i * 9 + 3 * Math.sin(s * 3 + i); c.beginPath(); c.moveTo(bx - 5, by - 2); c.lineTo(bx, by); c.lineTo(bx + 5, by - 2); c.stroke(); }
  };
  const bgClock = (c, t, S) => {
    c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
    const d = S.now;
    font(c, 68, 250); c.fillStyle = "#f2f3f5"; c.textAlign = "center";
    c.fillText(`${String(d.getHours()).padStart(2, "0")}:${String(d.getMinutes()).padStart(2, "0")}`, 120, 96);
    font(c, 15, 500); c.fillStyle = "#8d939d";
    c.fillText(d.toLocaleDateString("ru-RU", { weekday: "long", day: "numeric", month: "long" }), 120, 124);
  };

  // ===================================================================================================
  // «СЕЙЧАС ИГРАЕТ»
  // ===================================================================================================

  // --- Аура обложки: живой фон из coverColors, обложка и текст неподвижны ---
  let drawAura;
  {
    const PAL = { bg: "#000000", fg: "#ffffff", muted: "#8f96a1", track: "#2b2e35", glow: 0.5 };
    drawAura = (c, t, S) => {
      const m = S.media, cols = m.coverColors, s = t / 1000, b = m.bands, bass = (b[0] + b[1] + b[2]) / 3;
      c.fillStyle = PAL.bg; c.fillRect(0, 0, W, H);
      c.save(); c.globalCompositeOperation = "lighter";
      const blobs = [[cols[0], 60, 60, 0.21, 0.17, 120], [cols[1], 182, 54, 0.15, 0.23, 108], [cols[2], 120, 128, 0.19, 0.13, 116], [cols[0], 200, 140, 0.12, 0.19, 96]];
      blobs.forEach(([col, x0, y0, fx, fy, r], i) => {
        const x = x0 + 40 * Math.sin(s * fx * 1.6 + i * 1.7), y = y0 + 26 * Math.cos(s * fy * 1.6 + i);
        const rad = r * (1 + 0.1 * bass), g = c.createRadialGradient(x, y, 0, x, y, rad);
        g.addColorStop(0, rgba(col, PAL.glow)); g.addColorStop(1, rgba(col, 0));
        c.fillStyle = g; c.fillRect(0, 0, W, 170);
      });
      c.restore();
      const f = c.createLinearGradient(0, 132, 0, 166); f.addColorStop(0, rgba(PAL.bg, 0)); f.addColorStop(1, PAL.bg);
      c.fillStyle = f; c.fillRect(0, 132, W, 40); c.fillStyle = PAL.bg; c.fillRect(0, 166, W, 74);
      // обложка с цветной тенью
      const X = 64, Y = 18, Sz = 112;
      c.save(); rr(c, X, Y, Sz, Sz, 10); c.shadowColor = rgba(cols[1], 0.75); c.shadowBlur = 26; c.fillStyle = "#000"; c.fill();
      c.shadowBlur = 0; c.clip(); c.drawImage(m.cover, X, Y, Sz, Sz); c.restore();
      // текст на сплошном чёрном
      font(c, 19, 700); c.fillStyle = PAL.fg; marquee(c, m.title, 14, 168, 212, t, { center: true, bg: PAL.bg });
      font(c, 15, 500); c.fillStyle = readable(cols[1], 0.6); marquee(c, m.artist, 14, 190, 212, t, { center: true, bg: PAL.bg });
      const p = m.positionMs / m.durationMs, x0 = 52, x1 = 188, y = 218;
      c.fillStyle = PAL.track; rr(c, x0, y - 1.5, x1 - x0, 3, 1.5); c.fill();
      c.fillStyle = readable(cols[0], 0.6); rr(c, x0, y - 1.5, Math.max(3, Math.round((x1 - x0) * p)), 3, 1.5); c.fill();
      font(c, 13, 500); c.fillStyle = PAL.muted;
      c.textAlign = "right"; c.fillText(fmtTime(m.positionMs), x0 - 8, y + 4.5);
      c.textAlign = "left"; c.fillText(fmtTime(m.durationMs), x1 + 8, y + 4.5);
    };
    SCENES.push({ id: "m-aura", group: "Сейчас играет", name: "Аура обложки", fps: 24, draw: drawAura,
      desc: "Верх экрана — медленная «лава» из трёх цветов обложки (coverColors), чуть дышит с басом; обложка, название и прогресс стоят. Трафик ~55% плиток (фон), нижняя треть с текстом не меняется — можно слать фон JPEG, текст RAW." });
  }

  // --- Винил: инерция мотора, неподвижный блик, тонарм = прогресс ---
  {
    const PAL = { vinyl: "#0e0e11", rim: "rgba(255,255,255,0.16)", groove: "rgba(255,255,255,0.045)", arm: "#c8ccd3", armDark: "#7d828c", fg: "#ffffff", muted: "#8f96a1" };
    const C = { x: 120, y: 96 }, R = 88, LBL = 33, P = { x: 206, y: 34 }, L = 100;
    const needleAt = (rn) => {  // точка на окружности пластинки радиуса rn на расстоянии L от оси тонарма
      const dx = C.x - P.x, dy = C.y - P.y, d = Math.hypot(dx, dy), a = (L * L - rn * rn + d * d) / (2 * d), h = Math.sqrt(Math.max(0, L * L - a * a));
      const mx = P.x + (a * dx) / d, my = P.y + (a * dy) / d;
      return { x: mx + (h * dy) / d, y: my - (h * dx) / d };
    };
    SCENES.push({ id: "m-vinyl", group: "Сейчас играет", name: "Винил", fps: 30,
      desc: "Крутится только «яблоко» с обложкой (33⅓ об/мин); блик на дорожках неподвижен, как в жизни, поэтому сама пластинка трафика не стоит. Пауза — мотор тормозит по инерции (~1 с), тонарм приподнимается; игла ползёт к центру = прогресс. ~12–15% экрана.",
      draw(c, t, S, mem) {
        const m = S.media, cols = m.coverColors;
        const dt = mem.lt === undefined ? 0 : Math.min(0.1, (t - mem.lt) / 1000); mem.lt = t;
        const cyc = t % 20000, playing = cyc < 14000 || cyc >= 17000;  // демо: пауза 14–17 с
        mem.w ??= 3.49; mem.a ??= 0; mem.lift ??= 0;
        mem.w += ((playing ? 3.49 : 0) - mem.w) * (1 - Math.exp(-dt / (playing ? 0.3 : 0.9)));
        if (Math.abs(mem.w - (playing ? 3.49 : 0)) < 0.01) mem.w = playing ? 3.49 : 0;
        mem.a = (mem.a + mem.w * dt) % TAU;
        mem.lift += ((playing ? 0 : 1) - mem.lift) * (1 - Math.exp(-dt / 0.15));
        if (Math.abs(mem.lift - (playing ? 0 : 1)) < 0.01) mem.lift = playing ? 0 : 1;

        c.fillStyle = mix(cols[0], "#000", 0.84); c.fillRect(0, 0, W, H);
        c.fillStyle = "#000"; c.fillRect(0, 194, W, 46);
        // пластинка: тень, винил, дорожки, неподвижный блик
        c.save(); c.shadowColor = "rgba(0,0,0,0.7)"; c.shadowBlur = 14; c.shadowOffsetY = 4;
        c.fillStyle = PAL.vinyl; circle(c, C.x, C.y, R); c.fill(); c.restore();
        c.lineWidth = 1;
        for (let r = LBL + 6; r < R - 3; r += 2.5) { c.strokeStyle = PAL.groove; circle(c, C.x, C.y, r); c.stroke(); }
        c.strokeStyle = "#000"; c.lineWidth = 1.6;
        for (const r of [50, 63, 76]) { circle(c, C.x, C.y, r); c.stroke(); }
        c.strokeStyle = PAL.rim; c.lineWidth = 1; circle(c, C.x, C.y, R - 0.5); c.stroke();
        const cg = c.createConicGradient(-Math.PI / 4, C.x, C.y);
        for (const [k, a] of [[0, 0], [0.07, 0.13], [0.14, 0], [0.5, 0], [0.57, 0.1], [0.64, 0], [1, 0]]) cg.addColorStop(k, `rgba(255,255,255,${a})`);
        c.fillStyle = cg; c.beginPath(); c.arc(C.x, C.y, R - 2, 0, TAU); c.arc(C.x, C.y, LBL + 3, 0, TAU, true); c.fill();
        // «яблоко» — крутится
        c.save(); c.translate(C.x, C.y); c.rotate(mem.a); circle(c, 0, 0, LBL); c.clip();
        c.drawImage(m.cover, -LBL, -LBL, 2 * LBL, 2 * LBL); c.restore();
        c.fillStyle = "#000"; circle(c, C.x, C.y, 2.5); c.fill();
        // тонарм: прогресс ведёт иглу от 84 к 42 px
        const prog = m.positionMs / m.durationMs, N = needleAt(lerp(84, 42, prog)), lift = mem.lift;
        const ang = Math.atan2(N.y - P.y, N.x - P.x), ux = Math.cos(ang), uy = Math.sin(ang), sh = 2 + 6 * lift, up = 3 * lift;
        c.lineCap = "round";
        c.strokeStyle = "rgba(0,0,0,0.55)"; c.lineWidth = 5;
        c.beginPath(); c.moveTo(P.x + sh, P.y + sh); c.lineTo(N.x + sh, N.y + sh); c.stroke();
        c.fillStyle = "#26282e"; circle(c, P.x, P.y, 13); c.fill(); c.strokeStyle = "#3c3f46"; c.lineWidth = 1.5; c.stroke();
        c.fillStyle = PAL.armDark; circle(c, P.x - ux * 17, P.y - uy * 17, 8); c.fill();  // противовес
        c.strokeStyle = PAL.arm; c.lineWidth = 4;
        c.beginPath(); c.moveTo(P.x - ux * 10, P.y - uy * 10); c.lineTo(N.x - up * ux, N.y - up); c.stroke();
        c.save(); c.translate(N.x - up * ux, N.y - up); c.rotate(ang); c.fillStyle = PAL.arm; rr(c, -4, -5, 15, 10, 2); c.fill(); c.restore();
        c.fillStyle = PAL.arm; circle(c, P.x, P.y, 5); c.fill();
        // текст
        font(c, 18, 700); c.fillStyle = PAL.fg; marquee(c, m.title, 16, 214, 208, t, { bg: "#000" });
        font(c, 14, 500); c.fillStyle = readable(cols[1], 0.6);
        const tm = playing ? `${fmtTime(m.positionMs)} / ${fmtTime(m.durationMs)}` : "пауза";
        c.textAlign = "left"; c.fillText(ellipsize(c, m.artist, 120), 16, 233);
        font(c, 13, 500); c.fillStyle = PAL.muted; c.textAlign = "right"; c.fillText(tm, 224, 233);
      } });
  }

  // --- Кассета: катушки с разным радиусом, скорость ленты постоянна ---
  {
    const PAL = { body: "#18191d", bodyEdge: "#2a2c32", ink: "#1f1b2a", window: "#0a0a0c", tape: "#3b2619", hub: "#ece8df", fg: "#ffffff", muted: "#8f96a1" };
    const HUB = 11, FULL = 36, V = 20;  // радиус втулки, полной катушки; линейная скорость ленты, px/с
    const reel = (c, x, y, r, a) => {
      c.fillStyle = PAL.tape; circle(c, x, y, r); c.fill();
      c.strokeStyle = "rgba(255,200,160,0.12)"; c.lineWidth = 1; circle(c, x, y, r - 1); c.stroke();
      c.fillStyle = PAL.hub; circle(c, x, y, HUB); c.fill();
      c.fillStyle = PAL.window; circle(c, x, y, 5.5); c.fill();
      c.save(); c.translate(x, y); c.rotate(a);
      for (let i = 0; i < 6; i++) { c.rotate(TAU / 6); c.fillStyle = PAL.window; c.fillRect(-1.5, 5, 3, 4); }
      c.restore();
    };
    SCENES.push({ id: "m-tape", group: "Сейчас играет", name: "Кассета", fps: 30,
      desc: "Лента перематывается с левой катушки на правую по ходу трека; угловая скорость = скорость ленты / радиус, поэтому пустеющая катушка крутится всё быстрее. Двигаются только втулки в окошке и раз в секунду время — ~5–10% экрана.",
      draw(c, t, S, mem) {
        const m = S.media, cols = m.coverColors, p = m.positionMs / m.durationMs;
        const dt = mem.lt === undefined ? 0 : Math.min(0.1, (t - mem.lt) / 1000); mem.lt = t;
        const A = FULL * FULL - HUB * HUB, r1 = Math.sqrt(HUB * HUB + A * (1 - p)), r2 = Math.sqrt(HUB * HUB + A * p);
        mem.a1 = ((mem.a1 || 0) + (V / r1) * dt) % TAU; mem.a2 = ((mem.a2 || 0) + (V / r2) * dt) % TAU;
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        // корпус
        rr(c, 8, 12, 224, 146, 12); c.fillStyle = PAL.body; c.fill(); c.strokeStyle = PAL.bodyEdge; c.lineWidth = 1.5; c.stroke();
        c.fillStyle = "#2c2e34"; for (const [x, y] of [[18, 22], [222, 22], [18, 148], [222, 148]]) { circle(c, x, y, 3); c.fill(); }
        // наклейка из цветов обложки
        const paper = mix(cols[1], "#f1ede6", 0.84);
        rr(c, 22, 22, 196, 100, 6); c.fillStyle = paper; c.fill();
        cols.forEach((col, i) => { c.fillStyle = col; c.fillRect(22, 104 + i * 5, 196, 5); });
        c.fillStyle = PAL.ink; font(c, 17, "italic 600", SERIF); marquee(c, m.title, 34, 44, 172, t, { bg: paper });
        c.strokeStyle = rgba(PAL.ink, 0.25); c.lineWidth = 1; c.beginPath(); c.moveTo(34, 50.5); c.lineTo(206, 50.5); c.stroke();
        font(c, 13, "italic 500", SERIF); c.fillStyle = rgba(PAL.ink, 0.7); c.textAlign = "left"; c.fillText("A", 30, 98); c.textAlign = "right"; c.fillText(fmtTime(m.durationMs), 210, 98);
        // окошко с катушками
        c.save(); rr(c, 56, 58, 128, 40, 20); c.fillStyle = PAL.window; c.fill(); c.clip();
        reel(c, 84, 78, r1, mem.a1); reel(c, 156, 78, r2, mem.a2);
        c.fillStyle = "rgba(255,255,255,0.06)"; c.beginPath(); c.moveTo(70, 58); c.lineTo(96, 58); c.lineTo(76, 98); c.lineTo(50, 98); c.fill();
        c.restore();
        c.strokeStyle = PAL.bodyEdge; c.lineWidth = 1.5; rr(c, 56, 58, 128, 40, 20); c.stroke();
        // низ корпуса
        c.fillStyle = "#222328"; c.beginPath(); c.moveTo(58, 158); c.lineTo(68, 134); c.lineTo(172, 134); c.lineTo(182, 158); c.fill();
        c.fillStyle = "#000"; for (const x of [92, 148]) { circle(c, x, 147, 4); c.fill(); }
        c.fillRect(116, 142, 8, 8);
        // подпись
        font(c, 16, 700); c.fillStyle = PAL.fg; c.textAlign = "left"; c.fillText(ellipsize(c, m.artist, 140), 14, 188);
        font(c, 14, 500); c.fillStyle = PAL.muted; c.textAlign = "right"; c.fillText(fmtTime(m.positionMs), 226, 188);
        font(c, 14, 500); c.textAlign = "left"; c.fillStyle = PAL.muted; c.fillText(ellipsize(c, m.album, 212), 14, 210);
        c.fillStyle = "#24262c"; c.fillRect(14, 226, 212, 2); c.fillStyle = readable(cols[0], 0.55); c.fillRect(14, 226, Math.round(212 * p), 2);
      } });
  }

  // --- Спектр: LED-столбики цветов обложки, пики падают с гравитацией ---
  {
    const PAL = { fg: "#ffffff", muted: "#8f96a1", off: "#16181d", track: "#24262c" };
    const SEG = 17, SH = 5, SG = 1, BW = 10, BG = 3, X0 = 16, BASE = 200;
    SCENES.push({ id: "m-spectrum", group: "Сейчас играет", name: "Спектр", fps: 30,
      desc: "16 светодиодных столбиков в цветах обложки, быстрый рост и мягкий спад, пики падают с ускорением. Уровни — пока фантазия (MOCK.bands): реальные можно снять на ПК через WASAPI loopback + FFT и слать 16 байт ~20 раз/с. ~45% экрана, шапка с текстом статична.",
      draw(c, t, S, mem) {
        const m = S.media, cols = m.coverColors, b = m.bands;
        const dt = mem.lt === undefined ? 0 : Math.min(0.1, (t - mem.lt) / 1000); mem.lt = t;
        if (mem.key !== cols.join()) {  // цвета сегментов снизу вверх: c2 → c0 → c1
          mem.key = cols.join();
          mem.seg = Array.from({ length: SEG }, (_, j) => { const f = j / (SEG - 1); return readable(f < 0.5 ? mix(cols[2], cols[0], f * 2) : mix(cols[0], cols[1], (f - 0.5) * 2), 0.42); });
        }
        mem.lv ??= new Array(16).fill(0); mem.pk ??= new Array(16).fill(0); mem.pv ??= new Array(16).fill(0); mem.ph ??= new Array(16).fill(0);
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        // шапка
        c.save(); rr(c, 16, 14, 58, 58, 8); c.clip(); c.drawImage(m.cover, 16, 14, 58, 58); c.restore();
        font(c, 17, 700); c.fillStyle = PAL.fg; marquee(c, m.title, 86, 34, 138, t, { bg: "#000" });
        font(c, 14, 500); c.fillStyle = readable(cols[1], 0.6); c.textAlign = "left"; c.fillText(ellipsize(c, m.artist, 138), 86, 54);
        font(c, 13, 500); c.fillStyle = PAL.muted; c.fillText(`${fmtTime(m.positionMs)} / ${fmtTime(m.durationMs)}`, 86, 71);
        // столбики
        for (let i = 0; i < 16; i++) {
          const target = b[i];
          mem.lv[i] = target > mem.lv[i] ? target : Math.max(target, mem.lv[i] - 1.6 * dt);
          if (mem.lv[i] >= mem.pk[i]) { mem.pk[i] = mem.lv[i]; mem.pv[i] = 0; mem.ph[i] = 0.25; }
          else if ((mem.ph[i] -= dt) <= 0) { mem.pv[i] += 2.4 * dt; mem.pk[i] = Math.max(mem.lv[i], mem.pk[i] - mem.pv[i] * dt); }
          const lit = Math.round(mem.lv[i] * SEG), pk = Math.min(SEG - 1, Math.round(mem.pk[i] * SEG)), x = X0 + i * (BW + BG);
          for (let j = 0; j < SEG; j++) {
            const y = BASE - (j + 1) * (SH + SG);
            c.fillStyle = j < lit ? mem.seg[j] : j === pk && pk > 0 ? "#ffffff" : PAL.off;
            c.fillRect(x, y, BW, SH);
          }
          for (let j = 0; j < Math.min(3, lit); j++) {  // отражение
            c.fillStyle = rgba(mem.seg[j], [0.28, 0.14, 0.06][j]);
            c.fillRect(x, BASE + 2 + j * (SH + SG), BW, SH);
          }
        }
        const p = m.positionMs / m.durationMs;
        c.fillStyle = PAL.track; c.fillRect(16, 228, 208, 2); c.fillStyle = PAL.fg; c.fillRect(16, 228, Math.round(208 * p), 2);
      } });
  }

  // --- Караоке и смена трека: обложка переворачивается, буквы названия падают, заливка идёт по прогрессу ---
  {
    const PAL = { fg: "#ffffff", muted: "#8f96a1", dimTitle: "#6c717b" };
    const CYC = 9000;
    const track = (S, i, t) => {
      if (i === 0) return { ...S.media, title: S.media.title, artist: S.media.artist, album: S.media.album, cover: S.media.cover, coverColors: S.media.coverColors, pos: S.media.positionMs, dur: S.media.durationMs };
      const tr = TRACKS[i];
      return { ...tr, pos: tr.pos0 + (t % CYC), dur: tr.durationMs };
    };
    const titleLayout = (c, title) => {
      let px = 40, lines;
      for (; px >= 22; px -= 2) { font(c, px, 800); lines = wrap(c, title, 208, 3); if (lines.length <= (px > 28 ? 2 : 3) && lines.every((l) => !l.endsWith("…"))) break; }
      font(c, px, 800);
      return { px, lines, lh: Math.round(px * 1.06) };
    };
    const drawTitle = (c, tr, L, k, out, t) => {
      // k — время с начала трека (мс, для входа букв), out — 0..1 уход; заливка караоке по прогрессу трека
      const total = L.lines.reduce((s, l) => s + l.length, 0), fill = (tr.pos / tr.dur) * total, acc = readable(tr.coverColors[1], 0.62);
      const y0 = 228 - (L.lines.length - 1) * L.lh;
      font(c, L.px, 800); c.textAlign = "left";
      let ci = 0;
      L.lines.forEach((line, li) => {
        const y = y0 + li * L.lh;
        for (let i = 0; i < line.length; i++, ci++) {
          const ch = line[i]; if (ch === " ") continue;
          const x = 16 + c.measureText(line.slice(0, i)).width;
          const kin = ease.back((k - 280 - ci * 24) / 420), kout = ease.in3((out * 520 - ci * 9) / 260);
          const a = clamp(kin) * (1 - clamp(kout)); if (a <= 0.01) continue;
          const dy = (1 - kin) * -18 - kout * 22;
          c.globalAlpha = a;
          const f = clamp(fill - ci);
          if (f >= 1) { c.fillStyle = acc; c.fillText(ch, x, y + dy); }
          else if (f <= 0) { c.fillStyle = PAL.dimTitle; c.fillText(ch, x, y + dy); }
          else {
            const cw = c.measureText(ch).width;
            c.fillStyle = PAL.dimTitle; c.fillText(ch, x, y + dy);
            c.save(); c.beginPath(); c.rect(x, y - L.px - 20, cw * f, L.px + 40); c.clip(); c.fillStyle = acc; c.fillText(ch, x, y + dy); c.restore();
          }
        }
      });
      c.globalAlpha = 1;
    };
    SCENES.push({ id: "m-karaoke", group: "Сейчас играет", name: "Караоке и смена трека", fps: 30,
      desc: "Название крупно, заливка цветом обложки ползёт по буквам вместе с прогрессом трека. При смене трека обложка переворачивается, буквы старого названия улетают, нового — падают по одной (~1 с полного кадра). В покое — 1–2 плитки раз в несколько секунд.",
      draw(c, t, S, mem) {
        const idx = Math.floor(t / CYC) % 3, prevIdx = (idx + 2) % 3, k = t % CYC;
        const tr = track(S, idx, t), prev = track(S, prevIdx, t - k - 1);
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        // обложка: переворот 0–600 мс
        const X = 16, Y = 16, Sz = 96, flip = clamp(k / 600), showNew = flip >= 0.5;
        const sx = Math.abs(Math.cos(ease.inOut(flip) * Math.PI)), src = showNew ? tr : prev;
        c.save(); c.translate(X + Sz / 2, Y + Sz / 2); c.scale(Math.max(0.02, sx), 1);
        rr(c, -Sz / 2, -Sz / 2, Sz, Sz, 10); c.clip(); c.drawImage(src.cover, -Sz / 2, -Sz / 2, Sz, Sz);
        if (sx < 1) { c.fillStyle = `rgba(0,0,0,${(1 - sx) * 0.6})`; c.fillRect(-Sz / 2, -Sz / 2, Sz, Sz); }
        c.restore();
        // правая колонка: въезжает 200–600 мс
        const kc = ease.out3((k - 200) / 400), cx = 126, cw = 98;
        c.save(); c.globalAlpha = kc; c.translate(0, (1 - kc) * 10);
        font(c, 16, 700); c.fillStyle = readable(tr.coverColors[1], 0.62); c.textAlign = "left";
        wrap(c, tr.artist, cw, 2).forEach((l, i) => c.fillText(l, cx, 32 + i * 19));
        font(c, 13, 500); c.fillStyle = PAL.muted;
        wrap(c, tr.album, cw, 2).forEach((l, i) => c.fillText(l, cx, 74 + i * 16));
        c.fillStyle = PAL.fg; font(c, 14, 600);
        c.fillText(`${fmtTime(tr.pos)} / ${fmtTime(tr.dur)}`, cx, 110);
        c.restore();
        // название
        mem.L ??= {};
        const L = (mem.L[idx] ??= titleLayout(c, tr.title));
        drawTitle(c, tr, L, k, k > CYC - 520 ? (k - (CYC - 520)) / 520 : 0, t);
      } });
  }

  // ===================================================================================================
  // «УВЕДОМЛЕНИЯ» (экран)
  // ===================================================================================================

  // --- Стопка: новая карточка падает сверху на пружине, старые уходят назад ---
  {
    const PAL = { fg: "#ffffff", body: "#d3d6dc", muted: "#8f96a1", imp: "#ff5a4f" };
    const EVERY = 7000, X = 12, Y0 = 16, CW = 216, CH = 170;
    const card = (c, n, d, t0, now) => {
      const bg = mix(n.appColor, "#08090b", 0.84);
      const y = d < 0 ? Y0 + d * 210 : Y0 + d * 9, sc = d < 0 ? 1 : 1 - d * 0.05, w = CW * sc, x = X + (CW - w) / 2;
      rr(c, x, y, w, CH, 16); c.fillStyle = bg; c.fill();
      if (d > 1.05) { c.fillStyle = `rgba(0,0,0,${Math.min(0.7, (d - 1) * 0.3 + 0.25)})`; c.fill(); return; }
      c.save(); c.beginPath(); c.roundRect(x, y, w, CH, 16); c.clip();
      c.fillStyle = rgba(n.appColor, 0.7); c.fillRect(x, y, w, 2);
      appGlyph(c, n, x + 22, y + 20, 8);
      font(c, 13, 700); c.fillStyle = readable(n.appColor, 0.6); c.textAlign = "left"; c.fillText(n.app, x + 36, y + 25);
      const imp = isImportant(n);
      font(c, 13, 500); c.textAlign = "right"; c.fillStyle = imp ? PAL.imp : PAL.muted; c.fillText(imp ? "важное" : agoText(n.ago), x + w - 16, y + 25);
      avatar(c, n, x + 38, y + 62, 22, { cut: bg });
      font(c, 18, 700); c.textAlign = "left"; c.fillStyle = PAL.fg; c.fillText(ellipsize(c, n.title, w - 92), x + 70, y + 68);
      font(c, 15, 500); c.fillStyle = PAL.body;
      wrap(c, n.body, w - 32, 3).forEach((l, i) => c.fillText(l, x + 16, y + 110 + i * 20));
      if (d > 0) { c.fillStyle = `rgba(0,0,0,${d * 0.45})`; c.fillRect(x, y, w, CH); }
      c.restore();
      if (imp && d < 0.5) {  // важное: обводка пульсирует первые 3 с после прихода
        const ms = now - t0, a = ms < 3000 ? 0.55 + 0.45 * Math.cos((ms / 1000) * TAU * 1.2) : 0.5;
        rr(c, x + 1, y + 1, w - 2, CH - 2, 15); c.strokeStyle = rgba(PAL.imp, a); c.lineWidth = 2; c.stroke();
      }
    };
    SCENES.push({ id: "n-stack", group: "Уведомления", name: "Стопка", fps: 30,
      desc: "Свежее уведомление падает сверху на пружине и задвигает прежние назад (видны краями снизу). Важное — обводка пульсирует 3 с, потом горит ровно. Движение ~1 с на приход, дальше кадр замирает: 0% трафика при чтении.",
      draw(c, t, S, mem) {
        const q = Math.floor(t / EVERY), k = t % EVERY, a = spring(k, 1.7, 0.42);
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        for (let j = 3; j >= 0; j--) card(c, pick(S, q - j), j - 1 + a, t - k, t);
        // подвал: что ещё в стопке
        const rest = [pick(S, q - 1), pick(S, q - 2), pick(S, q - 3)], apps = [...new Set(rest.map((n) => n.app))];
        font(c, 13, 500); c.fillStyle = PAL.muted; c.textAlign = "left";
        c.fillText(`ещё ${rest.length}`, 16, 229);
        let x = 16 + c.measureText(`ещё ${rest.length}`).width + 10;
        apps.forEach((ap) => { const n = rest.find((r) => r.app === ap); appGlyph(c, n, x + 5, 224.5, 5); x += 14; });
      } });
  }

  // --- Хроника: лента на линии времени, вставка раздвигает список, «прочитано» прокатывается волной ---
  {
    const PAL = { fg: "#ffffff", body: "#c3c7ce", readT: "#8f96a1", readB: "#5f646d", line: "#25282e", acc: "#ffffff" };
    const CYC = 12000, ARR = [0, 2600], IH = 48, TOP = 46, LX = 30;
    SCENES.push({ id: "n-timeline", group: "Уведомления", name: "Хроника", fps: 30,
      desc: "Новое уведомление раздвигает ленту, аватар выпрыгивает с кольцом цвета приложения. «Прочитано» идёт волной сверху вниз: точки гаснут, текст тускнеет, счётчик прокручивается. Движется ~1 с на событие, остальное время кадр стоит.",
      draw(c, t, S) {
        const cyc = Math.floor(t / CYC), k = t % CYC, nArr = k >= ARR[1] ? 2 : 1, q = cyc * 2 + nArr - 1, kA = k - ARR[nArr - 1];
        const open = ease.out3(kA / 420);
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        // шапка: счётчик непрочитанных
        const readAt = (i) => clamp((k - 7000 - i * 320) / 380);
        const unread = [0, 1].filter((i) => i < nArr && readAt(i) < 0.5).length;
        const prevUnread = k < 7000 ? Math.max(0, nArr - 1) : unread + 1;
        const changedAt = k >= 7000 ? 7000 + (nArr - unread - 1) * 320 + 190 : ARR[nArr - 1];
        font(c, 22, 800); c.fillStyle = PAL.fg; c.textAlign = "left";
        if (unread > 0 || k < 7000) {
          rollText(c, String(prevUnread), String(unread), clamp((k - changedAt) / 300), 16, 30, 24);
          font(c, 15, 500); c.fillStyle = PAL.readT; c.fillText(unread === 1 ? "новое" : "новых", 34, 30);
        } else { font(c, 15, 500); c.fillStyle = PAL.readT; c.fillText("Всё прочитано", 16, 30); }
        font(c, 15, 600); c.fillStyle = PAL.readT; c.textAlign = "right";
        const d = S.now; c.fillText(`${String(d.getHours()).padStart(2, "0")}:${String(d.getMinutes()).padStart(2, "0")}`, 224, 30);
        // линия времени
        c.fillStyle = PAL.line; c.fillRect(LX - 1, TOP, 2, H - TOP);
        for (let i = 0; i < 5; i++) {
          const n = pick(S, q - i), y = TOP + (i === 0 ? 0 : open * IH + (i - 1) * IH) + (i === 0 ? (open - 1) * 8 : 0);
          if (y > H) break;
          const isNew = i < nArr, rk = isNew ? readAt(i) : 1, fresh = i === 0;
          c.save(); if (fresh) c.globalAlpha = clamp((kA - 120) / 260);
          const ay = y + 19, ar = fresh ? 15 * spring(kA - 60, 2.6, 0.4) : 15;
          if (fresh && kA < 900) ripples(c, LX, ay, 15, 30, kA, 900, 1, n.appColor, 2, 0.8 * (1 - kA / 900));
          c.fillStyle = "#000"; circle(c, LX, ay, ar + 3); c.fill();
          avatar(c, n, LX, ay, ar);
          const ago = i === 0 ? "сейчас" : agoText(n.ago + i * 60000), agoX = 224 - 14 * (1 - ease.out3(rk));
          font(c, 13, 500); c.textAlign = "right"; c.fillStyle = PAL.readT; c.fillText(ago, agoX, y + 17);
          const agoW = c.measureText(ago).width;
          font(c, 15, 700); c.textAlign = "left"; c.fillStyle = mix(PAL.fg, PAL.readT, rk);
          c.fillText(ellipsize(c, n.title, agoX - agoW - 8 - 56), 56, y + 17);
          if (rk < 1) { c.fillStyle = n.appColor; circle(c, 219, y + 12.5, 4 * (1 - ease.in3(rk))); c.fill(); }
          font(c, 13, 500); c.textAlign = "left"; c.fillStyle = mix(PAL.body, PAL.readB, rk);
          c.fillText(ellipsize(c, n.body, 168), 56, y + 36);
          c.restore();
        }
      } });
  }

  // --- Значки: группы по приложениям, «глоток» при новом, важное пульсирует, «прочитано» сдувает ---
  {
    const PAL = { fg: "#ffffff", muted: "#8f96a1", imp: "#ff5a4f", read: "#30333a" };
    const CYC = 16000;
    const APPS = [
      { app: "Telegram", appColor: "#2aabee", x: 74, y: 82, n0: 3 },
      { app: "Slack", appColor: "#e01e5a", x: 172, y: 70, n0: 1 },
      { app: "Почта", appColor: "#4cc2ff", x: 166, y: 156, n0: 2 },
      { app: "Календарь", appColor: "#34c759", x: 70, y: 166, n0: 1 },
    ];
    const EV = [{ at: 2000, app: 1, note: EXTRA[2] }, { at: 5000, app: 0, note: EXTRA[0] }, { at: 8500, app: 2, note: null }];
    const READ = 12500, FLY = 450;
    const rad = (n) => (n <= 0 ? 7 : Math.min(42, 17 + 7 * Math.sqrt(n)));
    SCENES.push({ id: "n-orbs", group: "Уведомления", name: "Значки", fps: 30,
      desc: "Уведомления сгруппированы по приложениям: размер круга — число непрочитанных. Новое влетает аватаром снизу, круг «глотает» его с отскоком, цифра прокручивается; у важного расходятся кольца. «Прочитано» сдувает все круги. Локально 5–20% экрана, только в момент событий.",
      draw(c, t, S) {
        const k = t % CYC;
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        let last = null;
        APPS.forEach((A, i) => {
          const evs = EV.filter((e) => e.app === i), got = evs.filter((e) => k >= e.at + FLY);
          const cnt = A.n0 + got.length, prevCnt = cnt - (got.length ? 1 : 0), lastEv = got[got.length - 1];
          const msEv = lastEv ? k - lastEv.at - FLY : 1e9;
          const appear = spring(k - i * 140, 2, 0.5), readK = ease.inOut((k - READ - i * 120) / 500);
          const rNow = lerp(rad(prevCnt), rad(cnt), ease.out3(msEv / 350)) * appear;
          const r = lerp(rNow, rad(0), readK) + bounce(msEv) * 6;
          const col = mix(A.appColor, PAL.read, readK);
          const imp = evs.some((e) => e.note?.important && k >= e.at + FLY) && readK < 0.5;
          if (imp) ripples(c, A.x, A.y, r, r + 16, k, 1500, 2, PAL.imp, 2, 0.7);
          c.fillStyle = col; circle(c, A.x, A.y, r); c.fill();
          if (imp) { c.strokeStyle = PAL.imp; c.lineWidth = 2; circle(c, A.x, A.y, r + 2); c.stroke(); }
          if (r > 12) {
            font(c, r * 0.82, 800); c.fillStyle = "#fff"; c.textAlign = "center";
            c.globalAlpha = 1 - readK;
            rollText(c, String(prevCnt), String(cnt), msEv / 300, A.x, A.y + r * 0.29, r * 0.82);
            c.globalAlpha = 1;
          }
          font(c, 13, 600); c.textAlign = "center"; c.fillStyle = readK > 0.5 ? PAL.read : PAL.muted;
          c.globalAlpha = clamp(appear); c.fillText(A.app, A.x, A.y + rad(cnt) + 17); c.globalAlpha = 1;
          // летящий аватар
          for (const e of evs) {
            const f = (k - e.at) / FLY;
            if (f < 0 || f >= 1) continue;
            const n = e.note || { title: "GitHub", app: A.app, appColor: A.appColor }, fx = lerp(120, A.x, ease.inOut(f)), fy = lerp(250, A.y, ease.inOut(f)) - Math.sin(f * Math.PI) * 30;
            avatar(c, n, fx, fy, lerp(14, 8, f), { badge: false });
          }
          if (lastEv && k < READ) last = lastEv.note ? lastEv.note : { title: "GitHub", body: "[espdisp] PR #43 merged", app: A.app, appColor: A.appColor };
        });
        // подвал: последнее
        const n = last || S.notes[0], fa = k < READ ? 1 : 1 - clamp((k - READ) / 400);
        c.globalAlpha = fa;
        avatar(c, n, 22, 226, 9, { badge: false });
        font(c, 13, 700); c.textAlign = "left"; c.fillStyle = PAL.fg;
        const who = n.title + ": ", ww = c.measureText(who).width; c.fillText(who, 36, 231);
        font(c, 13, 500); c.fillStyle = PAL.muted; c.fillText(ellipsize(c, n.body, 190 - ww), 36 + ww, 231);
        c.globalAlpha = 1;
        if (k >= READ + 300) { font(c, 13, 500); c.fillStyle = PAL.muted; c.textAlign = "center"; c.globalAlpha = clamp((k - READ - 300) / 300); c.fillText("Всё прочитано", 120, 231); c.globalAlpha = 1; }
      } });
  }

  // --- Важное: весь экран, кольца «звонка», галочка «прочитано», затем тишина ---
  {
    const PAL = { fg: "#ffffff", body: "#d3d6dc", muted: "#8f96a1", imp: "#ff5a4f", ok: "#4fd18b" };
    const CYC = 12000;
    SCENES.push({ id: "n-urgent", group: "Уведомления", name: "Важное", fps: 30,
      desc: "Важное занимает экран: аватар выпрыгивает, от него расходятся кольца, как у входящего звонка (~30% плиток вокруг аватара, текст стоит). Прочитано — рисуется галочка, текст тускнеет и уходит, остаётся спокойный экран «новых нет».",
      draw(c, t, S) {
        const k = t % CYC, n = EXTRA[0], X = 120, Y = 82;
        c.fillStyle = "#000"; c.fillRect(0, 0, W, H);
        const gone = ease.in3((k - 9000) / 500), enter = spring(k, 2.2, 0.45), readK = clamp((k - 7800) / 700);
        if (k < 9500) {
          c.save(); c.globalAlpha = 1 - gone; c.translate(0, -gone * 20);
          if (k > 300 && k < 7800) ripples(c, X, Y, 38, 78, k - 300, 1800, 3, n.appColor, 2, 0.55);
          const r = 36 * enter;
          avatar(c, n, X, Y, r, { color: mix(personColor(n.title), "#000", readK * 0.5) });
          if (readK > 0) {  // галочка
            c.fillStyle = rgba("#000", 0.35 * readK); circle(c, X, Y, r); c.fill();
            c.strokeStyle = PAL.ok; c.lineWidth = 3; circle(c, X, Y, r + 4); c.beginPath(); c.arc(X, Y, r + 4, -Math.PI / 2, -Math.PI / 2 + TAU * ease.out3(readK)); c.stroke();
            const ck = ease.out3((k - 8100) / 350);
            if (ck > 0) {
              c.lineWidth = 5; c.lineCap = "round"; c.lineJoin = "round"; c.strokeStyle = "#fff"; c.beginPath();
              const p1 = [X - 13, Y + 1], p2 = [X - 4, Y + 10], p3 = [X + 14, Y - 9];
              c.moveTo(...p1);
              if (ck < 0.4) c.lineTo(lerp(p1[0], p2[0], ck / 0.4), lerp(p1[1], p2[1], ck / 0.4));
              else { c.lineTo(...p2); c.lineTo(lerp(p2[0], p3[0], (ck - 0.4) / 0.6), lerp(p2[1], p3[1], (ck - 0.4) / 0.6)); }
              c.stroke();
            }
          }
          const tk = (d) => ease.out3((k - d) / 350);
          c.textAlign = "center";
          c.globalAlpha = (1 - gone) * tk(150); appGlyph(c, n, 74, 19, 7); font(c, 13, 700); c.fillStyle = readK > 0 ? PAL.muted : PAL.imp;
          c.textAlign = "left"; c.fillText(readK > 0.5 ? "прочитано" : `важное в ${n.app}`, 86, 24);
          c.textAlign = "center";
          c.globalAlpha = (1 - gone) * tk(250); font(c, 24, 800); c.fillStyle = mix(PAL.fg, PAL.muted, readK); c.fillText(n.title, X, 154 + (1 - tk(250)) * 8);
          c.globalAlpha = (1 - gone) * tk(350); font(c, 16, 500); c.fillStyle = mix(PAL.body, "#5f646d", readK);
          wrap(c, n.body, 204, 3).forEach((l, i) => c.fillText(l, X, 182 + i * 21 + (1 - tk(350)) * 8));
          c.restore();
        } else {
          const a = ease.out3((k - 9500) / 500), d = S.now;
          c.globalAlpha = a; c.textAlign = "center";
          font(c, 52, 250); c.fillStyle = "#e6e8eb";
          c.fillText(`${String(d.getHours()).padStart(2, "0")}:${String(d.getMinutes()).padStart(2, "0")}`, 120, 128);
          font(c, 15, 500); c.fillStyle = PAL.muted; c.fillText("Новых уведомлений нет", 120, 158);
          c.globalAlpha = 1;
        }
      } });
  }

  // ===================================================================================================
  // «УВЕДОМЛЕНИЯ ПОВЕРХ» — цикл: появление → чтение (почти без движения) → уход → пауза
  // ===================================================================================================

  // --- Остров: капсула-«Dynamic Island» раскрывается в карточку и сворачивается в сводку ---
  {
    const PAL = { pill: "#000000", edge: "rgba(255,255,255,0.14)", fg: "#ffffff", body: "#ccd0d7", muted: "#8f96a1" };
    const CYC = 10000;
    SCENES.push({ id: "p-island", group: "Уведомления поверх", name: "Остров", fps: 30,
      desc: "Сверху выплывает маленькая капсула и на пружине раскрывается в карточку; при чтении двигается только полоска времени. Затем сжимается в сводку «значок + имя» на 1,5 с и уходит вверх. Под ней — условное видео (полный кадр, ~24 fps); сама капсула — ~25% экрана.",
      draw(c, t, S) {
        bgVideo(c, t);
        const k = t % CYC, n = pick(S, Math.floor(t / CYC));
        if (k > 8800) return;
        let w, h, y, cA = 0, sA = 0;
        if (k < 300) { const e = ease.out3(k / 300); w = 70; h = 24; y = lerp(-30, 8, e); }
        else if (k < 6500) { const sp = spring(k - 300, 2.3, 0.62); w = lerp(70, 224, sp); h = lerp(24, 98, sp); y = 8; cA = clamp((k - 560) / 220); }
        else if (k < 8400) { const sp = spring(k - 6500, 2.6, 0.55); w = lerp(224, 152, sp); h = lerp(98, 28, sp); y = 8; cA = 1 - clamp((k - 6500) / 70); sA = clamp((k - 6720) / 200); }
        else { const e = ease.in3((k - 8400) / 400); w = lerp(152, 70, Math.min(1, e * 2)); h = 28; y = lerp(8, -34, e); sA = 1 - e * 2; }
        const x = (W - w) / 2;
        rr(c, x, y, w, h, Math.min(28, h / 2)); c.fillStyle = PAL.pill; c.fill(); c.strokeStyle = PAL.edge; c.lineWidth = 1; c.stroke();
        if (k < 600) { c.fillStyle = n.appColor; circle(c, x + w - 14, y + h / 2, 4); c.fill(); }  // «живая» точка в свёрнутом виде
        if (cA > 0) {
          c.save(); c.globalAlpha = cA; rr(c, x, y, w, h, 28); c.clip();
          avatar(c, n, x + 36, y + 40, 22);
          font(c, 16, 700); c.fillStyle = PAL.fg; c.textAlign = "left"; c.fillText(ellipsize(c, n.title, w - 128), x + 68, y + 31);
          font(c, 13, 600); c.fillStyle = readable(n.appColor, 0.6); c.textAlign = "right"; c.fillText(n.app, x + w - 18, y + 31);
          font(c, 14, 500); c.fillStyle = PAL.body; c.textAlign = "left";
          wrap(c, n.body, w - 86, 2).forEach((l, i) => c.fillText(l, x + 68, y + 52 + i * 18));
          const left = 1 - clamp((k - 850) / 5650), bw = w - 56;  // время показа — шаг 2 px
          c.fillStyle = "#26282d"; c.fillRect(x + 28, y + h - 8, bw, 2);
          c.fillStyle = n.appColor; c.fillRect(x + 28, y + h - 8, Math.round((bw * left) / 2) * 2, 2);
          c.restore();
        }
        if (sA > 0) {
          c.save(); c.globalAlpha = clamp(sA); rr(c, x, y, w, h, h / 2); c.clip();
          appGlyph(c, n, x + 16, y + h / 2, 7);
          font(c, 13, 600); c.fillStyle = PAL.fg; c.textAlign = "left"; c.fillText(ellipsize(c, n.title, w - 40), x + 30, y + h / 2 + 4.5);
          c.restore();
        }
      } });
  }

  // --- Тост: карточка выезжает сбоку с перелётом, кольцо вокруг аватара = оставшееся время ---
  {
    const PAL = { card: "#15171b", edge: "#2a2d33", fg: "#ffffff", body: "#ccd0d7", muted: "#8f96a1", imp: "#ff5a4f" };
    const CYC = 9000, IN = 520, READ = 6000, OUT = 320;
    SCENES.push({ id: "p-toast", group: "Уведомления поверх", name: "Тост с кольцом", fps: 30,
      desc: "Поверх сцены «Часы»: карточка выезжает справа с лёгким перелётом (0,5 с), уходит вправо с ускорением (0,3 с). При чтении меняется только кольцо времени вокруг аватара (шаг 6°, ~2 плитки раз в 100 мс). Пиково ~45% экрана на 0,5 с, при чтении <1%.",
      draw(c, t, S) {
        bgClock(c, t, S);
        const k = t % CYC, n = pick(S, Math.floor(t / CYC) + 1);
        if (k > IN + READ + OUT) return;
        const ci = k < IN ? ease.back(k / IN) : 1, co = k > IN + READ ? ease.in3((k - IN - READ) / OUT) : 0;
        const x = lerp(W + 8, 12, ci) + co * 240, y = 132, w = 216, h = 96;
        c.save(); c.globalAlpha = 1 - co * 0.6;
        rr(c, x, y, w, h, 18); c.fillStyle = PAL.card; c.fill(); c.strokeStyle = PAL.edge; c.lineWidth = 1; c.stroke();
        const left = k < IN ? 1 : 1 - clamp((k - IN) / READ), steps = Math.round(left * 60) / 60;
        c.strokeStyle = "#2b2e34"; c.lineWidth = 3; circle(c, x + 34, y + 36, 25); c.stroke();
        if (steps > 0) { c.strokeStyle = isImportant(n) ? PAL.imp : n.appColor; c.lineCap = "round"; c.beginPath(); c.arc(x + 34, y + 36, 25, -Math.PI / 2, -Math.PI / 2 + TAU * steps); c.stroke(); }
        avatar(c, n, x + 34, y + 36, 19, { cut: PAL.card });
        font(c, 16, 700); c.fillStyle = PAL.fg; c.textAlign = "left"; c.fillText(ellipsize(c, n.title, 140), x + 68, y + 31);
        font(c, 13, 600); c.fillStyle = readable(n.appColor, 0.6); c.fillText(n.app, x + 68, y + 49);
        const aw = c.measureText(n.app).width; font(c, 13, 500); c.fillStyle = PAL.muted; c.fillText(agoText(n.ago), x + 76 + aw, y + 49);
        font(c, 14, 500); c.fillStyle = PAL.body;
        wrap(c, n.body, w - 30, 2).forEach((l, i) => c.fillText(l, x + 15, y + 74 + i * 17));
        c.restore();
      } });
  }

  // --- Группа: подряд от одного приложения — карточки складываются в стопку, счётчик ×N «прыгает» ---
  {
    const PAL = { card: "#0d0e11", edge: "rgba(255,255,255,0.12)", fg: "#ffffff", body: "#ccd0d7", muted: "#8f96a1" };
    const CYC = 11000, ARR = [0, 1300, 2600], READ_END = 8000;
    const SL = { app: "Slack", appColor: "#e01e5a" };
    const MSG = [{ ...SL, title: "#release", body: "Билд 2.14 ушёл в стор, всем спасибо!" }, { ...SL, title: "Дима Орлов", body: "Глянешь ревью до вечера?" }, { ...SL, title: "#release", body: "Хотфикс 2.14.1 тоже готов" }];
    SCENES.push({ id: "p-group", group: "Уведомления поверх", name: "Группа ×N", fps: 30,
      desc: "Поверх «Ауры обложки»: три сообщения Slack подряд не создают три всплывашки — каждое падает в одну стопку, прежние уходят назад, бейдж ×N подпрыгивает. Уход: стопка схлопывается и уезжает вверх. Капсула ~35% экрана, фон под ней живой.",
      draw(c, t, S, mem) {
        drawAura(c, t, S);
        const k = t % CYC;
        if (k > READ_END + 600) return;
        const nA = ARR.filter((a) => k >= a).length, kA = k - ARR[nA - 1];
        const a = spring(kA, 2, 0.45), collapse = ease.inOut((k - READ_END) / 260), off = ease.in3((k - READ_END - 260) / 320);
        const X = 10, Wc = 220, Hc = 82, Y0 = 10 - off * 120;
        for (let j = Math.min(2, nA - 1); j >= 0; j--) {
          const d = (j - 1 + a) * (1 - collapse);  // j=0 — новая (падает сверху), остальные уходят на шаг назад
          const y = d < 0 ? Y0 + d * 100 : Y0 + d * 8, sc = d < 0 ? 1 : 1 - d * 0.05, w = Wc * sc, x = X + (Wc - w) / 2;
          rr(c, x, y, w, Hc, 16); c.fillStyle = PAL.card; c.fill(); c.strokeStyle = PAL.edge; c.lineWidth = 1; c.stroke();
          if (d > 0.9) continue;
          const n = MSG[nA - 1 - j];
          c.save(); c.globalAlpha = 1 - clamp(d); rr(c, x, y, w, Hc, 16); c.clip();
          appGlyph(c, n, x + 22, y + 22, 8);
          font(c, 13, 700); c.fillStyle = readable(n.appColor, 0.6); c.textAlign = "left"; c.fillText(n.app, x + 36, y + 27);
          font(c, 15, 700); c.fillStyle = PAL.fg; c.fillText(ellipsize(c, n.title, w - 32), x + 16, y + 49);
          font(c, 14, 500); c.fillStyle = PAL.body; c.fillText(ellipsize(c, n.body, w - 32), x + 16, y + 66);
          c.restore();
        }
        // бейдж ×N
        if (nA > 1) {
          const bs = 1 + bounce(kA, 700) * 0.35, bx = X + Wc - 30, by = Y0 + 21;
          c.save(); c.translate(bx, by); c.scale(bs, bs);
          rr(c, -18, -10, 36, 20, 10); c.fillStyle = SL.appColor; c.fill();
          font(c, 13, 800); c.fillStyle = "#fff"; c.textAlign = "center"; rollText(c, `×${nA - 1}`, `×${nA}`, kA / 260, 0, 5, 14);
          c.restore();
        }
        // время показа отсчитывается после последнего
        if (k >= ARR[2] && k < READ_END) {
          const left = 1 - clamp((k - ARR[2]) / (READ_END - ARR[2])), bw = Wc - 32;
          c.fillStyle = SL.appColor; c.fillRect(X + 16, Y0 + Hc - 7, Math.round((bw * left) / 2) * 2, 2);
        }
      } });
  }

  // --- Важное поверх: перехват экрана с затемнением, затем сворачивается в напоминание-капсулу ---
  {
    const PAL = { card: "#101116", fg: "#ffffff", body: "#d3d6dc", muted: "#8f96a1", imp: "#ff5a4f" };
    const CYC = 12000;
    SCENES.push({ id: "p-urgent", group: "Уведомления поверх", name: "Важное поверх", fps: 30,
      desc: "Важное приглушает видео и встаёт по центру: аватар с кольцами «звонка», рамка дышит цветом «важное», полоска времени вдвое длиннее обычной. Потом сжимается в капсулу-напоминание сверху на 2 с и уходит. Пока карточка на экране, видео под затемнением можно слать реже.",
      draw(c, t, S) {
        bgVideo(c, t);
        const k = t % CYC, n = EXTRA[0];
        if (k > 9900) return;
        const dim = k < 400 ? ease.out3(k / 400) : k < 7000 ? 1 : 1 - ease.inOut((k - 7000) / 600);
        c.fillStyle = `rgba(0,0,0,${0.72 * dim})`; c.fillRect(0, 0, W, H);
        const full = { x: 18, y: 22, w: 204, h: 196 }, pill = { x: 40, y: 8, w: 160, h: 30 };
        let R = full, cA = 1, pA = 0, sc = 1;
        if (k < 7000) { sc = lerp(0.86, 1, spring(k, 2.2, 0.45)); cA = clamp(k / 220); }
        else if (k < 9600) { const e = spring(k - 7000, 2.2, 0.6); R = { x: lerp(full.x, pill.x, e), y: lerp(full.y, pill.y, e), w: lerp(full.w, pill.w, e), h: lerp(full.h, pill.h, e) }; cA = 1 - clamp((k - 7000) / 140); pA = clamp((k - 7350) / 220); }
        else { const e = ease.in3((k - 9600) / 300); R = { ...pill, y: lerp(pill.y, -36, e) }; cA = 0; pA = 1; }
        c.save(); c.translate(R.x + R.w / 2, R.y + R.h / 2); c.scale(sc, sc); c.translate(-(R.x + R.w / 2), -(R.y + R.h / 2));
        rr(c, R.x, R.y, R.w, R.h, Math.min(22, R.h / 2)); c.fillStyle = PAL.card; c.fill();
        const br = k < 7000 ? 0.55 + 0.45 * Math.cos((k / 1000) * TAU * 0.8) : 0.8;
        c.strokeStyle = rgba(PAL.imp, br); c.lineWidth = 2; c.stroke();
        if (cA > 0) {
          c.save(); c.globalAlpha = cA; rr(c, R.x, R.y, R.w, R.h, 22); c.clip();
          const ax = 120, ay = R.y + 62;
          ripples(c, ax, ay, 28, 46, k, 1600, 2, PAL.imp, 2, 0.5);
          avatar(c, n, ax, ay, 28, { cut: PAL.card });
          rr(c, 88, R.y + 10, 64, 19, 9.5); c.fillStyle = PAL.imp; c.fill();
          font(c, 13, 800); c.fillStyle = "#fff"; c.textAlign = "center"; c.fillText("важное", 120, R.y + 24);
          font(c, 21, 800); c.fillStyle = PAL.fg; c.fillText(n.title, 120, R.y + 118);
          font(c, 15, 500); c.fillStyle = PAL.body; wrap(c, n.body, 184, 3).forEach((l, i) => c.fillText(l, 120, R.y + 140 + i * 19));
          const left = 1 - clamp((k - 300) / 6700), bw = R.w - 48;
          c.fillStyle = "#2b2d33"; c.fillRect(R.x + 24, R.y + R.h - 9, bw, 3);
          c.fillStyle = PAL.imp; c.fillRect(R.x + 24, R.y + R.h - 9, Math.round((bw * left) / 2) * 2, 3);
          c.restore();
        }
        if (pA > 0) {
          c.save(); c.globalAlpha = pA; rr(c, R.x, R.y, R.w, R.h, R.h / 2); c.clip();
          c.fillStyle = PAL.imp; circle(c, R.x + 15, R.y + R.h / 2, 4 + (k < 9600 ? Math.sin(k / 160) : 0)); c.fill();
          font(c, 13, 700); c.fillStyle = PAL.fg; c.textAlign = "left"; c.fillText(ellipsize(c, `${n.title}: позвонить`, R.w - 36), R.x + 26, R.y + R.h / 2 + 4.5);
          c.restore();
        }
        c.restore();
      } });
  }
})();
