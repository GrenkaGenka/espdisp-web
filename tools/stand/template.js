// Образец черновика: скопировать во временную папку и переписать. Помощники web/scenes.js (stage, label, tones, track,
// reply, lvEnter, lvRet, hash01 …) доступны без import. Своё — в этом файле, имена с приставкой сцены (здесь dm).
const DM_MS = 600;  // смена минуты: новое время въезжает снизу

/** Своя раскладка на каждый экран: квадрат и широкий. Пиксели экрана; y текста — базовая линия. */
function dmLayout(W, H) {
  return W > H * 1.2
    ? { align: "left", time: [24, 176, 128], roll: [16, 72, W - 32, 112], date: [24, 236], bar: [24, 272, W - 48, 16] }
    : { align: "center", time: [W / 2, Math.round(H * 0.55), Math.round(W * 0.36)], roll: [0, Math.round(H * 0.26), W, Math.round(H * 0.32)],
      date: [W / 2, Math.round(H * 0.72)], bar: [Math.round(W * 0.08), Math.round(H * 0.84), Math.round(W * 0.84), Math.round(H * 0.05)] };
}

const DRAFT = {
  source: "clock",            // "clock" — часы, "ambient" — заставка
  id: "demo", name: "Образец",
  concept: "Крупное время и шкала секунд.",
  params: [
    { key: "seconds", type: "bool", label: "Шкала секунд", def: true },
    { key: "accent", type: "color", label: "Цвет даты и шкалы", theme: "accent" },
  ],
  period: (p) => (p.seconds ? 1000 : 60000),
  draw(c, st, p, th, W, H, mem) {
    const now = st.now, L = dmLayout(W, H), k = Math.min(W, H) / 240, acc = exact565(p.accent);
    // время: track помнит прежнее значение и момент смены, prog — доля перехода 0…1
    const m = track(mem, "hm", `${P2(st.H)}:${P2(st.M)}`, now), q = easeOutCubic(prog(m, now, DM_MS));
    const [tx, ty, px] = L.time, [rx, ry, rw, rh] = L.roll, put = (s, dy) => label(c, th, [s], tx, ty + dy, px, th.fg, { weight: 700, align: L.align, maxW: W - 32 });
    c.save();
    c.beginPath(); c.rect(rx, ry, rw, rh); c.clip();
    if (q < 1) put(m.p, -rh * q);
    put(m.v, Math.round(rh * (1 - q)));
    c.restore();
    label(c, th, dateLines(st.d), L.date[0], L.date[1], 22 * k, acc, { align: L.align, maxW: W - 32 });
    if (p.seconds) {
      const [x, y, w, h] = L.bar, n = Math.floor(w / 10), on = Math.round((st.S / 59) * n);
      c.fillStyle = acc;
      for (let i = 0; i < n; i++) {
        const bx = Math.round(x + (i * w) / n), bw = Math.max(2, Math.floor(w / n) - 2);
        if (i < on) c.fillRect(bx, y, bw, h);
        else c.fillRect(bx, y + h - 2, bw, 2);  // погашенное — чертой полного цвета, не серым
      }
    }
    // движение — одна рамка с первого кадра до последнего; в покое — только срок следующей смены
    return reply(mem, now, p.seconds ? toSec(now) : toMin(now), [moving(m, now, DM_MS, 0, L.roll)], { slow: reduced(p) });
  },
};
