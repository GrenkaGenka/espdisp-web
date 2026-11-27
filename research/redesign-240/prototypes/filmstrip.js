// отладка: кадры сцены в заданные моменты t
window.film = (id, times, cols = 4) => {
  const s = SCENES.find((x) => x.id === id), n = times.length, rows = Math.ceil(n / cols);
  let cv = document.getElementById("film");
  if (!cv) { cv = document.createElement("canvas"); cv.id = "film"; cv.style = "position:fixed;left:0;top:0;z-index:99;background:#333;image-rendering:pixelated"; document.body.append(cv); cv.onclick = () => cv.remove(); }
  cv.width = cols * 244; cv.height = rows * 244;
  const o = cv.getContext("2d"); o.fillStyle = "#333"; o.fillRect(0, 0, cv.width, cv.height);
  const mem = {};
  const w = new OffscreenCanvas(240, 240), x = w.getContext("2d");
  // прогон пружин/интеграторов: шагаем по 33 мс от первого t
  let ti = 0; const t0 = times[0];
  for (let t = Math.max(0, t0 - 3000); t <= times[n - 1]; t += 33) {
    x.save(); s.draw(x, t, MOCK, mem); x.restore();
    while (ti < n && t + 33 > times[ti]) { x.save(); s.draw(x, times[ti], MOCK, mem); x.restore(); o.drawImage(w, (ti % cols) * 244, Math.floor(ti / cols) * 244); o.fillStyle = "#ff0"; o.font = "11px monospace"; o.fillText(times[ti], (ti % cols) * 244 + 4, Math.floor(ti / cols) * 244 + 236); ti++; }
  }
  return "ok";
};
