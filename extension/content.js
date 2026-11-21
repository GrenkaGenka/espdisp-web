// Мост между страницей espdisp (web/index.html) и расширением. Скрипт попадает на любые страницы localhost, но молчит,
// пока страница не назовётся (сообщение {espdExt: "page"}): чужие страницы о расширении не узнают.
//   страница -> расширение: window.postMessage({espdExt: "page", id, type, ...}) — ответ {espdExt: "ext", re: id, ...}
//   расширение -> страница: {espdExt: "ext", type: "stream" | "release" | "unlocked", ...}
let page = false;

const toPage = (m) => window.postMessage({ ...m, espdExt: "ext" }, location.origin);

window.addEventListener("message", async (e) => {
  if (e.source !== window || e.origin !== location.origin || e.data?.espdExt !== "page") return;
  page = true;
  const { id, ...m } = e.data;
  let r;
  try { r = await chrome.runtime.sendMessage(m); }
  catch (err) { r = { error: `расширение недоступно: ${err.message}` }; }  // расширение перезагрузили — нужен F5
  toPage({ ...(r ?? {}), re: id });
});

chrome.runtime.onMessage.addListener((m, _sender, reply) => {
  if (!page) return;
  toPage(m);
  reply({ ok: true });
});
