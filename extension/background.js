// Захват вкладки для страницы espdisp через chrome.tabCapture — замена getDisplayMedia, которую Chrome закрывает при
// блокировке экрана (VideoCaptureManager::OnScreenLocked закрывает все захваты экрана, окон и вкладок через
// getDisplayMedia). Захват вкладки расширением (getUserMedia, chromeMediaSource "tab") этим не затрагивается, а если
// всё же оборвался (перезагрузили страницу, вкладку, Chrome не дал захват на экране блокировки) — страница просит
// новый поток для запомненной вкладки сама, без окна выбора.
//
// Значок расширения на вкладке с видео -> вкладка запоминается (storage.local) и уходит на все открытые страницы espdisp.
// chrome.tabCapture разрешает захват вкладки только после нажатия значка на ней (как activeTab): разрешение держится,
// пока вкладку не закроют или не уведут на другой сайт — тогда значок нужно нажать снова.

const S = chrome.storage;

async function consumers() { return (await S.session.get("consumers")).consumers ?? []; }
async function setConsumers(list) { await S.session.set({ consumers: [...new Set(list)] }); }
async function target() { return (await S.local.get("target")).target ?? null; }

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

/** Новый поток (streamId, одноразовый, живёт несколько секунд) запомненной вкладки для страницы consumerTabId. */
async function streamFor(consumerTabId) {
  const t = await target();
  if (!t) return { error: "none" };
  let tab;
  try { tab = await chrome.tabs.get(t.tabId); } catch { await S.local.remove("target"); return { error: "closed" }; }
  if (tab.title && tab.title !== t.title) await S.local.set({ target: { ...t, title: tab.title } });
  for (let i = 0; ; i++) {
    try {
      const id = await chrome.tabCapture.getMediaStreamId({ targetTabId: t.tabId, consumerTabId });
      return { id, title: tab.title || t.title };
    } catch (e) {
      // вкладку уже захватывает прежний поток (значок нажали ещё раз) — страница отпускает его, пробуем снова
      if (/active stream/i.test(e.message) && i < 4) {
        await chrome.tabs.sendMessage(consumerTabId, { type: "release" }).catch(() => {});
        await sleep(400);
        continue;
      }
      return { error: /invoked|activeTab/i.test(e.message) ? "invoke" : e.message, title: t.title };
    }
  }
}

async function badge(tabId, text, title) {
  await chrome.action.setBadgeText({ tabId, text }).catch(() => {});
  if (title) await chrome.action.setTitle({ tabId, title }).catch(() => {});
}

chrome.action.onClicked.addListener(async (tab) => {
  const list = await consumers();
  if (list.includes(tab.id)) {
    await badge(tab.id, "?", "Это страница espdisp — нажмите значок на вкладке, которую нужно транслировать");
    return;
  }
  const old = await target();
  if (old && old.tabId !== tab.id) await badge(old.tabId, "", "espdisp: транслировать эту вкладку");
  await S.local.set({ target: { tabId: tab.id, title: tab.title || "" } });
  await chrome.action.setBadgeBackgroundColor({ color: "#3fb950" }).catch(() => {});
  if (!list.length) {
    await badge(tab.id, "…", "espdisp: вкладка запомнена — откройте страницу espdisp, захват начнётся сам");
    return;
  }
  let ok = false;
  for (const c of list) {
    const r = await streamFor(c);
    if (!r.id) continue;
    try { await chrome.tabs.sendMessage(c, { type: "stream", ...r }); ok = true; }
    catch { await setConsumers((await consumers()).filter((x) => x !== c)); }  // страницу закрыли или перезагрузили
  }
  await badge(tab.id, ok ? "ON" : "!", ok ? "espdisp: эта вкладка транслируется" : "espdisp: не удалось начать захват");
});

chrome.runtime.onMessage.addListener((m, sender, reply) => {
  const tabId = sender.tab?.id;
  if (tabId == null) return;
  (async () => {
    if (m.type === "hello") {
      await setConsumers([...(await consumers()), tabId]);
      const t = await target();
      return { ok: true, target: t && { title: t.title } };
    }
    if (m.type === "restore") return streamFor(tabId);
    if (m.type === "forget") {
      const t = await target();
      if (t) await badge(t.tabId, "", "espdisp: транслировать эту вкладку");
      await S.local.remove("target");
      return { ok: true };
    }
    return { error: `неизвестный запрос ${m.type}` };
  })().then(reply, (e) => reply({ error: e.message }));
  return true;  // ответ асинхронный
});

chrome.tabs.onRemoved.addListener(async (tabId) => {
  await setConsumers((await consumers()).filter((x) => x !== tabId));
  if ((await target())?.tabId === tabId) await S.local.remove("target");
});

// Экран разблокировали — страницам: если захват оборвался, пора просить новый (на экране блокировки Chrome его не даёт).
chrome.idle.onStateChanged.addListener(async (state) => {
  if (state !== "active") return;
  for (const c of await consumers()) chrome.tabs.sendMessage(c, { type: "unlocked" }).catch(() => {});
});
