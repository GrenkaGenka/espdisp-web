// Офлайн-режим STREAM -> HOLD -> LOCAL (описание в espd_offline.h)
#include "espd_offline.h"

#include <string.h>

static void notify(EspdOffline *o) {
  if (!o->h.send_state) return;
  EspdState st;
  espd_off_state(o, &st);
  o->h.send_state(o->h.user, &st);
}

static void set_active(EspdOffline *o, uint8_t a, uint8_t reason, uint32_t now) {
  if (o->active == a) return;
  o->active = a;
  o->reason = reason;
  o->since_ms = now;
  notify(o);
}

static void fade_out(EspdOffline *o) {
  o->h.backlight(o->h.user, 0, o->fade_ms);
  if (o->fade_ms) o->h.wait_ms(o->h.user, o->fade_ms);
}

static void enter_local(EspdOffline *o, uint8_t reason, uint32_t now) {
  if (o->active == ESPD_ACT_LOCAL || o->active == ESPD_ACT_SLEEP) return;
  fade_out(o);  // скрыть построчную отрисовку
  o->h.local_begin(o->h.user, o->screen);
  o->pc_screen = false;
  o->screen_epoch++;
  o->h.backlight(o->h.user, o->level, o->fade_ms);
  set_active(o, ESPD_ACT_LOCAL, reason, now);
}

void espd_off_init(EspdOffline *o, const EspdOfflineHooks *h, uint8_t level, const EspdModeSet *saved, uint32_t now) {
  memset(o, 0, sizeof *o);
  o->h = *h;
  o->active = ESPD_ACT_BOOT;
  o->mode = ESPD_MODE_AUTO;
  o->level = level;
  o->hold_s = ESPD_HOLD_AFTER_S_DEF;
  o->local_s = ESPD_LOCAL_AFTER_S_DEF;
  o->fade_ms = ESPD_FADE_MS_DEF;
  strcpy(o->screen, "status");
  if (saved) {
    if (saved->mode == ESPD_MODE_STREAM) o->mode = ESPD_MODE_STREAM;
    if (saved->hold_after_s) o->hold_s = saved->hold_after_s;
    if (saved->local_after_s) o->local_s = saved->local_after_s;
    if (saved->fade_ms) o->fade_ms = saved->fade_ms;
    if (saved->screen[0]) { memcpy(o->screen, saved->screen, sizeof o->screen); o->screen[31] = 0; }
  }
  o->since_ms = o->last_rx_ms = now;
}

uint32_t espd_off_local_after_ms(const EspdOffline *o) {
  if (o->mode == ESPD_MODE_STREAM || o->local_s == ESPD_LOCAL_NEVER) return UINT32_MAX;
  if (o->hello_seen && !o->page_new && !o->link_lost) return ESPD_LOCAL_AFTER_LEGACY_S * 1000u;
  return o->local_s * 1000u;
}

void espd_off_packet(EspdOffline *o, uint8_t type, uint32_t now) {
  o->last_rx_ms = now;
  o->link_lost = false;
  if (type == ESPD_HELLO) {  // новый сеанс: пока страница не скажет MODE_SET с MF_SCREEN_RESET — «старая»
    o->hello_seen = true;
    o->page_new = false;
  }
  if (o->active == ESPD_ACT_HOLD) set_active(o, ESPD_ACT_STREAM, ESPD_SR_PACKET, now);
}

bool espd_off_frame_begin(EspdOffline *o, bool full_screen, uint32_t now) {
  bool reset = false;
  if (!o->pc_screen) {  // экран был платы (BOOT / LOCAL / SLEEP из LOCAL) — отдать его потоку
    if (o->active != ESPD_ACT_SLEEP) { fade_out(o); o->fade_in_pending = true; }
    o->h.local_end(o->h.user);
    if (!full_screen) {
      o->h.fill_black(o->h.user);
      reset = o->page_new;  // старой странице SCREEN_RESET не понять — ей просто OK
    }
    o->pc_screen = true;
  }
  if (o->mode == ESPD_MODE_LOCAL) o->mode = ESPD_MODE_AUTO;
  if (o->active == ESPD_ACT_SLEEP) o->sleep_from = ESPD_ACT_STREAM;  // рисуем в GRAM, экран не будим
  else set_active(o, ESPD_ACT_STREAM, ESPD_SR_FRAME, now);
  return reset;
}

void espd_off_frame_end(EspdOffline *o, uint32_t now) {
  (void)now;
  if (!o->fade_in_pending) return;
  o->fade_in_pending = false;
  o->h.backlight(o->h.user, o->level, o->fade_ms);
}

uint8_t espd_off_mode_set(EspdOffline *o, const uint8_t *p, uint32_t len, bool via_usb, uint32_t now) {
  if (len != sizeof(EspdModeSet)) return ESPD_RES_BAD_ARG;
  EspdModeSet ms;
  memcpy(&ms, p, sizeof ms);
  ms.screen[sizeof ms.screen - 1] = 0;
  if (ms.mode > ESPD_MODE_LOCAL || (ms.flags & ~(ESPD_MF_PERSIST | ESPD_MF_SCREEN_RESET))) return ESPD_RES_BAD_ARG;
  if ((ms.flags & ESPD_MF_PERSIST) && !via_usb) return ESPD_RES_DENIED;
  if (ms.screen[0] && !(o->h.screen_known && o->h.screen_known(o->h.user, ms.screen))) return ESPD_RES_NOT_FOUND;

  if (ms.hold_after_s) o->hold_s = ms.hold_after_s;
  if (ms.local_after_s) o->local_s = ms.local_after_s;
  if (ms.fade_ms) o->fade_ms = ms.fade_ms;
  o->page_new = (ms.flags & ESPD_MF_SCREEN_RESET) != 0;
  const bool new_screen = ms.screen[0] && strcmp(ms.screen, o->screen) != 0;
  if (ms.screen[0]) memcpy(o->screen, ms.screen, sizeof o->screen);
  o->mode = ms.mode;
  if (ms.mode == ESPD_MODE_LOCAL) {
    if (o->active == ESPD_ACT_LOCAL && new_screen) o->h.local_begin(o->h.user, o->screen);  // сменить экран
    enter_local(o, ESPD_SR_MODE_SET, now);
  } else if (o->active == ESPD_ACT_LOCAL && new_screen) {
    o->h.local_begin(o->h.user, o->screen);
  }
  if ((ms.flags & ESPD_MF_PERSIST) && ms.mode != ESPD_MODE_LOCAL && o->h.persist) {
    EspdModeSet cur = ms;
    cur.hold_after_s = o->hold_s;
    cur.local_after_s = o->local_s;
    cur.fade_ms = o->fade_ms;
    memcpy(cur.screen, o->screen, sizeof cur.screen);
    o->h.persist(o->h.user, &cur);
  }
  notify(o);  // STATE в ответ на MODE_SET — всегда, даже без смены состояния
  return ESPD_RES_OK;
}

void espd_off_link_lost(EspdOffline *o, uint32_t now) {
  if (o->link_lost) return;
  o->link_lost = true;
  if (o->active == ESPD_ACT_STREAM) set_active(o, ESPD_ACT_HOLD, ESPD_SR_LINK_LOST, now);
}

void espd_off_display(EspdOffline *o, bool on, uint8_t reason, uint32_t now) {
  if (!on && o->active != ESPD_ACT_SLEEP) {
    o->sleep_from = o->active;
    o->h.backlight(o->h.user, 0, o->fade_ms);
    set_active(o, ESPD_ACT_SLEEP, reason, now);
  } else if (on && o->active == ESPD_ACT_SLEEP) {
    set_active(o, o->sleep_from, reason, now);
    o->h.backlight(o->h.user, o->level, o->fade_ms);
  }
}

void espd_off_set_level(EspdOffline *o, uint8_t level) { o->level = level; }

void espd_off_set_time_state(EspdOffline *o, uint8_t ts) { o->time_state = ts; }

void espd_off_tick(EspdOffline *o, uint32_t now) {
  switch (o->active) {
    case ESPD_ACT_BOOT:
      if (now - o->since_ms >= ESPD_BOOT_SPLASH_MS) enter_local(o, ESPD_SR_BOOT, now);
      break;
    case ESPD_ACT_STREAM:
      if (o->hold_s != 0xFFFF && now - o->last_rx_ms >= o->hold_s * 1000u)
        set_active(o, ESPD_ACT_HOLD, ESPD_SR_TIMEOUT, now);
      break;
    case ESPD_ACT_HOLD: {
      const uint32_t after = espd_off_local_after_ms(o);
      if (after != UINT32_MAX && now - o->since_ms >= after)
        enter_local(o, o->link_lost ? ESPD_SR_LINK_LOST : ESPD_SR_TIMEOUT, now);
      break;
    }
    default:
      break;
  }
}

void espd_off_state(const EspdOffline *o, EspdState *st) {
  memset(st, 0, sizeof *st);
  st->active = o->active;
  st->mode = o->mode;
  st->time_state = o->time_state;
  st->screen_epoch = o->screen_epoch;
  st->backlight = o->active == ESPD_ACT_SLEEP ? 0 : o->level;
  st->reason = o->reason;
  st->hold_after_s = o->hold_s;
  st->local_after_s = o->local_s;
  st->fade_ms = o->fade_ms;
  memcpy(st->screen, o->screen, sizeof st->screen);
}
