// Пакеты выпуска 2.1 (описание в espd_ext.h)
#include "espd_ext.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef ESP_PLATFORM
#include <sys/time.h>
#include <time.h>
#else
int64_t espd_time_stub_unix_ms = 0;
#endif

void espd_tz_from_offset(int16_t off, char *out, uint32_t size) {
  const int a = off < 0 ? -off : off, hh = a / 60, mm = a % 60;
  // В POSIX знак обратный: "<+03>-3" — местное время на 3 ч впереди UTC
  if (mm) snprintf(out, size, "<%c%02d%02d>%s%d:%02d", off < 0 ? '-' : '+', hh, mm, off > 0 ? "-" : "", hh, mm);
  else snprintf(out, size, "<%c%02d>%s%d", off < 0 ? '-' : '+', hh, off > 0 ? "-" : "", hh);
}

uint8_t espd_time_set(const uint8_t *p, uint32_t len, bool via_usb, char *tz_out, uint32_t tz_size) {
  if (len != sizeof(EspdTimeSet)) return ESPD_RES_BAD_ARG;
  EspdTimeSet ts;
  memcpy(&ts, p, sizeof ts);
  ts.tz[sizeof ts.tz - 1] = 0;
  if ((ts.flags & ESPD_TF_SAVE_TZ) && !via_usb) return ESPD_RES_DENIED;
  if (ts.unix_ms < 1600000000000LL) return ESPD_RES_BAD_ARG;  // явно не настоящее время
  if (ts.tz[0]) snprintf(tz_out, tz_size, "%s", ts.tz);
  else espd_tz_from_offset(ts.utc_offset_min, tz_out, tz_size);
#ifdef ESP_PLATFORM
  struct timeval tv;
  tv.tv_sec = (time_t)(ts.unix_ms / 1000);
  tv.tv_usec = (suseconds_t)(ts.unix_ms % 1000) * 1000;
  settimeofday(&tv, NULL);
  setenv("TZ", tz_out, 1);
  tzset();
#else
  espd_time_stub_unix_ms = ts.unix_ms;
#endif
  return ESPD_RES_OK;
}

static void result(EspdExt *x, const EspdHdr *hdr, uint8_t status, uint32_t arg0) {
  EspdResult r;
  memset(&r, 0, sizeof r);
  r.req_id = hdr->frame_id;
  r.req_type = hdr->type;
  r.status = status;
  r.arg0 = arg0;
  x->send(x->user, ESPD_RESULT, hdr->frame_id, &r, sizeof r);
}

static uint8_t backlight(EspdExt *x, const uint8_t *p, uint32_t len, bool via_usb, uint32_t now) {
  if (len != sizeof(EspdBacklight)) return ESPD_RES_BAD_ARG;
  EspdBacklight b;
  memcpy(&b, p, sizeof b);
  const uint8_t known = ESPD_BL_SAVE | ESPD_BL_DISPLAY_OFF | ESPD_BL_DISPLAY_ON;
  if ((b.flags & ~known) || ((b.flags & ESPD_BL_DISPLAY_OFF) && (b.flags & ESPD_BL_DISPLAY_ON))) return ESPD_RES_BAD_ARG;
  if ((b.flags & ESPD_BL_SAVE) && !via_usb) return ESPD_RES_DENIED;
  EspdOffline *o = x->off;
  if (b.flags & ESPD_BL_DISPLAY_OFF) {
    // затухание, потом панель спать; GRAM сохраняется — кадры по-прежнему пишутся в неё
    x->backlight(x->user, 0, b.fade_ms);
    espd_off_display(o, false, ESPD_SR_BACKLIGHT, now);
    o->h.wait_ms(o->h.user, b.fade_ms);
    x->display(x->user, false);
    return ESPD_RES_OK;
  }
  espd_off_set_level(o, b.level);
  if (b.flags & ESPD_BL_DISPLAY_ON) {
    x->display(x->user, true);  // SLPOUT, 120 мс, DISPON — до разгорания
    espd_off_display(o, true, ESPD_SR_BACKLIGHT, now);
  }
  if (o->active != ESPD_ACT_SLEEP) x->backlight(x->user, b.level, b.fade_ms);
  if (b.flags & ESPD_BL_SAVE) x->save_level(x->user, b.level);
  return ESPD_RES_OK;
}

bool espd_ext_handle(EspdExt *x, const EspdHdr *hdr, const uint8_t *p, uint32_t len, bool via_usb, uint32_t now) {
  if (hdr->type < ESPD_RESULT) return false;  // типы выпуска 2.0 — как раньше
  uint8_t st = ESPD_RES_UNSUPPORTED;
  uint32_t arg0 = 0;
  switch (hdr->type) {
    case ESPD_TIME_SET:
      if (x->features & ESPD_F_TIME) {
        char tz[48];
        st = espd_time_set(p, len, via_usb, tz, sizeof tz);
        if (st == ESPD_RES_OK) {
          espd_off_set_time_state(x->off, ESPD_TS_PC);
          if (p[10] & ESPD_TF_SAVE_TZ) x->save_tz(x->user, tz);
        }
      }
      break;
    case ESPD_MODE_SET:
      if (x->features & ESPD_F_MODE) st = espd_off_mode_set(x->off, p, len, via_usb, now);  // + STATE
      break;
    case ESPD_BACKLIGHT:
      if (x->features & ESPD_F_BACKLIGHT) st = backlight(x, p, len, via_usb, now);
      break;
    case ESPD_LCD_CMD:
      if (x->features & ESPD_F_LCD_CMD) {
        st = espd_lcd_apply(&x->lcd, &x->lcd_state, p, len, via_usb);
        arg0 = len ? p[0] : 0;
      }
      break;
    case ESPD_RESULT:
    case ESPD_STATE:
    case ESPD_INPUT:
    case ESPD_FILE_ENTRY:
      return true;  // плата -> ПК: от ПК не ждём, молча пропустить
    default:
      break;  // FILE_*, VARS, неизвестные — UNSUPPORTED
  }
  result(x, hdr, st, arg0);
  return true;
}

void espd_ext_caps(const EspdExt *x, EspdCaps *caps, uint8_t input_mask) {
  caps->features = x->features;
  caps->api_minor = ESPD_API_MINOR;
  caps->active = x->off->active;
  caps->backlight = x->off->active == ESPD_ACT_SLEEP ? 0 : x->off->level;
  caps->input_mask = input_mask;
  caps->fs_total_kb = 0;
  caps->fs_free_kb = 0;
}
