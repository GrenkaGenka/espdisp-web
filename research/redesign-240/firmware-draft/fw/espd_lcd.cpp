// LCD_CMD по белому списку (описание в espd_lcd.h)
#include "espd_lcd.h"

const EspdLcdRule *espd_lcd_rule(uint8_t cmd) {
  for (const EspdLcdRule &r : ESPD_LCD_WHITELIST)
    if (r.cmd == cmd) return &r;
  return nullptr;
}

uint8_t espd_lcd_check(const uint8_t *p, uint32_t len, bool via_usb) {
  if (len < 2 || len > 2u + ESPD_LCD_MAX_DATA) return ESPD_RES_BAD_ARG;
  const uint8_t cmd = p[0], flags = p[1], n = (uint8_t)(len - 2);
  if (flags & ~(ESPD_LCD_SAVE | ESPD_LCD_FORGET)) return ESPD_RES_BAD_ARG;
  if ((flags & (ESPD_LCD_SAVE | ESPD_LCD_FORGET)) && !via_usb) return ESPD_RES_DENIED;  // запись NVS — только USB
  if (flags & ESPD_LCD_FORGET) return ESPD_RES_OK;
  const EspdLcdRule *r = espd_lcd_rule(cmd);
  if (!r) return ESPD_RES_DENIED;
  if (n != r->len) return ESPD_RES_BAD_ARG;
  if ((flags & ESPD_LCD_SAVE) && !(r->flags & ESPD_LCDR_SAVEABLE)) return ESPD_RES_BAD_ARG;
  const uint8_t v = n ? p[2] : 0;
  if ((r->flags & ESPD_LCDR_MIRROR) && (v & ~ESPD_LCD_MADCTL_MIRROR)) return ESPD_RES_DENIED;  // MV/RGB — не трогать
  if (r->flags & ESPD_LCDR_ONEOF) {
    const bool ok = cmd == 0x26 ? (v == 1 || v == 2 || v == 4 || v == 8) : (v == 0x00 || v == 0x04);
    if (!ok) return ESPD_RES_BAD_ARG;
  }
  return ESPD_RES_OK;
}

uint8_t espd_lcd_apply(const EspdLcdHooks *h, EspdLcdState *st, const uint8_t *p, uint32_t len, bool via_usb) {
  const uint8_t res = espd_lcd_check(p, len, via_usb);
  if (res != ESPD_RES_OK) return res;
  const uint8_t cmd = p[0], flags = p[1], n = (uint8_t)(len - 2);
  if (flags & ESPD_LCD_FORGET) return h->forget(h->user) ? ESPD_RES_OK : ESPD_RES_BUSY;
  const EspdLcdRule *r = espd_lcd_rule(cmd);
  if (r->flags & ESPD_LCDR_MIRROR) {
    st->madctl_mirror = p[2];
    const uint8_t m = espd_lcd_madctl(st);
    h->write(h->user, cmd, &m, 1);
  } else {
    h->write(h->user, cmd, p + 2, n);
  }
  if (r->flags & ESPD_LCDR_WAIT120) h->delay_ms(h->user, 120);
  if ((flags & ESPD_LCD_SAVE) && !h->save(h->user, cmd, p + 2, n)) return ESPD_RES_BUSY;
  return ESPD_RES_OK;
}
