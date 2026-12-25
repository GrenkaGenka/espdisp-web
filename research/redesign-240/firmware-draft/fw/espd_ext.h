// ============================================================
// Разбор пакетов выпуска 2.1 в прошивке: один вызов из существующего диспетчера пакетов.
//
//   // после проверки CRC, для любого пакета от ПК:
//   espd_off_packet(&g_off, hdr.type, millis());
//   if (espd_ext_handle(&g_ext, &hdr, payload, hdr.len, via_usb, millis())) return;  // TIME_SET, MODE_SET, …
//   // дальше — как было: HELLO, FRAME (с espd_off_frame_begin/end и ENC_BATCH), CONFIG, PING, WIFI_*
//
// Ответы (RESULT, STATE) уходят через hooks.send тому, кто прислал запрос. Неизвестные типы ≥ 15 (FILE_*,
// VARS) — RESULT UNSUPPORTED: страница их и не шлёт без бита в CAPS.features, но так видно ошибку.
// ============================================================
#pragma once

#include <stdint.h>

#include "espd_lcd.h"
#include "espd_offline.h"
#include "proto.h"

struct EspdExt {
  void *user;
  // Отправить пакет type с frame_id и payload тому же собеседнику (USB или UDP-адрес запроса)
  void (*send)(void *user, uint8_t type, uint16_t frame_id, const void *payload, uint32_t len);
  // Подсветка: перейти к level за fade_ms (espd_bl_set); display — DISPOFF+SLPIN (false) / SLPOUT+120 мс+DISPON (true)
  void (*backlight)(void *user, uint8_t level, uint16_t fade_ms);
  void (*display)(void *user, bool on);
  void (*save_level)(void *user, uint8_t level);  // NVS
  void (*save_tz)(void *user, const char *tz);    // NVS
  EspdOffline *off;
  EspdLcdHooks lcd;
  EspdLcdState lcd_state;
  uint32_t features;  // что объявлено в CAPS.features — остальное отвечает UNSUPPORTED
};

// true — пакет выпуска 2.1 обработан (ответ отправлен)
bool espd_ext_handle(EspdExt *x, const EspdHdr *hdr, const uint8_t *p, uint32_t len, bool via_usb, uint32_t now);

// TIME_SET: часы и зона. EspdResStatus. На ПК (без ESP_PLATFORM) — только запоминает (espd_time_stub_*)
uint8_t espd_time_set(const uint8_t *p, uint32_t len, bool via_usb, char *tz_out, uint32_t tz_size);

// POSIX TZ из смещения в минутах (+180 -> "<+03>-3", +330 -> "<+0530>-5:30", −300 -> "<-05>5")
void espd_tz_from_offset(int16_t offset_min, char *out, uint32_t size);

// Заполнить хвост CAPS выпуска 2.1 (после полей 2.0)
void espd_ext_caps(const EspdExt *x, EspdCaps *caps, uint8_t input_mask);

#ifndef ESP_PLATFORM
extern int64_t espd_time_stub_unix_ms;
#endif
