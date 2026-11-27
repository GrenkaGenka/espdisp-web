// ============================================================
// Кнопка BOOT (GPIO9 у C3 SuperMini, активный низкий, подтяжка вверх) -> события INPUT.
// Опрос раз в 5–10 мс из loop или таймера: дребезг 25 мс, двойное — второе нажатие в 300 мс, долгое — 600 мс,
// повтор — раз в 200 мс после долгого. CLICK приходит с задержкой окна двойного (300 мс); кому нужна мгновенная
// реакция — DOWN. Нажатие во время сброса уводит C3 в загрузчик — это нормально.
// ============================================================
#pragma once

#include <stdint.h>

#include "proto.h"

#define ESPD_BTN_DEBOUNCE_MS 25
#define ESPD_BTN_DOUBLE_MS 300
#define ESPD_BTN_LONG_MS 600
#define ESPD_BTN_REPEAT_MS 200

struct EspdButton {
  uint8_t source;        // EspdInputSource
  bool raw, pressed;     // сырое и устойчивое состояние
  bool long_sent;
  uint8_t clicks;        // нажатий в окне двойного
  uint32_t raw_ms;       // смена сырого состояния
  uint32_t down_ms, up_ms, repeat_ms;
  uint32_t repeats;
  uint16_t seq;          // общий счётчик событий — EspdInput.seq
};

void espd_btn_init(EspdButton *b, uint8_t source);

// Опрос: pressed — уровень кнопки (true = нажата). Событий за вызов — до 3 (UP + CLICK/DOUBLE бывают вместе),
// возвращает их число
int espd_btn_poll(EspdButton *b, bool pressed, uint32_t now_ms, EspdInput out[3]);
