// Кнопка -> INPUT (описание в espd_input.h)
#include "espd_input.h"

#include <string.h>

void espd_btn_init(EspdButton *b, uint8_t source) {
  memset(b, 0, sizeof *b);
  b->source = source;
}

static int emit(EspdButton *b, EspdInput *out, int n, uint8_t ev, uint32_t value) {
  out[n].source = b->source;
  out[n].event = ev;
  out[n].seq = ++b->seq;
  out[n].value = value;
  return n + 1;
}

int espd_btn_poll(EspdButton *b, bool pressed, uint32_t now, EspdInput out[3]) {
  int n = 0;
  if (pressed != b->raw) { b->raw = pressed; b->raw_ms = now; }
  if (b->raw != b->pressed && now - b->raw_ms >= ESPD_BTN_DEBOUNCE_MS) {
    b->pressed = b->raw;
    if (b->pressed) {
      b->down_ms = now;
      b->long_sent = false;
      b->repeats = 0;
      n = emit(b, out, n, ESPD_EV_DOWN, 0);
    } else {
      const uint32_t held = now - b->down_ms;
      n = emit(b, out, n, ESPD_EV_UP, held);
      if (!b->long_sent) {
        b->clicks++;
        b->up_ms = now;
        if (b->clicks >= 2) { n = emit(b, out, n, ESPD_EV_DOUBLE, 2); b->clicks = 0; }
      } else {
        b->clicks = 0;
      }
    }
  }
  if (b->pressed) {
    if (!b->long_sent && now - b->down_ms >= ESPD_BTN_LONG_MS) {
      b->long_sent = true;
      b->clicks = 0;
      b->repeat_ms = now;
      n = emit(b, out, n, ESPD_EV_LONG, now - b->down_ms);
    } else if (b->long_sent && now - b->repeat_ms >= ESPD_BTN_REPEAT_MS) {
      b->repeat_ms = now;
      n = emit(b, out, n, ESPD_EV_REPEAT, ++b->repeats);
    }
  } else if (b->clicks == 1 && now - b->up_ms >= ESPD_BTN_DOUBLE_MS) {
    b->clicks = 0;
    n = emit(b, out, n, ESPD_EV_CLICK, 1);
  }
  return n;
}
