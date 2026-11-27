// Эталонный код платы на ПК: раскладка структур proto.h против байтов web/espd.js, пакетный FRAME, белый список
// LCD_CMD, гамма подсветки, кнопка, машина состояний STREAM -> HOLD -> LOCAL, диспетчер, рендер дежурного экрана.
// Запуск: reference/fw/test/run.sh (второй аргумент — куда положить PPM дежурных экранов)
#include <math.h>

#include <algorithm>

#include <string>
#include <vector>

#include "../espd_backlight.h"
#include "../espd_batch.h"
#include "../espd_ext.h"
#include "../espd_input.h"
#include "../espd_lcd.h"
#include "../espd_local.h"
#include "../espd_offline.h"
#include "../qoi565.h"
#include "vectors.h"

static std::string hexs(const void *p, size_t n) {
  std::string s;
  char b[3];
  for (size_t i = 0; i < n; i++) { snprintf(b, 3, "%02x", ((const uint8_t *)p)[i]); s += b; }
  return s;
}

// ---- векторы web/tests/ext_vectors.json ----
static int n_payload = 0, n_board = 0, n_batch = 0;

static bool draw_rect_check(void *user, const EspdBatchRect *r, const uint8_t *data) {
  auto *v = (std::vector<std::string> *)user;
  if (r->enc == ESPD_ENC_QOI565) {
    std::vector<uint8_t> out((size_t)r->w * r->h * 2);
    if (qoi565_decode(data, r->len, r->w, r->h, out.data(), r->h, nullptr, nullptr) != QOI565_OK) return false;
    v->push_back(hexs(out.data(), out.size()));
  } else {
    v->push_back(hexs(data, r->len));
  }
  return true;
}

static void on_vector(const char *line, void *) {
  uint32_t n;
  if (vec_is(line, "kind", "batch")) {
    uint8_t *p = vec_hex(line, "payload", &n), *px = nullptr;
    uint32_t npx;
    px = vec_hex(line, "qoi_rect_px", &npx);
    const uint8_t mask = (1 << ESPD_ENC_RAW565) | (1 << ESPD_ENC_JPEG) | (1 << ESPD_ENC_QOI565) | (1 << ESPD_ENC_BATCH);
    CHECK(espd_batch_check(p, n, mask, 240, 240) == 0, "BATCH: проверка %d", espd_batch_check(p, n, mask, 240, 240));
    std::vector<std::string> got;
    CHECK(espd_batch_frame(p, n, mask, 240, 240, draw_rect_check, &got) == ESPD_ACK_OK, "BATCH: вывод");
    CHECK(got.size() == 2 && got[0] == hexs(px, npx) && got[1] == "abababababababababababababababab",
          "BATCH: содержимое областей");
    // без QOI в enc_mask, обрезанный, с лишним байтом, вне экрана — DECODE_ERROR до рисования
    CHECK(espd_batch_check(p, n, mask & ~(1 << ESPD_ENC_QOI565), 240, 240) == 4, "BATCH: кодировка не объявлена");
    CHECK(espd_batch_check(p, n - 1, mask, 240, 240) != 0, "BATCH: обрезан");
    CHECK(espd_batch_check(p, n, mask, 200, 240) == 6, "BATCH: вне экрана");
    std::vector<uint8_t> more(p, p + n);
    more.push_back(0);
    CHECK(espd_batch_check(more.data(), n + 1, mask, 240, 240) == 9, "BATCH: лишний байт");
    free(p); free(px);
    n_batch++;
  } else if (vec_is(line, "kind", "payload")) {
    uint8_t *p = vec_hex(line, "hex", &n);
    const char *name = vec_field(line, "name");
    if (!strncmp(name, "TIME_SET\"", 9)) {
      EspdTimeSet t;
      CHECK(n == sizeof t, "TIME_SET: длина");
      memcpy(&t, p, sizeof t);
      CHECK(t.unix_ms == 1795000000123LL && t.utc_offset_min == 180 && t.flags == ESPD_TF_SAVE_TZ && !strcmp(t.tz, "MSK-3"), "TIME_SET: поля");
      char tz[48];
      CHECK(espd_time_set(p, n, true, tz, sizeof tz) == ESPD_RES_OK && !strcmp(tz, "MSK-3"), "TIME_SET: применение");
      CHECK(espd_time_set(p, n, false, tz, sizeof tz) == ESPD_RES_DENIED, "TIME_SET: SAVE по UDP");
      CHECK(espd_time_stub_unix_ms == 1795000000123LL, "TIME_SET: часы");
    } else if (!strncmp(name, "MODE_SET\"", 9)) {
      EspdModeSet m;
      CHECK(n == sizeof m, "MODE_SET: длина");
      memcpy(&m, p, sizeof m);
      CHECK(m.mode == ESPD_MODE_LOCAL && m.flags == ESPD_MF_SCREEN_RESET && m.hold_after_s == 7 &&
                m.local_after_s == ESPD_LOCAL_NEVER && m.fade_ms == 150 && !strcmp(m.screen, "clock7"), "MODE_SET: поля");
    } else if (!strncmp(name, "BACKLIGHT\"", 10)) {
      EspdBacklight b;
      CHECK(n == sizeof b, "BACKLIGHT: длина");
      memcpy(&b, p, sizeof b);
      CHECK(b.level == 128 && b.flags == ESPD_BL_DISPLAY_ON && b.fade_ms == 300, "BACKLIGHT: поля");
    } else if (!strncmp(name, "LCD_MADCTL\"", 11)) {
      CHECK(espd_lcd_check(p, n, true) == ESPD_RES_OK, "LCD_CMD MADCTL: годен по USB");
      CHECK(espd_lcd_check(p, n, false) == ESPD_RES_DENIED, "LCD_CMD MADCTL SAVE: не по UDP");
    }
    free(p);
    n_payload++;
  } else if (vec_is(line, "kind", "board")) {
    uint8_t *p = vec_hex(line, "hex", &n);
    const char *name = vec_field(line, "name");
    std::string want = hexs(p, n), got;
    if (!strncmp(name, "STATE\"", 6)) {
      EspdState s;
      memset(&s, 0, sizeof s);
      s.active = ESPD_ACT_LOCAL; s.mode = ESPD_MODE_AUTO; s.time_state = ESPD_TS_PC; s.screen_epoch = 5;
      s.backlight = 0x40; s.reason = ESPD_SR_FRAME; s.hold_after_s = 7; s.local_after_s = ESPD_LOCAL_NEVER; s.fade_ms = 150;
      strcpy(s.screen, "clock7");
      got = hexs(&s, sizeof s);
    } else if (!strncmp(name, "INPUT\"", 6)) {
      EspdInput e = {ESPD_IN_BOOT, ESPD_EV_LONG, 1001, 700};
      got = hexs(&e, sizeof e);
    } else if (!strncmp(name, "RESULT\"", 7)) {
      EspdResult r = {0x1234, ESPD_LCD_CMD, ESPD_RES_DENIED, 0x26, 0xdeadbeef};
      got = hexs(&r, sizeof r);
    } else if (!strncmp(name, "CAPS64\"", 7)) {
      EspdCaps c;
      memset(&c, 0, sizeof c);
      c.width = c.height = 240; c.enc_mask = 0x07; c.rx_buffers = 3; c.udp_pace = 0x0a; c.max_payload = 24576;
      strcpy(c.profile, "c3-st7789-240"); strcpy(c.firmware, "0.9.0");
      c.features = 0x1f; c.api_minor = 1; c.active = ESPD_ACT_LOCAL; c.backlight = 128; c.input_mask = 1;
      c.fs_total_kb = 896; c.fs_free_kb = 512;
      got = hexs(&c, sizeof c);
    }
    CHECK(got == want, "%.8s: C %s != JS %s", name, got.c_str(), want.c_str());
    free(p);
    n_board++;
  }
}

// ---- LCD_CMD ----
struct LcdLog { std::vector<std::string> cmds; int delays = 0, saved = 0, forgot = 0; };
static void lcd_write(void *u, uint8_t cmd, const uint8_t *d, uint8_t n) {
  ((LcdLog *)u)->cmds.push_back(hexs(&cmd, 1) + ":" + hexs(d, n));
}
static void lcd_delay(void *u, uint32_t ms) { ((LcdLog *)u)->delays += (int)ms; }
static bool lcd_save(void *u, uint8_t, const uint8_t *, uint8_t) { ((LcdLog *)u)->saved++; return true; }
static bool lcd_forget(void *u) { ((LcdLog *)u)->forgot++; return true; }

static void test_lcd() {
  LcdLog log;
  EspdLcdHooks h = {&log, lcd_write, lcd_delay, lcd_save, lcd_forget};
  EspdLcdState st = {0x60 /* поворот 1: MX|MV */, 0};
  const uint8_t dispoff[] = {0x28, 0}, slpout[] = {0x11, 0}, mad[] = {0x36, ESPD_LCD_SAVE, 0x40};
  const uint8_t madmv[] = {0x36, 0, 0x20}, ramwr[] = {0x2C, 0}, swreset[] = {0x01, 0}, gam3[] = {0x26, 0, 3};
  const uint8_t frc[] = {0xC6, ESPD_LCD_SAVE, 0x01}, saveoff[] = {0x28, ESPD_LCD_SAVE}, forget[] = {0, ESPD_LCD_FORGET};
  CHECK(espd_lcd_apply(&h, &st, dispoff, 2, false) == ESPD_RES_OK, "DISPOFF по UDP");
  CHECK(espd_lcd_apply(&h, &st, slpout, 2, false) == ESPD_RES_OK && log.delays == 120, "SLPOUT + 120 мс");
  CHECK(espd_lcd_apply(&h, &st, mad, 3, true) == ESPD_RES_OK && log.cmds.back() == "36:20" && log.saved == 1, "MADCTL: XOR с поворотом");
  CHECK(espd_lcd_apply(&h, &st, madmv, 3, true) == ESPD_RES_DENIED, "MADCTL MV запрещён");
  CHECK(espd_lcd_apply(&h, &st, ramwr, 2, true) == ESPD_RES_DENIED, "RAMWR вне списка");
  CHECK(espd_lcd_apply(&h, &st, swreset, 2, true) == ESPD_RES_DENIED, "SWRESET вне списка");
  CHECK(espd_lcd_apply(&h, &st, gam3, 3, true) == ESPD_RES_BAD_ARG, "GAMSET 3 — не одна кривая");
  CHECK(espd_lcd_apply(&h, &st, dispoff, 3, true) == ESPD_RES_BAD_ARG, "DISPOFF с лишним байтом");
  CHECK(espd_lcd_apply(&h, &st, frc, 3, false) == ESPD_RES_DENIED, "SAVE по UDP");
  CHECK(espd_lcd_apply(&h, &st, saveoff, 2, true) == ESPD_RES_BAD_ARG, "DISPOFF не сохраняется");
  CHECK(espd_lcd_apply(&h, &st, forget, 2, true) == ESPD_RES_OK && log.forgot == 1, "FORGET");
  uint8_t pv[16] = {0xE0, 0};
  CHECK(espd_lcd_apply(&h, &st, pv, 16, true) == ESPD_RES_OK, "PVGAMCTRL 14 Б");
  CHECK(espd_lcd_apply(&h, &st, pv, 15, true) == ESPD_RES_BAD_ARG, "PVGAMCTRL 13 Б");
  st.madctl_base = 0x00;  // смена поворота: прошивка пишет base ^ mirror
  CHECK(espd_lcd_madctl(&st) == 0x40, "зеркало переживает смену поворота");
}

// ---- подсветка: гамма 2.2 целыми против pow ----
static void test_backlight() {
  espd_bl_begin(5, 200);
  CHECK(espd_bl_stub_duty == espd_bl_duty(200), "уровень после загрузки");
  double worst = 0;
  for (int l = 1; l < 256; l++) {
    const double ideal = pow(l / 255.0, 2.2) * ESPD_BL_DUTY_MAX;
    const double d = espd_bl_duty((uint8_t)l), err = fabs(d - ideal);  // в отсчётах ШИМ
    if (ideal >= 1 && err > worst) worst = err;
    CHECK(d >= 1, "уровень %d — не ноль", l);
    if (l > 1) CHECK(espd_bl_duty((uint8_t)l) >= espd_bl_duty((uint8_t)(l - 1)), "монотонность %d", l);
  }
  CHECK(espd_bl_duty(0) == 0 && espd_bl_duty(255) == ESPD_BL_DUTY_MAX, "края шкалы");
  CHECK(worst <= 0.5, "гамма: ошибка %.3f отсчёта", worst);
  espd_bl_set(0, 120);
  CHECK(espd_bl_stub_duty == 0 && espd_bl_stub_fade == 120 && espd_bl_level() == 0, "затухание");
  CHECK(80000000u / (1u << ESPD_BL_BITS) >= ESPD_BL_FREQ_HZ && ESPD_BL_FREQ_HZ >= 20000, "LEDC: 25 кГц при 11 битах от APB 80 МГц");
}

// ---- кнопка ----
static void test_button() {
  EspdButton b;
  espd_btn_init(&b, ESPD_IN_BOOT);
  EspdInput ev[3];
  std::vector<int> got;
  auto run = [&](bool p, uint32_t from, uint32_t to) {
    for (uint32_t t = from; t < to; t += 5) { int n = espd_btn_poll(&b, p, t, ev); for (int i = 0; i < n; i++) got.push_back(ev[i].event); }
  };
  run(false, 0, 100); run(true, 100, 102); run(false, 102, 200);  // дребезг 2 мс — не нажатие
  CHECK(got.empty(), "дребезг");
  run(true, 200, 300); run(false, 300, 800);  // короткое
  CHECK((got == std::vector<int>{ESPD_EV_DOWN, ESPD_EV_UP, ESPD_EV_CLICK}), "короткое: %zu событий", got.size());
  got.clear();
  run(true, 1000, 1100); run(false, 1100, 1200); run(true, 1200, 1300); run(false, 1300, 1800);  // двойное
  CHECK((got == std::vector<int>{ESPD_EV_DOWN, ESPD_EV_UP, ESPD_EV_DOWN, ESPD_EV_UP, ESPD_EV_DOUBLE}), "двойное");
  got.clear();
  run(true, 2000, 3050); run(false, 3050, 3500);  // долгое + повторы
  CHECK(got.size() >= 5 && got[0] == ESPD_EV_DOWN && got[1] == ESPD_EV_LONG && got[2] == ESPD_EV_REPEAT && got.back() == ESPD_EV_UP, "долгое");
  CHECK(b.seq == 3 + 5 + got.size(), "seq растёт на каждое событие");
}

// ---- машина состояний ----
struct OffLog {
  std::vector<std::string> ev;
  EspdState last{};
  int states = 0;
};
static void h_bl(void *u, uint8_t l, uint16_t f) { ((OffLog *)u)->ev.push_back("bl" + std::to_string(l) + "/" + std::to_string(f)); }
static void h_wait(void *u, uint32_t ms) { ((OffLog *)u)->ev.push_back("wait" + std::to_string(ms)); }
static void h_lb(void *u, const char *s) { ((OffLog *)u)->ev.push_back(std::string("local:") + s); }
static void h_le(void *u) { ((OffLog *)u)->ev.push_back("local_end"); }
static void h_black(void *u) { ((OffLog *)u)->ev.push_back("black"); }
static void h_state(void *u, const EspdState *s) { ((OffLog *)u)->last = *s; ((OffLog *)u)->states++; }
static bool h_known(void *, const char *s) { return espd_local_known(s); }

static void test_offline() {
  OffLog L;
  EspdOfflineHooks h = {&L, h_bl, h_wait, h_lb, h_le, h_black, h_state, h_known, nullptr};
  EspdOffline o;
  espd_off_init(&o, &h, 200, nullptr, 0);
  CHECK(o.active == ESPD_ACT_BOOT, "старт — BOOT");
  espd_off_tick(&o, 1600);
  CHECK(o.active == ESPD_ACT_LOCAL && L.last.reason == ESPD_SR_BOOT && L.ev.back() == "bl200/120", "BOOT -> LOCAL");
  // старая страница: HELLO, кадр не на весь экран — чёрный фон, без SCREEN_RESET
  L.ev.clear();
  espd_off_packet(&o, ESPD_HELLO, 2000);
  CHECK(o.active == ESPD_ACT_LOCAL, "HELLO не забирает экран");
  espd_off_packet(&o, ESPD_FRAME, 2100);
  bool reset = espd_off_frame_begin(&o, false, 2100);
  espd_off_frame_end(&o, 2100);
  CHECK(!reset && o.active == ESPD_ACT_STREAM, "старая страница: OK вместо SCREEN_RESET");
  CHECK((L.ev == std::vector<std::string>{"bl0/120", "wait120", "local_end", "black", "bl200/120"}), "переход в поток с затуханием");
  // тишина: HOLD через 5 с, в LOCAL старый сеанс — только через 600 с
  espd_off_tick(&o, 2100 + 5000);
  CHECK(o.active == ESPD_ACT_HOLD && L.last.reason == ESPD_SR_TIMEOUT, "STREAM -> HOLD");
  espd_off_tick(&o, 7100 + 30000);
  CHECK(o.active == ESPD_ACT_HOLD, "старый сеанс: 20 с мало");
  espd_off_packet(&o, ESPD_PING, 40000);
  CHECK(o.active == ESPD_ACT_STREAM && L.last.reason == ESPD_SR_PACKET, "HOLD -> STREAM по PING, экран не трогали");
  // новая страница: MODE_SET с MF_SCREEN_RESET, экран clock7
  uint8_t ms[40] = {ESPD_MODE_AUTO, ESPD_MF_SCREEN_RESET, 0, 0, 0, 0, 0, 0};
  strcpy((char *)ms + 8, "clock7");
  CHECK(espd_off_mode_set(&o, ms, 40, false, 40000) == ESPD_RES_OK && !strcmp(L.last.screen, "clock7"), "MODE_SET + STATE");
  CHECK(espd_off_local_after_ms(&o) == 20000, "новый сеанс: LOCAL через 20 с");
  espd_off_tick(&o, 45000);
  espd_off_tick(&o, 45000 + 20000);
  CHECK(o.active == ESPD_ACT_LOCAL && L.last.reason == ESPD_SR_TIMEOUT && L.last.screen_epoch == 2, "HOLD -> LOCAL, epoch +1");
  L.ev.clear();
  espd_off_packet(&o, ESPD_FRAME, 70000);
  reset = espd_off_frame_begin(&o, false, 70000);
  CHECK(reset, "новая страница: SCREEN_RESET");
  espd_off_packet(&o, ESPD_FRAME, 70100);
  CHECK(!espd_off_frame_begin(&o, false, 70100), "SCREEN_RESET — один раз");
  // MODE_SET(LOCAL) сразу, затем полный кадр — без чёрного и без SCREEN_RESET
  ms[0] = ESPD_MODE_LOCAL;
  espd_off_mode_set(&o, ms, 40, false, 71000);
  CHECK(o.active == ESPD_ACT_LOCAL && L.last.reason == ESPD_SR_MODE_SET, "MODE_SET(LOCAL)");
  L.ev.clear();
  CHECK(!espd_off_frame_begin(&o, true, 72000) && o.mode == ESPD_MODE_AUTO, "кадр на весь экран после LOCAL");
  CHECK(std::find(L.ev.begin(), L.ev.end(), "black") == L.ev.end(), "без заливки");
  // USB-хост пропал: HOLD сразу, LOCAL через local_after без поблажки
  espd_off_packet(&o, ESPD_HELLO, 73000);  // старый сеанс снова
  espd_off_frame_begin(&o, true, 73000);
  espd_off_link_lost(&o, 74000);
  CHECK(o.active == ESPD_ACT_HOLD && L.last.reason == ESPD_SR_LINK_LOST, "пропал USB -> HOLD");
  espd_off_tick(&o, 74000 + 20000);
  CHECK(o.active == ESPD_ACT_LOCAL && L.last.reason == ESPD_SR_LINK_LOST, "пропал USB -> LOCAL через 20 с");
  // проверки MODE_SET
  ms[0] = 3;
  CHECK(espd_off_mode_set(&o, ms, 40, true, 0) == ESPD_RES_BAD_ARG, "MODE_SET: режим 3");
  ms[0] = ESPD_MODE_STREAM; ms[1] = ESPD_MF_PERSIST;
  CHECK(espd_off_mode_set(&o, ms, 40, false, 0) == ESPD_RES_DENIED, "PERSIST по UDP");
  ms[1] = 0;
  strcpy((char *)ms + 8, "nope");
  CHECK(espd_off_mode_set(&o, ms, 40, true, 0) == ESPD_RES_NOT_FOUND, "нет экрана");
  CHECK(espd_off_mode_set(&o, ms, 39, true, 0) == ESPD_RES_BAD_ARG, "короткий MODE_SET");
  // режим STREAM: в LOCAL по тишине никогда
  strcpy((char *)ms + 8, "");
  espd_off_mode_set(&o, ms, 40, true, 100000);
  espd_off_frame_begin(&o, true, 100000);
  espd_off_tick(&o, 100000 + 5000);
  espd_off_tick(&o, 100000 + 5000 + 3600000);
  CHECK(o.active == ESPD_ACT_HOLD, "MODE_STREAM: только HOLD");
  // экран выключен и обратно
  espd_off_display(&o, false, ESPD_SR_BACKLIGHT, 200000);
  CHECK(o.active == ESPD_ACT_SLEEP && L.last.backlight == 0, "SLEEP");
  espd_off_display(&o, true, ESPD_SR_BACKLIGHT, 200100);
  CHECK(o.active == ESPD_ACT_HOLD, "из SLEEP — в прежнее");
}

// ---- диспетчер ----
struct ExtLog { std::vector<std::pair<uint8_t, std::string>> sent; int disp_on = 0, disp_off = 0; uint8_t level = 0; };
static void x_send(void *u, uint8_t t, uint16_t, const void *p, uint32_t n) { ((ExtLog *)u)->sent.push_back({t, hexs(p, n)}); }
static void x_bl(void *u, uint8_t l, uint16_t) { ((ExtLog *)u)->level = l; }
static void x_disp(void *u, bool on) { (on ? ((ExtLog *)u)->disp_on : ((ExtLog *)u)->disp_off)++; }
static void x_savel(void *, uint8_t) {}
static void x_savetz(void *, const char *) {}

static void test_ext() {
  OffLog L;
  EspdOfflineHooks h = {&L, h_bl, h_wait, h_lb, h_le, h_black, h_state, h_known, nullptr};
  EspdOffline o;
  espd_off_init(&o, &h, 200, nullptr, 0);
  LcdLog lcd;
  ExtLog X;
  EspdExt x = {&X, x_send, x_bl, x_disp, x_savel, x_savetz, &o, {&lcd, lcd_write, lcd_delay, lcd_save, lcd_forget}, {0, 0},
               ESPD_F_TIME | ESPD_F_MODE | ESPD_F_BACKLIGHT | ESPD_F_LCD_CMD | ESPD_F_INPUT};
  EspdHdr hdr;
  memset(&hdr, 0, sizeof hdr);
  hdr.frame_id = 0x1234;
  hdr.type = ESPD_LCD_CMD;
  const uint8_t gam[] = {0x26, 0, 3};
  CHECK(espd_ext_handle(&x, &hdr, gam, 3, true, 0), "LCD_CMD обработан");
  CHECK(X.sent.back().first == ESPD_RESULT && X.sent.back().second == "34121a0426000000" "00000000", "RESULT BAD_ARG: %s", X.sent.back().second.c_str());
  hdr.type = ESPD_BACKLIGHT;
  const uint8_t off[8] = {0, ESPD_BL_DISPLAY_OFF, 100, 0};
  espd_ext_handle(&x, &hdr, off, 8, false, 1000);
  CHECK(X.disp_off == 1 && o.active == ESPD_ACT_SLEEP && X.level == 0, "BACKLIGHT DISPLAY_OFF -> SLEEP");
  const uint8_t on[8] = {150, ESPD_BL_DISPLAY_ON, 100, 0};
  espd_ext_handle(&x, &hdr, on, 8, false, 2000);
  CHECK(X.disp_on == 1 && o.active == ESPD_ACT_BOOT && X.level == 150 && o.level == 150, "BACKLIGHT DISPLAY_ON");
  hdr.type = ESPD_FILE_BEGIN;
  espd_ext_handle(&x, &hdr, off, 8, true, 0);
  CHECK(X.sent.back().second.substr(4, 4) == "1008", "FILE_BEGIN -> UNSUPPORTED");
  hdr.type = ESPD_PING;
  CHECK(!espd_ext_handle(&x, &hdr, nullptr, 0, true, 0), "типы 2.0 — не наши");
  EspdCaps caps;
  memset(&caps, 0, sizeof caps);
  espd_ext_caps(&x, &caps, 1);
  CHECK(caps.features == 0x1f && caps.api_minor == 1 && caps.backlight == 150 && caps.input_mask == 1, "хвост CAPS");
  char tz[24];
  espd_tz_from_offset(180, tz, sizeof tz);
  CHECK(!strcmp(tz, "<+03>-3"), "tz +180: %s", tz);
  espd_tz_from_offset(330, tz, sizeof tz);
  CHECK(!strcmp(tz, "<+0530>-5:30"), "tz +330: %s", tz);
  espd_tz_from_offset(-300, tz, sizeof tz);
  CHECK(!strcmp(tz, "<-05>5"), "tz -300: %s", tz);
}

// ---- рендер дежурного экрана в «панель» на ПК ----
struct Fb { uint8_t px[ESPD_LCD_W * ESPD_LCD_H * 2]; int writes = 0, waits = 0, inflight = 0; };
static void p_write(void *u, uint16_t x, uint16_t y, uint16_t w, uint16_t h, const uint8_t *px) {
  Fb *f = (Fb *)u;
  CHECK(f->inflight == 0, "write без wait: DMA ещё занят");
  for (int r = 0; r < h; r++) memcpy(f->px + ((y + r) * ESPD_LCD_W + x) * 2, px + r * w * 2, w * 2);
  f->writes++;
  f->inflight = 1;
}
static void p_wait(void *u) { ((Fb *)u)->waits++; ((Fb *)u)->inflight = 0; }

static uint16_t at(const Fb &f, int x, int y) { return (uint16_t)(f.px[(y * ESPD_LCD_W + x) * 2] << 8 | f.px[(y * ESPD_LCD_W + x) * 2 + 1]); }

static void save_ppm(const Fb &f, const std::string &path) {
  FILE *o = fopen(path.c_str(), "wb");
  if (!o) return;
  fprintf(o, "P6 %d %d 255\n", ESPD_LCD_W, ESPD_LCD_H);
  for (int i = 0; i < ESPD_LCD_W * ESPD_LCD_H; i++) {
    const uint16_t v = (uint16_t)(f.px[2 * i] << 8 | f.px[2 * i + 1]);
    const uint8_t rgb[3] = {(uint8_t)((v >> 11) * 255 / 31), (uint8_t)(((v >> 5) & 63) * 255 / 63), (uint8_t)((v & 31) * 255 / 31)};
    fwrite(rgb, 1, 3, o);
  }
  fclose(o);
}

static void test_local(const char *out_dir) {
  static Fb fb;
  static uint8_t s0[ESPD_STRIP_BYTES], s1[ESPD_STRIP_BYTES];
  uint8_t *strips[2] = {s0, s1};
  EspdPanelHooks panel = {&fb, p_write, p_wait};
  EspdLocalInfo a = {"0.9.0", "192.168.1.77", "Home", 2, true, 12, 34, 56, 27, 11, 5};
  espd_local_render("clock7", &a, 0x3F, strips, &panel);
  CHECK(fb.writes == 6 && fb.waits == 6 && fb.inflight == 0, "6 полос, каждая дождалась DMA");
  // «8» в часах? 12:34 — сегмент a у «2» (x 66..92, y 56..65) горит, у «1» — нет
  CHECK(at(fb, 70, 60) == 0xFD20 && at(fb, 14, 60) == 0x2104, "7 сегментов: 2 и 1");
  CHECK(at(fb, 0, 226) == 0xFD20 && at(fb, 239, 226) == 0x2104, "полоса секунд 56/60");
  if (out_dir) save_ppm(fb, std::string(out_dir) + "/local_clock7.ppm");
  EspdLocalInfo b = a;
  b.ss = 57;
  CHECK(espd_local_dirty("clock7", &a, &b) == 0x2E, "смена секунды: двоеточие и полоса секунд");
  b.ss = 56; b.mm = 35;
  CHECK(espd_local_dirty("clock7", &a, &b) == 0x0E, "смена минуты: только цифры");
  fb.writes = 0;
  espd_local_render("clock7", &b, espd_local_dirty("clock7", &a, &b), strips, &panel);
  CHECK(fb.writes == 3, "перерисованы 3 полосы");
  EspdLocalInfo st = {"0.9.0", "", "", 0, false, 0, 0, 0, 0, 0, 0};
  espd_local_render("status", &st, 0x3F, strips, &panel);
  CHECK(at(fb, 120, 0) == 0 && at(fb, 239, 239) == 0, "фон чёрный");
  if (out_dir) save_ppm(fb, std::string(out_dir) + "/local_status.ppm");
  CHECK(espd_local_known("clock7") && !espd_local_known("x"), "известные экраны");
}

int main(int argc, char **argv) {
  const char *path = argc > 1 ? argv[1] : "web/tests/ext_vectors.json";
  const char *out_dir = argc > 2 ? argv[2] : nullptr;
  if (vec_each(path, on_vector, nullptr) < 0) return 2;
  CHECK(n_batch == 1 && n_payload == 4 && n_board == 4, "векторов: batch %d, payload %d, board %d", n_batch, n_payload, n_board);
  test_lcd();
  test_backlight();
  test_button();
  test_offline();
  test_ext();
  test_local(out_dir);
  if (g_fail) { fprintf(stderr, "fw: %d провалов\n", g_fail); return 1; }
  printf("OK: эталон платы — структуры = байты espd.js (%d+%d), BATCH, LCD_CMD, подсветка 25 кГц, кнопка, "
         "STREAM/HOLD/LOCAL, диспетчер, дежурный экран полосами\n", n_payload, n_board);
  return 0;
}
