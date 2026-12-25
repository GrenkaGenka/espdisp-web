# Эталонный код платы для выпуска 2.1

Готовые к вставке модули для прошивки ESP32-C3 SuperMini + ST7789 240×240. Сама прошивка в этом репозитории не
лежит. Здесь только то, что протокол требует от платы, проверенное на ПК против байтов `web/espd.js`. Протокол
описан в [docs/protocol.md](../../docs/protocol.md#выпуск-21), структуры — в [reference/proto.h](../proto.h).

| Файл | Что | Зависимости |
|---|---|---|
| `qoi565.h/.c` | декодер QOI-565: потоковый, порциями в SPI-буфер, без malloc | только `string.h`; чистый C99, собирается и как C++ |
| `espd_batch.h/.cpp` | пакетный FRAME: проверка целиком до рисования, перебор областей | `proto.h` |
| `espd_offline.h/.cpp` | машина состояний STREAM → HOLD → LOCAL (+ BOOT, SLEEP), MODE_SET, STATE | `proto.h`, обработчики |
| `espd_local.h/.cpp` | дежурные экраны `status` и `clock7` полосами 240×40, шрифт 5×7, 7-сегментные цифры | обработчики панели |
| `espd_lcd.h/.cpp` | LCD_CMD: белый список, зеркало MADCTL поверх поворота, сохранение в NVS | `proto.h`, обработчики |
| `espd_backlight.h/.cpp` | подсветка: LEDC 25 кГц, 11 бит, гамма 2,2 таблицей, аппаратное затухание | `driver/ledc.h` (ESP-IDF) |
| `espd_input.h/.cpp` | кнопка BOOT → INPUT: дребезг, клик, двойное, долгое, повтор | — |
| `espd_ext.h/.cpp` | диспетчер типов 15–27 и RESULT, TIME_SET (`settimeofday` + TZ), хвост CAPS | всё выше |
| `test/` | проверка на ПК: `sh reference/fw/test/run.sh` | cc, c++ |

Всё, что касается железа, вынесено в обработчики (структуры `*Hooks`). На ПК вместо ESP-IDF работают заглушки
(`#ifndef ESP_PLATFORM`), поэтому тесты собираются системным `cc`/`c++` с `-Wall -Wextra -Werror`.

## Встраивание по шагам

1. **proto.h.** Скопировать `reference/proto.h` в `include/proto.h` прошивки. CAPS теперь 64 Б: заполнить хвост
   через `espd_ext_caps(&ext, &caps, input_mask)` и отправлять `sizeof(EspdCaps)`. В `enc_mask` добавить
   `1 << ESPD_ENC_QOI565` и `1 << ESPD_ENC_BATCH`. В `features` — биты только того, что действительно встроено.
2. **QOI-565 в выводе FRAME.** Рядом с RAW565 и JPEG:
   ```c
   // payload целиком в приёмном буфере, CRC проверен
   qoi565_dec d;  // ~150 Б, можно на стеке
   qoi565_begin(&d, payload, len, (uint32_t)w * h);
   panel_window(x, y, w << s, h << s);  // окно + RAMWR, как для RAW565
   for (int y0 = 0; y0 < h; y0 += rows) {
     uint8_t *buf = strip[k ^= 1];  // два буфера: пока DMA шлёт один, декодируем в другой
     int n = min(rows, h - y0);
     if (qoi565_read(&d, buf, n * w) < 0) { ack = ESPD_ACK_DECODE_ERROR; break; }
     panel_wait_dma();
     panel_push_dma(buf, n * w * 2);  // при s > 0 — тот же путь растяжения, что у RAW565
   }
   if (ack == OK && qoi565_end(&d) != QOI565_OK) ack = ESPD_ACK_DECODE_ERROR;
   ```
   Буферы — те же, что у вывода RAW565/JPEG, отдельной памяти не нужно. Ошибка в середине оставляет на экране
   верх области, но ACK DECODE_ERROR заставит страницу переслать её.
3. **Пакетный FRAME.** В обработчике FRAME при `enc == ESPD_ENC_BATCH` вызвать
   `espd_batch_frame(payload, len, enc_mask, W, H, draw_rect, ctx)`, где `draw_rect` — текущий вывод одной области
   (RAW565 / JPEG / QOI-565) с координатами из `EspdBatchRect`. Один ACK с суммой `decode_us`. Вытеснение
   более свежим кадром — пакетом целиком.
4. **Офлайн-режим.** При загрузке:
   `espd_off_init(&off, &hooks, level_from_nvs, saved_mode_or_NULL, millis())`. Дальше:
   - для каждого корректного пакета от ПК — `espd_off_packet(&off, hdr.type, now)`;
   - FRAME:
     `bool rst = espd_off_frame_begin(&off, x == 0 && y == 0 && full_w && full_h, now)` → вывод →
     `espd_off_frame_end(&off, now)`. В ACK — `rst && status == OK ? ESPD_ACK_SCREEN_RESET : status`.
     Для BATCH «весь экран» — по охватывающему прямоугольнику из заголовка;
   - в `loop` — `espd_off_tick(&off, now)`, а пока `active == ESPD_ACT_LOCAL` — перерисовка дежурного экрана
     (ниже);
   - пропал USB-хост (`usb_serial_jtag_is_connected()` стал false и нет UDP-собеседника) —
     `espd_off_link_lost(&off, now)`;
   - на HELLO после CAPS — STATE (`espd_off_state` → отправить).

   Обработчики: `backlight` → `espd_bl_set`, `wait_ms` → `vTaskDelay`, `local_begin`/`local_end` → забрать и вернуть
   пул (см. «Память»), `fill_black` → `espd_local_render` пустого экрана или заливка полосами, `send_state` → пакет
   STATE последнему собеседнику, `screen_known` → `espd_local_known`, `persist` → NVS.
5. **Дежурный экран.** В LOCAL раз в 50–100 мс заполнить `EspdLocalInfo` (`localtime_r`, IP из Wi-Fi, канал) и
   перерисовать изменившиеся полосы:
   `espd_local_render(off.screen, &now_info, espd_local_dirty(off.screen, &prev, &now_info), strips, &panel)`.
   Сразу после `local_begin` рисуется весь экран (маска `0x3F`). `panel.write` — окно + RAMWR + DMA-передача полосы
   без ожидания, `panel.wait` — ожидание конца DMA. Новые экраны: функция `build_*` с примитивами
   (прямоугольник, текст 5×7 ×k, цифра 7 сегментов) и строка в `espd_local_known`. «Нить» и другие векторные цифры
   кладутся тем же способом — примитивом, отсечённым по полосе.
6. **Новые пакеты.** В диспетчере перед старыми типами:
   `if (espd_ext_handle(&ext, &hdr, payload, len, via_usb, now)) return;`. В `ext.lcd` — запись команды в панель
   (между кадрами, не во время DMA), `delay`, сохранение и стирание в NVS. После инициализации панели и при смене
   поворота (CONFIG) применить сохранённые LCD_CMD и `espd_lcd_madctl(&ext.lcd_state)`; смещение окна GRAM
   (80 строк у 240×240) считать от итоговых MY/MV. `ext.display(false)` — DISPOFF + SLPIN; `ext.display(true)` —
   SLPOUT, 120 мс, DISPON.
7. **Подсветка.** `espd_bl_begin(BLK_GPIO, level_from_nvs)` до инициализации панели. Если BLK на модуле не выведен
   на GPIO, не объявлять `ESPD_F_BACKLIGHT` и передать `gpio = -1`. В Arduino-ESP32 3.x не смешивать с
   `ledcAttach` на том же канале: модуль сам настраивает `LEDC_TIMER_0` / `LEDC_CHANNEL_0`.
8. **Кнопка.** Раз в 5–10 мс: `n = espd_btn_poll(&btn, gpio_get_level(9) == 0, now, ev)`. Каждое событие отправить
   пакетом INPUT последнему собеседнику. В LOCAL реагировать и самой: CLICK — следующий экран, LONG —
   `espd_off_display(&off, active == SLEEP, ESPD_SR_BUTTON, now)` + DISPOFF/DISPON.
9. **Проверка.** `sh reference/fw/test/run.sh` должен пройти и после правок. Если меняется формат, сначала
   `UPDATE_VECTORS=1 node web/tests/proto.test.mjs`, потом C-тест.

## Память (оценка для C3, Wi-Fi включён: свободно ≈ 220 КБ кучи)

| Что | Байт | Когда |
|---|---|---|
| Декодер QOI-565 (`qoi565_dec`) | ~150 | на стеке на время кадра |
| Полосы вывода (QOI, RAW, LOCAL) 2 × 240×40×2 | 38 400 | **общие** с выводом JPEG/RAW565, если он уже полосами; иначе 2 × 240×16×2 = 15 360 |
| Пакетный FRAME | 0 | разбор на месте в приёмном буфере |
| Машина состояний `EspdOffline` | ~80 | статически |
| Список примитивов экрана (`Scene`) | ~2 000 | статически в `espd_local.cpp` |
| Шрифт 5×7 (41 знак) + таблица гаммы | 290 + 512 | flash |
| Кнопка, LCD-состояние, диспетчер | < 100 | статически |
| **Итого нового в RAM** | **≈ 2,5 КБ** + полосы, если они не общие | |

Буфер кадра 240×240×2 = 115 КБ **не нужен** ни для QOI-565, ни для дежурного экрана.

- В LOCAL приёмные буферы потока (по 24 КБ каждый, кроме одного — он нужен для HELLO/PING/FRAME) и контекст
  JPEGDEC (≈ 17–20 КБ) можно вернуть в общий пул (`local_begin`), а при первом FRAME забрать обратно (`local_end`).
- Пул лучше выделить один раз при загрузке (арена 64–96 КБ), а не звать `malloc` при переходах. Переход
  LOCAL → STREAM должен уложиться в ≈ 100 мс, а затемнение подсветки скрывает вывод.

## Время (оценка, проверить на плате)

- QOI-565: несколько тактов на пиксель в сериях, 15–30 на литерал или LUMA. При 160 МГц это 0,05–0,15 мкс/пиксель,
  весь экран — 3–9 мс. Для сравнения, вывод 115 КБ по SPI на 40 МГц занимает ≈ 23 мс, и с двумя полосами декод идёт
  параллельно DMA. На ПК (Apple M) худший тестовый вектор — 0,9 нс/пиксель.
- Дежурный экран: заливка полосы и примитивы — ≈ 1–2 мс на полосу. При смене секунды перерисовываются полоса секунд
  и двоеточие (4 полосы × 19,2 КБ ≈ 15 мс SPI).

## Что осталось автору прошивки

- Связать обработчики с драйвером панели (окно, RAMWR, DMA полос, D/C для команд), NVS, Wi-Fi/IP и временем.
- Настоящий пул памяти для LOCAL. Решить, сколько приёмных буферов отдавать.
- SNTP (`time_state = NTP`) и RTC-флаг после перезагрузки. Поведение при `time_state == NONE` (часы показывают
  прочерки).
- Пинг-сторож USB: вызов `espd_off_link_lost` по `usb_serial_jtag_is_connected()`.
- Замеры на плате: `decode_us` QOI-565 против JPEG, реальная частота SPI, переход LOCAL → STREAM.
- MVP-2: FILE_* (LittleFS, Go-Back-N из docs/protocol.md), клипы, пакеты циферблатов, VARS.
