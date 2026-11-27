// ============================================================
// Протокол ESPD v2: ПК <-> ESP32-C3 (docs/c3_st7789.md)
// Пара на ПК: host/espdisp/proto.py и web/espd.js — менять синхронно!
// v2: x/y/w/h 16 бит, len 32 бита — для дисплеев больше 255 px; заголовок 24 Б.
// Выпуск 2.1 (QOI-565, пакетный FRAME, офлайн-режим, подсветка, LCD_CMD, INPUT) — в конце файла.
//
// Пакет = EspdHdr (24 Б) + payload[len] + CRC32 (4 Б, zlib/IEEE, по hdr+payload)
// На последовательном канале: COBS(пакет) + 0x00 — разделитель, ресинхронизация по нулю.
// По UDP: один пакет = одна датаграмма (без COBS). FRAME больше ESPD_UDP_FRAG режется на фрагменты:
//   frag_idx/frag_cnt, payload каждого (кроме последнего) ровно ESPD_UDP_FRAG байт,
//   смещение = frag_idx * ESPD_UDP_FRAG; x/y/w/h/enc одинаковые во всех фрагментах.
// Все поля little-endian.
// ============================================================
#pragma once

#include <stdint.h>

#define ESPD_MAGIC0 'E'
#define ESPD_MAGIC1 'D'
#define ESPD_VERSION 2

enum EspdType : uint8_t {
  ESPD_HELLO = 1,   // ПК -> ESP: запрос CAPS
  ESPD_CAPS = 2,    // ESP -> ПК: EspdCaps
  ESPD_FRAME = 3,   // ПК -> ESP: область кадра (x, y, w, h, enc), payload — пиксели
  ESPD_ACK = 4,     // ESP -> ПК: EspdAck по каждому FRAME
  ESPD_STATS = 5,   // ESP -> ПК: EspdStats раз в секунду
  ESPD_CONFIG = 6,  // ПК -> ESP: EspdConfig, в ответ CAPS
  ESPD_PING = 7,    // ПК -> ESP: payload возвращается в PONG
  ESPD_PONG = 8,
  // Настройка Wi-Fi — принимается только по USB (по сети перенастроить плату нельзя)
  ESPD_WIFI_SET = 9,      // ПК -> ESP: EspdWifiSet (сохранить в NVS и подключиться / забыть), в ответ WIFI_STATUS
  ESPD_WIFI_STATUS = 10,  // ESP -> ПК: EspdWifiStatus (пароль не передаётся никогда)
  ESPD_WIFI_GET = 11,     // ПК -> ESP: запрос WIFI_STATUS
  ESPD_WIFI_SCAN = 12,    // ПК -> ESP: поиск сетей; в ответ серия WIFI_SCAN_RESULT, последний — с флагом LAST
  ESPD_WIFI_SCAN_RESULT = 13,
  ESPD_DIAG = 14,  // ESP -> ПК (только по USB): EspdDiag раз в секунду, диагностика канала и платы
  // ---- Выпуск 2.1 (CAPS.api_minor >= 1): каждый тип — только если плата объявила бит в CAPS.features ----
  // frame_id заголовка у запросов ниже — номер запроса (req_id), x/y/w/h/enc/flags = 0
  ESPD_RESULT = 15,      // ESP -> ПК: EspdResult — ответ на TIME_SET/MODE_SET/BACKLIGHT/LCD_CMD/FILE_*
  ESPD_FILE_BEGIN = 16,  // ПК -> ESP: EspdFileBegin (резерв, MVP-2, ESPD_F_FILES)
  ESPD_FILE_DATA = 17,   // ПК -> ESP: EspdFileData + данные (резерв)
  ESPD_FILE_END = 18,    // ПК -> ESP: EspdFileEnd (резерв)
  ESPD_FILE_CMD = 19,    // ПК -> ESP: EspdFileCmd — LIST/DELETE/ABORT/FORMAT (резерв)
  ESPD_FILE_ENTRY = 20,  // ESP -> ПК: EspdFileEntry, серия с флагом LAST (резерв)
  ESPD_TIME_SET = 21,    // ПК -> ESP: EspdTimeSet (ESPD_F_TIME), ответ RESULT
  ESPD_MODE_SET = 22,    // ПК -> ESP: EspdModeSet (ESPD_F_MODE), ответ RESULT + STATE
  ESPD_STATE = 23,       // ESP -> ПК: EspdState — после CAPS, после MODE_SET и при каждой смене состояния
  ESPD_VARS = 24,        // ПК -> ESP: переменные циферблатов (резерв, ESPD_F_VARS)
  ESPD_BACKLIGHT = 25,   // ПК -> ESP: EspdBacklight (ESPD_F_BACKLIGHT), ответ RESULT
  ESPD_LCD_CMD = 26,     // ПК -> ESP: EspdLcdCmd — команда ST7789 из белого списка (ESPD_F_LCD_CMD), ответ RESULT
  ESPD_INPUT = 27,       // ESP -> ПК: EspdInput — событие кнопки BOOT (ESPD_F_INPUT)
};

enum EspdEnc : uint8_t {
  ESPD_ENC_RAW565 = 0,  // RGB565 big-endian, w*h*2 байт
  ESPD_ENC_JPEG = 1,    // baseline JPEG ровно w×h
  // ---- Выпуск 2.1 (бит 1 << enc в CAPS.enc_mask) ----
  // QOI-565: RGB565 без потерь, w*h пикселей, без заголовка. Битовый поток — docs/protocol.md, эталонный
  // декодер — reference/fw/qoi565.c (потоковый, полосами в SPI-буфер, без кадра в RAM).
  // Номер 2 до ветки C3 занимал JPEG_SPLIT (два JPEG для двухъядерных плат): C3 его никогда не объявлял
  ESPD_ENC_QOI565 = 2,
  // Пакетный FRAME: несколько областей в одном пакете — EspdBatchHdr + EspdBatchRect[count] + данные подряд.
  // x/y/w/h заголовка — охватывающий прямоугольник (для журнала), flags = 0. Один ACK на весь пакет
  ESPD_ENC_BATCH = 3,
};

enum EspdAckStatus : uint8_t {
  ESPD_ACK_OK = 0,
  ESPD_ACK_DECODE_ERROR = 1,  // кадр повреждён / не тот размер
  ESPD_ACK_DROPPED = 2,       // пришёл более свежий кадр — этот не показан
  // Кадр дошёл до платы битым (CRC / COBS / длина / переполнение буфера) — показать нельзя. frame_id — из заголовка
  // битого пакета, 0xFFFF — заголовок не разобрать. ПК освобождает слот окна сразу, а не по тайм-ауту
  ESPD_ACK_RX_ERROR = 3,
  // Выпуск 2.1 (ESPD_F_MODE): кадр показан, но остальной экран больше не от ПК (плата была в LOCAL и залила его
  // чёрным) — прислать весь экран. Только если страница согласилась флагом ESPD_MF_SCREEN_RESET в MODE_SET
  ESPD_ACK_SCREEN_RESET = 4,
};

#pragma pack(push, 1)
struct EspdHdr {
  uint8_t magic[2];
  uint8_t version;
  uint8_t type;      // EspdType
  uint16_t frame_id;
  uint8_t frag_idx;  // фрагментация (для UDP); по последовательному каналу всегда 0/1
  uint8_t frag_cnt;
  uint16_t x, y, w, h;  // FRAME: w×h — размер пикселей в payload; на экране — (w << s)×(h << s) с (x, y)
  uint8_t enc;    // EspdEnc
  uint8_t flags;  // FRAME: биты 0–1 — s, растяжение на плате в 2^s раз (ESPD_FRAME_SCALE_MASK)
  uint16_t reserved;
  uint32_t len;   // длина payload
};

struct EspdCaps {
  uint16_t width, height;  // текущий размер с учётом поворота
  uint8_t rotation;
  uint8_t enc_mask;    // 1 << EspdEnc
  uint8_t rx_buffers;  // сколько кадров устройство может держать
  // Темп фрагментов FRAME по UDP: биты 0–3 — датаграмм подряд, биты 4–7 — пауза после группы, мс.
  // 0 — без пауз
  uint8_t udp_pace;
  uint32_t max_payload;
  char profile[24];
  char firmware[16];
  // ---- Выпуск 2.1: хвост CAPS (было 52 Б, стало 64 Б). Старая прошивка его не присылает — страница считает
  // всё ниже нулём и новых пакетов не шлёт. Растёт только с конца ----
  uint32_t features;     // EspdFeature: какие новые пакеты понимает прошивка
  uint8_t api_minor;     // 1 — этот выпуск
  uint8_t active;        // EspdActive — текущее состояние (подробнее — пакет STATE)
  uint8_t backlight;     // текущий уровень подсветки 0..255 (без ESPD_F_BACKLIGHT — 255)
  uint8_t input_mask;    // источники INPUT: 1 << EspdInputSource
  uint16_t fs_total_kb;  // раздел файлов (ESPD_F_FILES), 0 — нет
  uint16_t fs_free_kb;
};

struct EspdAck {
  uint16_t frame_id;
  uint8_t status;     // EspdAckStatus
  uint8_t free_bufs;  // свободных приёмных буферов после этого кадра
  uint32_t decode_us; // декод + вывод на дисплей
};

struct EspdStats {
  uint32_t uptime_ms;
  uint32_t frames_shown;
  uint32_t frames_dropped;  // вытеснены более свежими / нет буфера
  uint32_t crc_errors;
  uint32_t framing_errors;  // COBS / длина / magic
  uint32_t rx_bytes;        // за всё время
  uint32_t free_heap;
  uint16_t fps_x100;        // показанных кадров/с за последнюю секунду ×100
  uint16_t udp_lost;        // UDP: кадров, собранных не полностью (потеря фрагмента), с переполнением
};

// Диагностика канала USB и платы (раз в секунду, вслед за STATS). Накопительные поля — с загрузки платы,
// «за период» — пик с прошлого DIAG
struct EspdDiag {
  uint32_t frames_rx;        // кадров принято целиком и с верным CRC (сверять с отправленными на ПК)
  uint32_t decode_errors;    // ACK_DECODE_ERROR
  uint32_t nack_sent;        // ACK_RX_ERROR отправлено
  uint32_t rx_proc_peak_us;  // за период: самая долгая обработка порции rx_task (без ожидания данных)
  uint32_t min_free_heap;    // минимум свободной кучи с загрузки
  uint32_t largest_block;    // самый большой свободный блок
  uint8_t wifi_state;        // EspdWifiState
  uint8_t buf_kb;            // размер payload приёмного буфера, КБ (CAPS.max_payload)
};

struct EspdConfig {
  uint8_t rotation;  // 0..3
  uint8_t reserved[3];
};

enum EspdWifiFlags : uint8_t {
  ESPD_WIFI_FORGET = 1,  // WIFI_SET: стереть сеть из NVS (вернуться к include/secrets.h, если он есть)
  // WIFI_SET без сети: включить / выключить радио. По USB плата сама выключает Wi-Fi на HELLO (ПК за кабелем);
  // START возвращает его до следующего HELLO, STOP выключает и не даёт ему включиться само после загрузки
  ESPD_WIFI_START = 2,
  ESPD_WIFI_STOP = 4,
};

struct EspdWifiSet {
  uint8_t flags;     // EspdWifiFlags
  char ssid[33];     // до 32 символов + 0
  char password[65]; // до 64 символов + 0 (пусто — открытая сеть)
};

enum EspdWifiState : uint8_t {
  ESPD_WIFI_OFF = 0,         // сеть не задана (ни в NVS, ни в secrets.h)
  ESPD_WIFI_CONNECTING = 1,
  ESPD_WIFI_CONNECTED = 2,
  ESPD_WIFI_NO_AP = 3,       // сеть с таким именем не найдена
  ESPD_WIFI_AUTH_FAIL = 4,   // неверный пароль
  ESPD_WIFI_DISCONNECTED = 5,// была связь, пропала — переподключаемся
  ESPD_WIFI_STOPPED = 6,     // радио выключено (работа по USB или команда STOP) — не ошибка
};

enum EspdWifiSource : uint8_t { ESPD_WIFI_SRC_NONE = 0, ESPD_WIFI_SRC_SECRETS = 1, ESPD_WIFI_SRC_NVS = 2 };

struct EspdWifiStatus {
  uint8_t state;   // EspdWifiState
  uint8_t source;  // EspdWifiSource — откуда взята сеть
  int8_t rssi;     // дБм, 0 — нет связи
  uint8_t channel;
  uint32_t ip;     // IPv4 в порядке байт сети (a.b.c.d = байты 0..3), 0 — нет
  uint8_t reason;  // последний код отключения ESP-IDF (wifi_err_reason_t, младший байт)
  uint8_t reserved[3];
  char ssid[33];
};

enum EspdScanFlags : uint8_t { ESPD_SCAN_LAST = 1, ESPD_SCAN_EMPTY = 2 };

struct EspdWifiScanResult {
  uint8_t index, count;  // номер и общее число найденных сетей
  uint8_t flags;         // EspdScanFlags
  int8_t rssi;
  uint8_t channel;
  uint8_t secure;        // 0 — открытая сеть
  char ssid[33];
};
#pragma pack(pop)

static_assert(sizeof(EspdHdr) == 24, "EspdHdr must be 24 bytes");
static_assert(sizeof(EspdCaps) == 64, "EspdCaps must be 64 bytes (52 до выпуска 2.1)");
static_assert(sizeof(EspdDiag) == 26, "EspdDiag must be 26 bytes");
static_assert(sizeof(EspdWifiSet) == 99, "EspdWifiSet must be 99 bytes");
static_assert(sizeof(EspdWifiStatus) == 45, "EspdWifiStatus must be 45 bytes");
static_assert(sizeof(EspdWifiScanResult) == 39, "EspdWifiScanResult must be 39 bytes");

static constexpr uint32_t ESPD_CRC_SIZE = 4;
// FRAME.flags: ПК шлёт кадр в 2/4 раза меньше экрана (меньше байт и декода), плата растягивает его повтором пикселей
static constexpr uint8_t ESPD_FRAME_SCALE_MASK = 0x03;
static constexpr uint8_t ESPD_FRAME_SCALE_MAX = 2;  // ×4
// UDP: порт устройства и размер фрагмента (24 + 1400 + 4 = 1428 Б — без IP-фрагментации при MTU 1500)
static constexpr uint16_t ESPD_UDP_PORT = 5005;
static constexpr uint16_t ESPD_UDP_FRAG = 1400;
// Предел payload в протоколе: 255 фрагментов UDP. Реальный предел устройства — CAPS.max_payload
// (размер его приёмного буфера, ESPD_BUF_PAYLOAD в прошивке)
static constexpr uint32_t ESPD_MAX_PAYLOAD = 255u * ESPD_UDP_FRAG;

// ============================================================
// Выпуск 2.1 (CAPS.api_minor = 1) — подробно в docs/protocol.md, эталонный код платы — reference/fw/.
// Совместимость: заголовок, CRC, COBS, UDP и version = 2 не меняются. Старая плата новые типы молча пропускает,
// старая страница не читает хвост CAPS и не знает новых типов. Страница шлёт новое, только если CAPS объявил:
// кодировки — бит (1 << enc) в CAPS.enc_mask, пакеты — бит в CAPS.features.
// ============================================================
static constexpr uint8_t ESPD_API_MINOR = 1;

enum EspdFeature : uint32_t {
  ESPD_F_TIME = 1u << 0,       // TIME_SET
  ESPD_F_MODE = 1u << 1,       // MODE_SET / STATE, офлайн-режим STREAM -> HOLD -> LOCAL, ACK SCREEN_RESET
  ESPD_F_BACKLIGHT = 1u << 2,  // BACKLIGHT: ШИМ подсветки
  ESPD_F_LCD_CMD = 1u << 3,    // LCD_CMD: команды ST7789 по белому списку ESPD_LCD_WHITELIST
  ESPD_F_INPUT = 1u << 4,      // INPUT: события кнопок (CAPS.input_mask — какие есть)
  ESPD_F_FILES = 1u << 5,      // резерв (MVP-2): FILE_* в LittleFS
  ESPD_F_VARS = 1u << 6,       // резерв: VARS для циферблатов
  ESPD_F_OTA = 1u << 7,        // резерв: FILE kind = FIRMWARE
};

// Пакетный FRAME: прошивка обязана принимать до стольких областей в одном пакете
static constexpr uint8_t ESPD_BATCH_MAX_RECTS = 16;
// Тайм-ауты офлайн-режима по умолчанию (MODE_SET меняет). LOCAL_NEVER — не уходить в LOCAL по тишине
static constexpr uint16_t ESPD_HOLD_AFTER_S_DEF = 5;
static constexpr uint16_t ESPD_LOCAL_AFTER_S_DEF = 20;
// Сеанс старой страницы (HELLO был, MODE_SET не было): она не шлёт PING в сценах и не понимает SCREEN_RESET,
// поэтому в LOCAL по тишине — только после долгой паузы (или сразу, если USB-хост пропал)
static constexpr uint16_t ESPD_LOCAL_AFTER_LEGACY_S = 600;
static constexpr uint16_t ESPD_LOCAL_NEVER = 0xFFFF;
static constexpr uint16_t ESPD_FADE_MS_DEF = 120;

#pragma pack(push, 1)
// ---- Пакетный FRAME (enc = ESPD_ENC_BATCH): payload = EspdBatchHdr | EspdBatchRect[count] | данные[0] | данные[1] …
// Данные областей идут подряд в порядке таблицы, сумма rect.len = payload - 4 - 16 * count (иначе DECODE_ERROR).
// Поля таблицы не выровнены — читать через memcpy
struct EspdBatchHdr {
  uint8_t count;  // 1..ESPD_BATCH_MAX_RECTS
  uint8_t flags;  // 0 (резерв)
  uint16_t reserved;
};

struct EspdBatchRect {
  uint16_t x, y, w, h;  // как в EspdHdr: w×h — пиксели данных, на экране (w << s)×(h << s) с (x, y)
  uint8_t enc;          // EspdEnc из CAPS.enc_mask, кроме ESPD_ENC_BATCH
  uint8_t flags;        // как EspdHdr.flags у FRAME (растяжение s)
  uint16_t reserved;
  uint32_t len;         // длина данных области
};

// ---- RESULT: ответ на запросы выпуска 2.1 (frame_id ответа = req_id) ----
enum EspdResStatus : uint8_t {
  ESPD_RES_OK = 0,
  ESPD_RES_BUSY = 1,         // занято (приём файла, переход состояния) — повторить позже
  ESPD_RES_NO_SPACE = 2,     // FILE_*: нет места, arg0 — свободно, КБ
  ESPD_RES_BAD_CRC = 3,      // FILE_END: CRC файла не сошёлся
  ESPD_RES_BAD_ARG = 4,      // длина payload или значение поля вне допустимого
  ESPD_RES_NOT_FOUND = 5,    // MODE_SET: нет такого экрана; FILE_CMD: нет файла
  ESPD_RES_DENIED = 6,       // LCD_CMD вне белого списка; SAVE/PERSIST по UDP (только по USB)
  ESPD_RES_SEQ = 7,          // FILE_DATA: не та позиция, arg0 — ожидаемый offset
  ESPD_RES_UNSUPPORTED = 8,  // тип известен, но функция не собрана
};

struct EspdResult {
  uint16_t req_id;    // frame_id запроса
  uint8_t req_type;   // EspdType запроса
  uint8_t status;     // EspdResStatus
  uint32_t arg0;      // по типу: LCD_CMD — код команды; FILE_DATA — следующий offset; …
  uint32_t arg1;
};

// ---- TIME_SET ----
enum EspdTimeFlags : uint8_t { ESPD_TF_SAVE_TZ = 1 };  // сохранить tz / смещение в NVS (только по USB)

struct EspdTimeSet {
  int64_t unix_ms;         // UTC, мс с 1970-01-01
  int16_t utc_offset_min;  // смещение местного времени сейчас, мин (Москва: +180) — если tz пуст или не разобран
  uint8_t flags;           // EspdTimeFlags
  uint8_t reserved;
  char tz[48];             // POSIX TZ ("MSK-3", "<+03>-3", "CET-1CEST,M3.5.0,M10.5.0/3") или "" — только смещение
};

// ---- MODE_SET / STATE ----
enum EspdMode : uint8_t {
  ESPD_MODE_AUTO = 0,    // поток; по тишине HOLD, затем LOCAL
  ESPD_MODE_STREAM = 1,  // поток; по тишине только HOLD (последний кадр держится)
  ESPD_MODE_LOCAL = 2,   // сразу в LOCAL (кнопка «Стоп», закрытие вкладки); первый FRAME вернёт в STREAM и AUTO
};

enum EspdModeFlags : uint8_t {
  ESPD_MF_PERSIST = 1,       // сохранить mode (AUTO/STREAM), тайм-ауты и screen в NVS (только по USB)
  ESPD_MF_SCREEN_RESET = 2,  // страница понимает ACK SCREEN_RESET (действует до HELLO); без флага сеанс «старый»
};

enum EspdActive : uint8_t {
  ESPD_ACT_BOOT = 0,    // заставка после загрузки
  ESPD_ACT_STREAM = 1,  // экран — от ПК
  ESPD_ACT_HOLD = 2,    // ПК молчит, последний кадр на экране, ничего не рисуется
  ESPD_ACT_LOCAL = 3,   // дежурный экран платы
  ESPD_ACT_SLEEP = 4,   // экран выключен (BACKLIGHT DISPLAY_OFF / долгое нажатие)
  ESPD_ACT_RECV = 5,    // резерв: приём файлов
};

enum EspdTimeState : uint8_t {
  ESPD_TS_NONE = 0,  // времени нет — часы не показываются
  ESPD_TS_RTC = 1,   // идёт от прошлой установки (после перезагрузки без синхронизации)
  ESPD_TS_PC = 2,    // TIME_SET от страницы
  ESPD_TS_NTP = 3,   // SNTP
};

enum EspdStateReason : uint8_t {
  ESPD_SR_BOOT = 0,
  ESPD_SR_FRAME = 1,      // пришёл FRAME
  ESPD_SR_PACKET = 2,     // пришёл другой пакет (HOLD -> STREAM)
  ESPD_SR_TIMEOUT = 3,    // тишина дольше тайм-аута
  ESPD_SR_MODE_SET = 4,
  ESPD_SR_LINK_LOST = 5,  // USB-хост пропал (кабель, сон ПК)
  ESPD_SR_BUTTON = 6,
  ESPD_SR_BACKLIGHT = 7,  // BACKLIGHT DISPLAY_OFF / DISPLAY_ON
};

struct EspdModeSet {
  uint8_t mode;            // EspdMode
  uint8_t flags;           // EspdModeFlags
  uint16_t hold_after_s;   // STREAM -> HOLD; 0 — не менять
  uint16_t local_after_s;  // HOLD -> LOCAL; 0 — не менять, ESPD_LOCAL_NEVER — никогда
  uint16_t fade_ms;        // затухание подсветки при смене владельца экрана; 0 — не менять
  char screen[32];         // дежурный экран: "status", "clock7", "" — не менять; неизвестный — RESULT NOT_FOUND
};

struct EspdState {
  uint8_t active;          // EspdActive
  uint8_t mode;            // EspdMode
  uint8_t time_state;      // EspdTimeState
  uint8_t screen_epoch;    // +1 при каждом уходе экрана из рук ПК (LOCAL/SLEEP): содержимое экрана не от ПК
  uint8_t backlight;       // текущий уровень 0..255
  uint8_t reason;          // EspdStateReason — почему последняя смена
  uint16_t hold_after_s;   // действующие значения
  uint16_t local_after_s;
  uint16_t fade_ms;
  char screen[32];         // дежурный экран
};

// ---- BACKLIGHT ----
enum EspdBacklightFlags : uint8_t {
  ESPD_BL_SAVE = 1,         // уровень — в NVS как уровень после загрузки (только по USB)
  ESPD_BL_DISPLAY_OFF = 2,  // после затухания DISPOFF + SLPIN (SLEEP); GRAM сохраняется
  ESPD_BL_DISPLAY_ON = 4,   // SLPOUT, 120 мс, DISPON, затем разгорание до level
};

struct EspdBacklight {
  uint8_t level;     // 0..255, перцептивная шкала (гамма 2.2 на плате), 0 — погашена
  uint8_t flags;     // EspdBacklightFlags
  uint16_t fade_ms;  // время перехода, 0 — сразу
  uint32_t reserved;
};

// ---- LCD_CMD: payload = cmd, flags, data[n] (n = len - 2) ----
enum EspdLcdFlags : uint8_t {
  ESPD_LCD_SAVE = 1,    // запомнить в NVS и повторять после инициализации панели (только по USB, только SAVEABLE)
  ESPD_LCD_FORGET = 2,  // стереть все сохранённые команды (cmd и data не смотрятся); действует после сброса панели
};

static constexpr uint8_t ESPD_LCD_MAX_DATA = 64;

struct EspdLcdCmd {
  uint8_t cmd;
  uint8_t flags;                    // EspdLcdFlags
  uint8_t data[ESPD_LCD_MAX_DATA];  // в пакете — ровно n байт: sizeof для длины не использовать
};

// ---- INPUT ----
enum EspdInputSource : uint8_t { ESPD_IN_BOOT = 0 };  // кнопка BOOT (GPIO9 у C3 SuperMini)

enum EspdInputEvent : uint8_t {
  ESPD_EV_DOWN = 1,    // нажата
  ESPD_EV_UP = 2,      // отпущена, value — длительность нажатия, мс
  ESPD_EV_CLICK = 3,   // короткое нажатие (после окна двойного), value = 1
  ESPD_EV_DOUBLE = 4,  // двойное, value = 2
  ESPD_EV_LONG = 5,    // удержание дольше 600 мс (один раз за нажатие), value — мс
  ESPD_EV_REPEAT = 6,  // удержание продолжается: раз в 200 мс после LONG, value — номер повтора
};

struct EspdInput {
  uint8_t source;  // EspdInputSource
  uint8_t event;   // EspdInputEvent
  uint16_t seq;    // +1 на каждое событие — страница отбрасывает повторы
  uint32_t value;
};

// ---- FILE_* (резерв для MVP-2: клипы и пакеты циферблатов в LittleFS; только по USB) ----
enum EspdFileKind : uint8_t {
  ESPD_FK_BLOB = 0, ESPD_FK_IMAGE = 1, ESPD_FK_CLIP = 2, ESPD_FK_GIF = 3,
  ESPD_FK_FONT = 4, ESPD_FK_FACE = 5, ESPD_FK_CONFIG = 6, ESPD_FK_FIRMWARE = 7,
};
enum EspdFileFlags : uint8_t { ESPD_FF_ACTIVATE = 1, ESPD_FF_REBOOT = 2 };
enum EspdFileOp : uint8_t { ESPD_FO_LIST = 1, ESPD_FO_DELETE = 2, ESPD_FO_ABORT = 3, ESPD_FO_FORMAT = 4 };

struct EspdFileBegin {
  uint32_t size;
  uint32_t crc32;   // всего файла (zlib), проверяется на FILE_END до переименования
  uint8_t kind;     // EspdFileKind
  uint8_t flags;    // EspdFileFlags
  uint16_t reserved;
  char name[32];    // "face/nixie.wfp", "clip/fire.ecl"
};

struct EspdFileData {  // + данные (len - 4 Б)
  uint32_t offset;
};

struct EspdFileEnd {
  uint32_t crc32;
  uint8_t flags;    // EspdFileFlags
  uint8_t reserved[3];
};

struct EspdFileCmd {
  uint8_t op;       // EspdFileOp
  uint8_t reserved[3];
  char name[32];
};

struct EspdFileEntry {
  uint8_t index, count;
  uint8_t flags;    // EspdScanFlags: LAST / EMPTY — как у WIFI_SCAN_RESULT
  uint8_t kind;
  uint32_t size, crc32;
  char name[32];
};
#pragma pack(pop)

// ---- Белый список LCD_CMD (вне #pragma pack: в правиле есть указатель). Плата проверяет cmd и длину параметров, остальное — RESULT DENIED / BAD_ARG.
// Окно (CASET/RASET/RAMWR), COLMOD, SWRESET, скролл (VSCRDEF/VSCSAD) остаются во власти прошивки
enum EspdLcdRuleFlags : uint8_t {
  ESPD_LCDR_SAVEABLE = 1,  // можно с ESPD_LCD_SAVE
  ESPD_LCDR_MIRROR = 2,    // MADCTL: берутся только биты ESPD_LCD_MADCTL_MIRROR, они XOR-ятся с битами поворота
  ESPD_LCDR_WAIT120 = 4,   // после команды плата ждёт 120 мс (SLPIN/SLPOUT по даташиту)
  ESPD_LCDR_ONEOF = 8,     // GAMSET: ровно один из 0x01/0x02/0x04/0x08; DGMEN: 0x00 или 0x04
};

struct EspdLcdRule {
  uint8_t cmd, len, flags;  // len — точное число байт параметров
  const char *name;
};

static constexpr uint8_t ESPD_LCD_MADCTL_MIRROR = 0xD4;  // MY 0x80, MX 0x40, ML 0x10, MH 0x04

static constexpr EspdLcdRule ESPD_LCD_WHITELIST[] = {
    {0x10, 0, ESPD_LCDR_WAIT120, "SLPIN"},
    {0x11, 0, ESPD_LCDR_WAIT120, "SLPOUT"},
    {0x20, 0, ESPD_LCDR_SAVEABLE, "INVOFF"},
    {0x21, 0, ESPD_LCDR_SAVEABLE, "INVON"},
    {0x26, 1, ESPD_LCDR_SAVEABLE | ESPD_LCDR_ONEOF, "GAMSET"},
    {0x28, 0, 0, "DISPOFF"},
    {0x29, 0, 0, "DISPON"},
    {0x36, 1, ESPD_LCDR_SAVEABLE | ESPD_LCDR_MIRROR, "MADCTL"},
    {0xBA, 1, ESPD_LCDR_SAVEABLE | ESPD_LCDR_ONEOF, "DGMEN"},
    {0xC6, 1, ESPD_LCDR_SAVEABLE, "FRCTRL2"},
    {0xE0, 14, ESPD_LCDR_SAVEABLE, "PVGAMCTRL"},
    {0xE1, 14, ESPD_LCDR_SAVEABLE, "NVGAMCTRL"},
    {0xE2, 64, ESPD_LCDR_SAVEABLE, "DGMLUTR"},
    {0xE3, 64, ESPD_LCDR_SAVEABLE, "DGMLUTB"},
};

static_assert(sizeof(EspdBatchHdr) == 4, "EspdBatchHdr must be 4 bytes");
static_assert(sizeof(EspdBatchRect) == 16, "EspdBatchRect must be 16 bytes");
static_assert(sizeof(EspdResult) == 12, "EspdResult must be 12 bytes");
static_assert(sizeof(EspdTimeSet) == 60, "EspdTimeSet must be 60 bytes");
static_assert(sizeof(EspdModeSet) == 40, "EspdModeSet must be 40 bytes");
static_assert(sizeof(EspdState) == 44, "EspdState must be 44 bytes");
static_assert(sizeof(EspdBacklight) == 8, "EspdBacklight must be 8 bytes");
static_assert(sizeof(EspdInput) == 8, "EspdInput must be 8 bytes");
static_assert(sizeof(EspdFileBegin) == 44, "EspdFileBegin must be 44 bytes");
static_assert(sizeof(EspdFileEnd) == 8, "EspdFileEnd must be 8 bytes");
static_assert(sizeof(EspdFileCmd) == 36, "EspdFileCmd must be 36 bytes");
static_assert(sizeof(EspdFileEntry) == 44, "EspdFileEntry must be 44 bytes");
