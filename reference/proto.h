// ============================================================
// Протокол ESPD v2: ПК <-> ESP32 (docs/tft35_esp32.md, «Как устроено»)
// Пара на ПК: host/espdisp/proto.py и web/espd.js — менять синхронно!
// v2 (ветка tft35): x/y/w/h 16 бит, len 32 бита — для дисплеев больше 255 px; заголовок 24 Б.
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
};

enum EspdEnc : uint8_t {
  ESPD_ENC_RAW565 = 0,  // RGB565 big-endian, w*h*2 байт
  ESPD_ENC_JPEG = 1,    // baseline JPEG ровно w×h
  // Два baseline JPEG шириной w (верх и низ, высоты в сумме h): [u32 LE длина верхнего][верхний][нижний].
  // Плата с двумя ядрами декодирует их параллельно (прошивка 0.6+, CAPS.enc_mask)
  ESPD_ENC_JPEG_SPLIT = 2,
};

enum EspdAckStatus : uint8_t {
  ESPD_ACK_OK = 0,
  ESPD_ACK_DECODE_ERROR = 1,  // кадр повреждён / не тот размер
  ESPD_ACK_DROPPED = 2,       // пришёл более свежий кадр — этот не показан
  // Кадр дошёл до платы битым (CRC / COBS / длина / переполнение UART) — показать нельзя. frame_id — из заголовка
  // битого пакета, 0xFFFF — заголовок не разобрать. ПК освобождает слот окна сразу, а не по тайм-ауту
  ESPD_ACK_RX_ERROR = 3,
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
  uint8_t flags;  // FRAME: биты 0–1 — s, растяжение на плате в 2^s раз (ESPD_FRAME_SCALE_MASK; прошивка 0.5+),
                  // s = 3 — в 1.5 раза (ESPD_FRAME_SCALE_3_2)
  uint16_t reserved;
  uint32_t len;   // длина payload
};

struct EspdCaps {
  uint16_t width, height;  // текущий размер с учётом поворота
  uint8_t rotation;
  uint8_t enc_mask;    // 1 << EspdEnc
  uint8_t rx_buffers;  // сколько кадров устройство может держать
  // Темп фрагментов FRAME по UDP: биты 0–3 — датаграмм подряд, биты 4–7 — пауза после группы, мс.
  // 0 — без пауз. Классический ESP32 (ядро Arduino) теряет пачки больше ~8 датаграмм
  uint8_t udp_pace;
  uint32_t max_payload;
  char profile[24];
  char firmware[16];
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

// Диагностика канала USB/UART и платы (раз в секунду, вслед за STATS). Накопительные поля — с загрузки платы,
// «за период» — пик с прошлого DIAG
struct EspdDiag {
  uint32_t frames_rx;        // кадров принято целиком и с верным CRC (сверять с отправленными на ПК)
  uint32_t decode_errors;    // ACK_DECODE_ERROR
  uint32_t uart_fifo_ovf;    // UART: переполнение FIFO 128 Б (ISR не успел) — байты потеряны
  uint32_t uart_ring_full;   // UART: переполнение кольца приёма (rx_task не читал) — байты потеряны
  uint32_t uart_line_err;    // UART: ошибки кадра/чётности/break на линии
  uint32_t nack_sent;        // ACK_RX_ERROR отправлено
  uint32_t ring_peak;        // за период: наибольшее число байт в кольце приёма
  uint32_t rx_proc_peak_us;  // за период: самая долгая обработка порции rx_task (без ожидания данных)
  uint32_t min_free_heap;    // минимум свободной кучи с загрузки
  uint32_t largest_block;    // самый большой свободный блок
  uint8_t wifi_state;        // EspdWifiState
  uint8_t buf_kb;            // размер payload приёмного буфера, КБ (CAPS.max_payload): растёт после HELLO по USB
  // Последняя смена размера буферов: бит 0 — не хватило памяти, бит 1 — не дождались (радио/буферы заняты),
  // бит 2 — смена состоялась; largest — самый большой свободный блок (КБ) перед выделением
  uint8_t buf_flags;
  uint8_t buf_largest_kb;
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
static_assert(sizeof(EspdDiag) == 44, "EspdDiag must be 44 bytes");
static_assert(sizeof(EspdWifiSet) == 99, "EspdWifiSet must be 99 bytes");
static_assert(sizeof(EspdWifiStatus) == 45, "EspdWifiStatus must be 45 bytes");
static_assert(sizeof(EspdWifiScanResult) == 39, "EspdWifiScanResult must be 39 bytes");

static constexpr uint32_t ESPD_CRC_SIZE = 4;
// FRAME.flags: ПК шлёт кадр в 2/4 раза меньше экрана (меньше байт и декода), плата растягивает его повтором пикселей
static constexpr uint8_t ESPD_FRAME_SCALE_MASK = 0x03;
static constexpr uint8_t ESPD_FRAME_SCALE_MAX = 2;  // ×4
// s = 3 — растяжение ×1.5 (480×320 из 320×213: пара пикселей -> 3, средний — среднее соседей). Только если плата
// объявила ESPD_CAPS_SCALE_3_2 в CAPS.enc_mask (бит 7 — не кодировка; прошивка 0.7+, ESP32-C6 + шилд 3.5")
static constexpr uint8_t ESPD_FRAME_SCALE_3_2 = 3;
static constexpr uint8_t ESPD_CAPS_SCALE_3_2 = 0x80;
// UDP: порт устройства и размер фрагмента (24 + 1400 + 4 = 1428 Б — без IP-фрагментации при MTU 1500)
static constexpr uint16_t ESPD_UDP_PORT = 5005;
static constexpr uint16_t ESPD_UDP_FRAG = 1400;
// Предел payload в протоколе: 255 фрагментов UDP. Реальный предел устройства — CAPS.max_payload
// (размер его приёмного буфера, ESPD_BUF_PAYLOAD в прошивке)
static constexpr uint32_t ESPD_MAX_PAYLOAD = 255u * ESPD_UDP_FRAG;
