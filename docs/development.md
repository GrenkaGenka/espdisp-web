# Разработка

## Правка страницы

Источник — папка `web/`. Пока она лежит рядом со `start_web.py`, сервер берёт страницу из неё, а не вшитую копию:

```
python start_web.py --chromium
```

Правки видны по F5 (кэш отключён). Отладка — DevTools Chrome/Edge: `espd.js`, `scenes.js` и `encoder.js` видны как обычные файлы.

## Тесты протокола

```
node web/tests/proto.test.mjs
node web/tests/scenes.test.mjs
python -m unittest discover -s tests
```

Сверяет `web/espd.js` с эталонной Python-реализацией по векторам: `web/tests/vectors.json` (пакеты COBS)
и `web/tests/udp_frag.json` (FRAME, порезанный для UDP). `scenes.test.mjs` — сцены без браузера: поиск изменившихся
областей, RGB565, часы словами, календарь, восход и фаза Луны, проверка и экспорт настроек, все скины на крайних данных
в обеих ориентациях. Векторы генерирует `host/tools/make_web_vectors.py`
репозитория espdisp из `host/espdisp/proto.py`; при изменении протокола их перегенерировать там и скопировать сюда.

## Вшить страницу в start_web.py

```
python tools/embed_web.py
```

Сжимает `web/index.html`, `espd.js`, `scenes.js`, `encoder.js` и записывает их в блок `# <<EMBED … # EMBED>>` внутри
`start_web.py`. После этого скрипт самодостаточен: его одного можно унести на любую машину с Python.
Запускать после каждой правки страницы, которая должна попасть к пользователям.

## Страница одним файлом

```
python tools/build_web_single.py                                  # -> dist/espdisp_web.html
python tools/build_web_single.py -o D:/tmp/espdisp_web.html
python tools/build_web_single.py --split dist/espdisp_web.html    # правки обратно в web/
```

Один читаемый HTML, `espd.js`, `scenes.js` и `encoder.js` внутри дословно (`<script type="text/plain">`, грузятся через
blob: URL; в DevTools — под прежними именами). Удобно править и отлаживать на машине без репозитория:
положить рядом со `start_web.py` (берётся первым) или указать `--page`. Обратная сборка — байт в байт.
`dist/` в git не хранится.

## Синхронизация с прошивкой

Протокол ESPD описан в трёх местах, которые меняются вместе:

| Где | Что |
|---|---|
| `include/proto.h` (прошивка) | эталон; копия здесь — `reference/proto.h` |
| `host/espdisp/proto.py` (host-приложение) | эталон для тестовых векторов |
| `web/espd.js` | реализация для браузера |

Кроме протокола, повторены в `espd.js`: порог «ACK потерян» (`_expire`, пара `host/espdisp/link.py`),
адаптивное качество (`AdaptiveQuality`, пара `host/espdisp/adapt.py`), скорость serial (`SERIAL_BAUD`,
пара `ESPD_UART_BAUD` прошивки и `proto.SERIAL_BAUD`). В `start_web.py` — разбор HELLO/CAPS для поиска
и порт UDP.

Порядок при изменении протокола:

1. Прошивка: `include/proto.h` и код; host: `host/espdisp/proto.py`.
2. Здесь: скопировать `include/proto.h` в `reference/proto.h`, поправить `web/espd.js` (и `start_web.py`,
   если затронуты заголовок или CAPS).
3. Перегенерировать векторы в репозитории espdisp, скопировать в `web/tests/`, прогнать `node web/tests/proto.test.mjs`.
4. `python tools/embed_web.py`.

## Ограничения

- Web Serial — только Chrome/Edge (Chromium), только на localhost/https.
- COM-порт платы занимает одна программа: страница или host-приложение.
- Кодировка `ENC_JPEG_SPLIT` (два JPEG для двух ядер платы) страницей пока не используется — шлёт один JPEG.
- `DIAG` страница пока не разбирает.
