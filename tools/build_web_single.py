"""Собирает страницу web/ (index.html, espd.js, encoder.js) в один файл espdisp_web.html — править и отлаживать
его можно отдельно от проекта и на другой машине (раздаёт start_web.py --page, см. там). Обратно — --split.

  python tools/build_web_single.py                       # -> dist/espdisp_web.html
  python tools/build_web_single.py -o D:/tmp/espdisp_web.html
  python tools/build_web_single.py --split dist/espdisp_web.html   # правки -> web/

espd.js и encoder.js лежат внутри дословно, в <script type="text/plain" id="...">: страница грузит их через
blob: URL (import() и Worker), а //# sourceURL даёт им в DevTools прежние имена — точки останова ставятся как
обычно. Сборка обратима без потерь: --split возвращает три исходных файла байт в байт.
"""
import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
WEB = ROOT / "web"
LIBS = ("espd.js", "encoder.js")

IMPORT_SRC = 'import * as espd from "./espd.js";'
IMPORT_ONE = 'const espd = await import(espdSrcUrl("espd.js"));'
WORKER_SRC = 'new Worker("./encoder.js", { type: "module" })'
WORKER_ONE = 'new Worker(espdSrcUrl("encoder.js"), { type: "module" })'

HELPER = """<!-- <<ESPD-SINGLE: модули страницы внутри файла (tools/build_web_single.py) -->
<script>
function espdSrcUrl(name) {
  const src = document.getElementById(name).textContent + `\\n//# sourceURL=${name}\\n`;
  return URL.createObjectURL(new Blob([src], { type: "text/javascript" }));
}
</script>
"""
HELPER_END = "<!-- ESPD-SINGLE>> -->\n"


def read(p):
    with open(p, encoding="utf-8", newline="") as f:  # концы строк как в файле: --split восстанавливает байт в байт
        return f.read()


def write(p, text):
    with open(p, "w", encoding="utf-8", newline="") as f:
        f.write(text)


def lib_block(name, text):
    return f'<script type="text/plain" id="{name}">\n{text}</script>\n'


def build(out):
    html = read(WEB / "index.html")
    for a in (IMPORT_SRC, WORKER_SRC):
        if html.count(a) != 1:
            sys.exit(f"в web/index.html нет (или не одна) строки: {a}")
    head = HELPER
    for name in LIBS:
        text = read(WEB / name)
        if "</script" in text.lower():
            sys.exit(f"{name}: внутри есть </script — во встроенный блок не положить")
        head += lib_block(name, text)
    head += HELPER_END
    pos = html.index('<script type="module">')
    html = html[:pos] + head + html[pos:]
    html = html.replace(IMPORT_SRC, IMPORT_ONE).replace(WORKER_SRC, WORKER_ONE)
    out.parent.mkdir(parents=True, exist_ok=True)
    write(out, html)
    print(f"собрано -> {out} ({len(html.encode()) // 1024} КБ)")


def split(src):
    html = read(src)
    m = re.search(r"<!-- <<ESPD-SINGLE.*?ESPD-SINGLE>> -->\r?\n", html, flags=re.S)
    if not m:
        sys.exit(f"{src}: не похоже на сборку build_web_single.py (нет меток ESPD-SINGLE)")
    for name in LIBS:
        lib = re.search(rf'<script type="text/plain" id="{re.escape(name)}">\r?\n(.*?)</script>', m.group(0), flags=re.S)
        if not lib:
            sys.exit(f"{src}: нет блока {name}")
        write(WEB / name, lib.group(1))
    html = html[:m.start()] + html[m.end():]
    html = html.replace(IMPORT_ONE, IMPORT_SRC).replace(WORKER_ONE, WORKER_SRC)
    write(WEB / "index.html", html)
    print(f"разобрано {src.name} -> web/ ({', '.join(('index.html',) + LIBS)}); вшить в start_web.py — embed_web.py")


ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument("-o", "--out", type=pathlib.Path, default=ROOT / "dist" / "espdisp_web.html")
ap.add_argument("--split", type=pathlib.Path, metavar="FILE", help="разобрать FILE обратно в web/")
args = ap.parse_args()
split(args.split) if args.split else build(args.out)
