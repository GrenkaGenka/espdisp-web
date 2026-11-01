"""Вшивает страницу web/ (index.html, espd.js, scenes.js, encoder.js) в start_web.py — после правок страницы запустить:

  python tools/embed_web.py
"""
import base64
import pathlib
import re
import zlib

ROOT = pathlib.Path(__file__).resolve().parents[1]
FILES = ("index.html", "espd.js", "scenes.js", "encoder.js")

lines = ["# <<EMBED", "ASSETS = {"]
for name in FILES:
    blob = base64.b64encode(zlib.compress((ROOT / "web" / name).read_bytes(), 9)).decode()
    lines.append(f'    "{name}": (')
    lines += [f'        "{blob[i:i + 100]}"' for i in range(0, len(blob), 100)]
    lines.append("    ),")
lines += ["}", "# EMBED>>"]

target = ROOT / "start_web.py"
src = target.read_text(encoding="utf-8")
new = re.sub(r"# <<EMBED.*?# EMBED>>", lambda _m: "\n".join(lines), src, flags=re.S)
target.write_text(new, encoding="utf-8", newline="\n")
print(f"вшито {', '.join(FILES)} -> {target.name} ({len(new) // 1024} КБ)")
