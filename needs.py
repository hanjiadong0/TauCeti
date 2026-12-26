"""The Mathlib modules that the files of the draft import, also through Tau Ceti files."""
import pathlib, re, sys
todo, seen, out = [f[:-5].replace("/", ".") for f in sys.argv[1:]], set(), set()
while todo:
    m = todo.pop()
    if m in seen or not pathlib.Path(m.replace(".", "/") + ".lean").is_file():
        continue
    seen.add(m)
    text = pathlib.Path(m.replace(".", "/") + ".lean").read_text(encoding="utf-8")
    for x in re.findall(r"(?m)^(?:public )?(?:meta )?import (?:all )?([\w.]+)", text):
        (todo.append if x.startswith("TauCeti.") else out.add)(x)
print(*sorted(x for x in out if x.startswith("Mathlib.")))
