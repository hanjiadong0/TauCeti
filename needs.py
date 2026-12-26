"""The Mathlib modules that the drafts import, also through Tau Ceti files. Arguments: the folders with the files of each draft; the library is the working folder."""
import pathlib, re, sys
out = set()
for draft in map(pathlib.Path, sys.argv[1:]):
    todo, seen = [p.relative_to(draft).as_posix()[:-5].replace("/", ".") for p in draft.rglob("*.lean")], set()
    near = draft.parent / "near.txt"          # library files for the linter
    todo += near.read_text(encoding="utf-8").split() if near.exists() else []
    while todo:
        m = todo.pop()
        name = m.replace(".", "/") + ".lean"
        file = next((f for f in (draft / name, pathlib.Path(name)) if f.is_file()), None)
        if m in seen or not file:
            continue
        seen.add(m)
        for x in re.findall(r"(?m)^(?:public )?(?:meta )?import (?:all )?([\w.]+)", file.read_text(encoding="utf-8")):
            (todo.append if x.startswith("TauCeti.") else out.add)(x)
print(*sorted(x for x in out if x.startswith("Mathlib.")))
