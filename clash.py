"""Names the library module near the draft that the linter cannot import together with the draft; prints nothing for another output. The pattern is CLASH of module_test.py."""
import pathlib, re, sys
out, near = (pathlib.Path(p).read_text(encoding="utf-8") for p in sys.argv[1:])
m = re.search(r"import (TauCeti[\w.]*) failed, environment already contains '[^\n]*?' from (TauCeti[\w.]*)", out)
print(next((x for x in m.groups() if x in near.split()), "") if m else "")
