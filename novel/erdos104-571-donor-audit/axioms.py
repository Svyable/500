#!/usr/bin/env python3
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = Path(sys.argv[1]).read_text()
for name in sys.argv[2:]:
    pat = rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]"
    m = re.search(pat, lines)
    if m is None:
        if f"'{name}' does not depend on any axioms" in lines:
            continue
        raise SystemExit(f"missing axiom audit: {name}")
    axioms = {x.strip() for x in m.group(1).split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"nonstandard axioms: {name}: {axioms-allowed}")
    print(f"PASS {name}: {sorted(axioms)}")
