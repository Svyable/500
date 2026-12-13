"""Fail closed on missing endpoint records or nonstandard axioms."""
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text()
for name in sys.argv[2:]:
    records = re.findall(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    clean = re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", log)
    if not records and not clean:
        raise SystemExit("missing axiom record: " + name)
    for record in records:
        names = {s.strip() for s in record.split(",") if s.strip()}
        if names - allowed:
            raise SystemExit(f"{name}: forbidden axioms {names - allowed}")
    print("endpoint axiom gate PASS:", name)
