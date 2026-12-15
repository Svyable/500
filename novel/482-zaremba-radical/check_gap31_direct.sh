#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_gap31.py
python3 -O check_gap31.py
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' Gap31Direct.lean; then exit 1; fi
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Gap31Direct.lean | tee gap31-direct.log
python3 - <<'PY'
import re
from pathlib import Path
s=Path('Gap31Direct.lean').read_text()
names={'Gap31Direct.'+l.split()[-1] for l in s.splitlines() if l.startswith('#print axioms ')}
rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",Path('gap31-direct.log').read_text())
if len(rows)!=10 or {n for n,_ in rows}!=names: raise SystemExit("incomplete core audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit(n)
print("PASS core direct witnesses; ten audits")
PY
