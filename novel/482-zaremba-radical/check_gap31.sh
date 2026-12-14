#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check_advance.sh
if grep -nE '\b(sorry|admit|native_decide|sorryAx|ofReduceBool|trustCompiler)\b|^[[:space:]]*axiom[[:space:]]' Gap31.lean Gap31Axioms.lean; then exit 1; fi
lake --wfail build Gap31
lake env lean -DwarningAsError=true Gap31Axioms.lean | tee gap31-axioms.log
python3 - <<'PY'
import re
from pathlib import Path
names={l.split()[-1] for l in Path('Gap31Axioms.lean').read_text().splitlines() if l.startswith('#print axioms ')}
rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",Path('gap31-axioms.log').read_text())
if len(rows)!=25 or {n for n,_ in rows}!=names: raise SystemExit("incomplete audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit(n)
print("PASS 25 new named declarations")
PY
lake env leanchecker --verbose Gap31
echo 'PASS full tower replay'
