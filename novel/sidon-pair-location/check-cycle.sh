#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-balanced.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' CycleRepair.lean; then exit 1; fi
sha256sum CycleRepair.lean
lean -DwarningAsError=true -o CycleRepair.olean CycleRepair.lean | tee cycle-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('cycle-axioms.txt').read_text()
names={'core_predecessor','orbit_isolated','isolated_budget_split','leafless_cycle_step','arbitrary_exact_reduction','exact_repair_cost'}
rows=re.findall(r"'SidonInsertionRepair\.([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(names) or {n for n,_ in rows}!=names: raise SystemExit("incomplete named audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit("forbidden axioms "+n)
print("PASS six cycle repair axiom reports")
PY
python3 -I cycle_crosscheck.py
python3 -I -O cycle_crosscheck.py
echo 'BUILD EXIT 0; CYCLE REPAIR AUDIT PASS'
