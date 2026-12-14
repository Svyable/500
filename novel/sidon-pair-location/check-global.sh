#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-cycle.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' GlobalResilience.lean; then exit 1; fi
lean -DwarningAsError=true -o GlobalResilience.olean GlobalResilience.lean | tee global-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('global-axioms.txt').read_text()
names={'ledger_nodup','global_collision_mass','forward_slots_count','forward_collision_mass','short_repair','short_forward_repair','low_candidate_count','exists_blocks','common_deletion','global_resilience','forward_resilience','forward_robust_bound'}
rows=re.findall(r"'SidonInsertionRepair\.([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(names) or {n for n,_ in rows}!=names: raise SystemExit("incomplete named audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit("forbidden axioms "+n)
print("PASS twelve global resilience axiom reports")
PY
python3 -I global_crosscheck.py
python3 -I -O global_crosscheck.py
echo 'BUILD EXIT 0; GLOBAL RESILIENCE AUDIT PASS'
