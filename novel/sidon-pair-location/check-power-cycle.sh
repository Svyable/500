#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-cycle.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' PowerCycle.lean; then exit 1; fi
sha256sum PowerCycle.lean
lean -DwarningAsError=true -o PowerCycle.olean PowerCycle.lean | tee power-cycle-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('power-cycle-axioms.txt').read_text()
names={'ordered_power_sums','seed_sidon','vertex_valid','collision_cycle_perm','cycle_forward_succ','cycle_forward_close','cycle_length','no_midpoint','repair_covers','full_insertion_budget'}
rows=re.findall(r"'SidonInsertionRepair\.PowerCycle\.([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(names) or {n for n,_ in rows}!=names: raise SystemExit("incomplete named audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit("forbidden axioms "+n)
print("PASS ten power-cycle axiom reports")
PY
echo 'BUILD EXIT 0; POWER-CYCLE AUDIT PASS'
