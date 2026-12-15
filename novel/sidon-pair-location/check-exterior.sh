#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-matching.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' ExteriorRepair.lean; then exit 1; fi
lean -DwarningAsError=true -o ExteriorRepair.olean ExteriorRepair.lean | tee exterior-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('exterior-axioms.txt').read_text()
expected={'adjacent_iff_forward','forward_unique','forward_rank','higher_neighbor_unique','exterior_forest','leaf_step_budget_iff','exterior_leaf_step','exterior_insertion_step','interior_triangle'}
allowed={'propext','Classical.choice','Quot.sound'}
found={}
for n,b in re.findall(r"'SidonInsertionRepair\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
    found[n]={a.strip() for a in b.split(',') if a.strip()}
for n in re.findall(r"'SidonInsertionRepair\.([^']+)' does not depend on any axioms",s):found[n]=set()
if expected-found.keys():raise SystemExit(f'missing reports: {expected-found.keys()}')
for n in expected:
    if found[n]-allowed:raise SystemExit(f'unapproved axioms {n}: {found[n]-allowed}')
print('PASS nine exterior axiom reports')
PY
python3 -I exterior_crosscheck.py
echo 'BUILD EXIT 0; EXTERIOR AUDIT PASS'
