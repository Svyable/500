#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-exterior.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' ExteriorPacking.lean; then exit 1; fi
lean -DwarningAsError=true -o ExteriorPacking.olean ExteriorPacking.lean | tee packing-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('packing-axioms.txt').read_text()
expected={'packing_le_cover','exterior_packing_of_minimal','exterior_rho_eq_packing','interior_packing_gap','packing_boundary'}
allowed={'propext','Classical.choice','Quot.sound'}
found={}
for n,b in re.findall(r"'SidonInsertionRepair\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
    found[n]={a.strip() for a in b.split(',') if a.strip()}
for n in re.findall(r"'SidonInsertionRepair\.([^']+)' does not depend on any axioms",s):found[n]=set()
if expected-found.keys():raise SystemExit(f'missing reports: {expected-found.keys()}')
for n in expected:
    if found[n]-allowed:raise SystemExit(f'unapproved axioms {n}: {found[n]-allowed}')
print('PASS five packing axiom reports')
PY
python3 -I packing_crosscheck.py
echo 'BUILD EXIT 0; PACKING AUDIT PASS'
