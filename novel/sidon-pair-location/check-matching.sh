#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-insertion.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' MatchingRepair.lean; then exit 1; fi
lean -DwarningAsError=true -o MatchingRepair.olean MatchingRepair.lean | tee matching-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('matching-axioms.txt').read_text()
expected={'pairing_to_cover','cover_to_pairing','cover_budget_iff','mixed_budget_iff','insertion_iff_covers','no_midpoint_budget_iff','midpoint_budget_iff'}
allowed={'propext','Classical.choice','Quot.sound'}
found={}
for n,b in re.findall(r"'SidonInsertionRepair\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
    found[n]={a.strip() for a in b.split(',') if a.strip()}
for n in re.findall(r"'SidonInsertionRepair\.([^']+)' does not depend on any axioms",s):found[n]=set()
if expected-found.keys():raise SystemExit(f'missing reports: {expected-found.keys()}')
for n in expected:
    if found[n]-allowed:raise SystemExit(f'unapproved axioms {n}: {found[n]-allowed}')
print('PASS seven matching and insertion axiom reports')
PY
python3 -I matching_crosscheck.py
echo 'BUILD EXIT 0; MATCHING AUDIT PASS'

lean -DwarningAsError=true -o TwoHole.olean TwoHole.lean | tee two-hole-axioms.txt
for name in two_hole two_hole_sharp; do
  grep -Fx "'SidonInsertionRepair.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" two-hole-axioms.txt
done
leanchecker TwoHole
lean -DwarningAsError=true TwoHoleControl.lean
