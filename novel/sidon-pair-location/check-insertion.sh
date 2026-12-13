#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' InsertionRepair.lean; then exit 1; fi
lean -DwarningAsError=true -o SidonPairLocation.olean SidonPairLocation.lean
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -o InsertionRepair.olean InsertionRepair.lean | tee insertion-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('insertion-axioms.txt').read_text()
expected={'mem_collisions','collisions_nodup','head_unique','tail_unique','cover_bound','insertion_deletion_lower_bound','two_is_sharp'}
allowed={'propext','Classical.choice','Quot.sound'}
found={}
for name,body in re.findall(r"'SidonInsertionRepair\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
    found[name]={a.strip() for a in body.split(',') if a.strip()}
for name in re.findall(r"'SidonInsertionRepair\.([^']+)' does not depend on any axioms",s):
    found[name]=set()
if expected-found.keys(): raise SystemExit(f'missing reports: {expected-found.keys()}')
for n in expected:
    if found[n]-allowed: raise SystemExit(f'unapproved axioms {n}: {found[n]-allowed}')
print('PASS seven transitive axiom reports')
PY
python3 -I insertion_crosscheck.py
echo 'BUILD EXIT 0; AUDIT PASS'
