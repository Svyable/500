#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-exterior.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' BalancedCore.lean; then exit 1; fi
sha256sum BalancedCore.lean
lean -DwarningAsError=true -o BalancedCore.olean BalancedCore.lean | tee balanced-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('balanced-axioms.txt').read_text()
names={'supplement_spec','nonleaf_has_predecessor','nonleaf_balanced_labels','no_subset_mean_forest','no_subset_mean_no_midpoint','no_subset_mean_leaf_step','no_subset_mean_insertion_step','near_top_no_mean','interior_band_fixture'}
rows=re.findall(r"'SidonInsertionRepair\.([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(names) or {n for n,_ in rows}!=names: raise SystemExit("incomplete named audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit("forbidden axioms "+n)
print("PASS nine balanced-core axiom reports")
PY
python3 -I balanced_crosscheck.py
python3 -I -O balanced_crosscheck.py
echo 'BUILD EXIT 0; BALANCED-CORE AUDIT PASS'
