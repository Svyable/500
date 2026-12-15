#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check-balanced.sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom[[:space:]]' GeneralRepair.lean; then exit 1; fi
lean -DwarningAsError=true -o GeneralRepair.olean GeneralRepair.lean | tee general-axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('general-axioms.txt').read_text()
names={'nonleaf_two_neighbors','shared_label_exact','two_neighbor_choice','split_budget_iff','opening_exposes_leaf','repair_tree_exact','exists_repair_tree','full_no_midpoint_tree','full_midpoint_tree','full_insertion_optimum'}
rows=re.findall(r"'SidonInsertionRepair\.([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
if len(rows)!=len(names) or {n for n,_ in rows}!=names: raise SystemExit("incomplete named audit")
for n,a in rows:
    if {x.strip() for x in a.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: raise SystemExit("forbidden axioms "+n)
print("PASS ten general repair axiom reports")
PY
python3 -I general_crosscheck.py
python3 -I -O general_crosscheck.py
echo 'BUILD EXIT 0; GENERAL REPAIR AUDIT PASS'
