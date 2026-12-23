#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$LEAN_PATH:$PWD"
: > spine-audit.log
for M in Erdos539 EightSpine StackedFibers HeavyFibreBudget PathBudget ThinProjection ProjectedCrossBudget ThresholdCNF; do
  lean -DwarningAsError=true -o "$M.olean" "$M.lean" | tee -a spine-audit.log
  leanchecker "$M"
done
python3 - <<'PY'
import re
rows=[x for x in open("spine-audit.log") if "depends on axioms" in x]
allowed={"propext","choice","Classical.choice","Quot.sound"}
for row in rows:
    ax=set(re.search(r'\[([^\]]*)\]',row).group(1).split(', '))
    if not ax<=allowed: raise RuntimeError(row)
for name in ["singleton_gap_path_budget","singleton_gap_large_fibers","odd_thin_projection_bound","projected_cross_budget","product_threshold_cnf","unary_total_card"]:
    if not any("."+name+"'" in row for row in rows): raise RuntimeError("Missing audit "+name)
print(f"{len(rows)} standard-axiom audits accepted")
PY
python3 audit.py
python3 -O audit.py
# The book inequality is attained by a single two-element fibre.
# Deliberately ask the same proof to certify the false r+2 bound.
sed 's/    r+1≤(fiber (shadow F) i 0).card := by/    r+2≤(fiber (shadow F) i 0).card := by/' PathBudget.lean > BadPathBudget.lean
if lean -DwarningAsError=true BadPathBudget.lean > bad-path.log 2>&1; then
  echo "False strengthened path bound unexpectedly accepted"; exit 1
fi
grep -E 'omega could not prove|unsolved goals' bad-path.log
