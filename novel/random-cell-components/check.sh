#!/usr/bin/env bash
# Certification: Lean 4.36 + pinned Mathlib, warnings as errors, zero sorry,
# axiom audit (standard axioms only), brute-force controls.
set -euo pipefail
cd "$(dirname "$0")"

echo "== toolchain =="
lake env lean --version
cat lean-toolchain

echo "== library build =="
lake build

echo "== audit file (warnings as errors) =="
lake env lean -DwarningAsError=true Audit.lean | tee axioms.txt

echo "== zero sorry / no extra axioms in source =="
if grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b' RandomCellComponents RandomCellComponents.lean Audit.lean; then
  echo "FAIL: sorry/admit/axiom found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit: standard axioms only =="
if grep -q 'sorryAx' axioms.txt; then echo "FAIL: sorryAx" >&2; exit 1; fi
if grep "depends on axioms" axioms.txt | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]"; then
  echo "FAIL: nonstandard axiom" >&2; exit 1
fi
grep -cE "depends on axioms|does not depend" axioms.txt
echo "standard axioms only"

echo "== brute-force controls =="
python3 control.py

echo "ALL CHECKS PASSED"
