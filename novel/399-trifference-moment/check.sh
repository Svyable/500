#!/usr/bin/env bash
# Core-only certification: Lean 4.36, warnings as errors, zero sorry,
# axiom audit (printed by the file itself), independent checker.
set -euo pipefail
cd "$(dirname "$0")"

LEAN=(elan run leanprover/lean4:v4.36.0 lean)
command -v elan >/dev/null || LEAN=("$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean)

echo "== toolchain =="
"${LEAN[@]}" --version
cat lean-toolchain

echo "== build (warnings as errors; decide over 4495 triples) =="
"${LEAN[@]}" -DwarningAsError=true TrifferenceMoment.lean | tee axioms.txt
echo "build exit 0"

echo "== zero sorry / no extra axioms in source =="
if grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b' TrifferenceMoment.lean; then
  echo "FAIL: sorry/admit/axiom found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit =="
if grep -q 'sorryAx' axioms.txt; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi
cat axioms.txt

echo "== independent checker =="
python3 check_trifference.py
python3 -O check_trifference.py

echo "ALL CHECKS PASSED"
