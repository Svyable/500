#!/usr/bin/env bash
# Core-only certification: Lean 4.36, warnings as errors, zero sorry,
# axiom audit, independent brute-force cross-check.
set -euo pipefail
cd "$(dirname "$0")"

LEAN=(elan run leanprover/lean4:v4.36.0 lean)
command -v elan >/dev/null || LEAN=("$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean)

echo "== toolchain =="
"${LEAN[@]}" --version
cat lean-toolchain

echo "== build (warnings as errors) =="
"${LEAN[@]}" -DwarningAsError=true -o SidonPairLocation.olean SidonPairLocation.lean
echo "build exit 0"

echo "== zero sorry / no extra axioms in source =="
if grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b' SidonPairLocation.lean Axioms.lean; then
  echo "FAIL: sorry/admit/axiom found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit =="
LEAN_PATH=. "${LEAN[@]}" Axioms.lean | tee axioms.txt
if grep -q 'sorryAx' axioms.txt; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi

echo "== independent brute-force cross-check =="
python3 crosscheck.py

echo "ALL CHECKS PASSED"
