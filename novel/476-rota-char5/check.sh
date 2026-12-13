#!/usr/bin/env bash
# Core-only certification: Lean 4.36, warnings as errors, zero sorry,
# axiom audit, exact checker (also under python3 -O).
# Pass --full to also replay the order-6 Latin enumeration (~30 s).
set -euo pipefail
cd "$(dirname "$0")"

LEAN=(elan run leanprover/lean4:v4.36.0 lean)
command -v elan >/dev/null || LEAN=("$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean)

echo "== toolchain =="
"${LEAN[@]}" --version
cat lean-toolchain

echo "== build (warnings as errors) =="
"${LEAN[@]}" -DwarningAsError=true -o RotaChar5.olean RotaChar5.lean
echo "build exit 0"

echo "== zero sorry / no extra axioms in source =="
if grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b' RotaChar5.lean Axioms.lean; then
  echo "FAIL: sorry/admit/axiom found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit =="
LEAN_PATH=. "${LEAN[@]}" Axioms.lean | tee axioms.txt
if grep -q 'sorryAx' axioms.txt; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi
rm -f RotaChar5.olean

echo "== exact checker =="
python3 check_char5.py "$@"
python3 -O check_char5.py

echo "ALL CHECKS PASSED"
