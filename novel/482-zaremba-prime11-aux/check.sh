#!/usr/bin/env bash
# Core-only certification: Lean 4.36, warnings as errors, zero sorry,
# axiom audit, independent exact checker (also under python3 -O).
set -euo pipefail
cd "$(dirname "$0")"
LEAN=(elan run leanprover/lean4:v4.36.0 lean)
command -v elan >/dev/null || LEAN=("$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean)
echo "== toolchain =="
"${LEAN[@]}" --version
cat lean-toolchain
echo "== build (warnings as errors) =="
"${LEAN[@]}" -DwarningAsError=true -o ZarembaPrime11Aux.olean ZarembaPrime11Aux.lean
echo "build exit 0"
echo "== zero sorry / no native_decide / no extra axioms in source =="
if grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b' ZarembaPrime11Aux.lean Axioms.lean; then
  echo "FAIL: sorry/admit/native_decide/axiom found" >&2; exit 1
fi
echo "none found"
echo "== axiom audit =="
LEAN_PATH=. "${LEAN[@]}" Axioms.lean | tee axioms.txt
if grep -qE 'sorryAx|ofReduceBool' axioms.txt; then
  echo "FAIL: sorryAx/ofReduceBool present" >&2; exit 1
fi
echo "== independent exact checker =="
python3 check_zaremba_aux.py
python3 -O check_zaremba_aux.py
echo "ALL CHECKS PASSED"
