#!/usr/bin/env bash
# Certification: Lean 4.36 + pinned Mathlib, zero sorry, axiom audit,
# independent checker (python3 and python3 -O).
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"

echo "== toolchain =="
lean --version | grep -F 'version 4.36.0'

echo "== fetch pinned Mathlib cache (modules used) =="
lake exe cache get Mathlib.Algebra.CharP.Basic Mathlib.Tactic.Ring \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum \
  Mathlib.Tactic.NormNum.Prime Mathlib.LinearAlgebra.Matrix.Trace \
  Mathlib.Algebra.Field.ZMod || true

echo "== build Char3H =="
lake build Char3H 2>&1 | tee build.log
echo "build exit 0"

echo "== zero sorry / admit / native_decide / custom axiom in source =="
if grep -nE '\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\b' \
    Char3H.lean; then
  echo "FAIL: forbidden token found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit =="
if grep -q 'sorryAx' build.log; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi
grep -E "depends on axioms" build.log
if grep -E "depends on axioms" build.log | \
   grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]'; then
  echo "FAIL: non-standard axioms present" >&2; exit 1
fi
echo "axioms subset of {propext, Classical.choice, Quot.sound}"
rm -f build.log

echo "== independent checker =="
python3 check.py
python3 -O check.py

echo "ALL CHECKS PASSED"
