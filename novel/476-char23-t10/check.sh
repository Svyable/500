#!/usr/bin/env bash
# Certification: Lean 4.36, warnings as errors, zero sorry, axiom audit,
# independent checker (python3 and python3 -O).
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"

echo "== toolchain =="
lean --version | grep -F 'version 4.36.0'

echo "== fetch pinned Mathlib cache (modules used) =="
lake exe cache get Mathlib.Algebra.CharP.Basic Mathlib.Tactic.Ring \
  Mathlib.Data.Matrix.Mul || true

echo "== build Char23 + T10 (warnings as errors) =="
lake build Char23 T10 2>&1 | tee build.log
echo "build exit 0"

echo "== zero sorry / admit / native_decide / custom axiom in source =="
if grep -nE '\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\b' \
    Char23.lean T10.lean; then
  echo "FAIL: forbidden token found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit =="
if grep -q 'sorryAx' build.log; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi
grep -E "depends on axioms" build.log || true

echo "== independent checker =="
python3 check.py
python3 -O check.py

echo "ALL CHECKS PASSED"
