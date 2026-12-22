#!/usr/bin/env bash
# Certification: Lean 4.36 + pinned Mathlib, zero sorry, axiom audit,
# C++ hill-climb checker, independent python checker (both modes).
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"

echo "== toolchain =="
lean --version | grep -F 'version 4.36.0'

echo "== fetch pinned Mathlib cache (modules used) =="
lake exe cache get Mathlib.Algebra.CharP.Basic Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination \
  Mathlib.Tactic.NormNum Mathlib.LinearAlgebra.Matrix.Trace \
  Mathlib.Algebra.Field.ZMod Mathlib.Data.Fin.VecNotation \
  Mathlib.GroupTheory.Perm.Basic Mathlib.Data.Fintype.Card \
  Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Pi \
  Mathlib.Data.Fintype.Prod || true

echo "== build Triple42 + Floor42 =="
lake build Triple42 Floor42 2>&1 | tee build.log
echo "build exit 0"

echo "== zero sorry / admit / native_decide / custom axiom in source =="
if grep -nE '\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\b' \
    Triple42.lean Floor42.lean; then
  echo "FAIL: forbidden token found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit =="
if grep -q 'sorryAx' build.log; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi
grep -E "depends on axioms|does not depend" build.log
if grep -E "depends on axioms" build.log | \
   grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]'; then
  echo "FAIL: non-standard axioms present" >&2; exit 1
fi
echo "axioms subset of {propext, Classical.choice, Quot.sound}"
rm -f build.log

echo "== C++ hill-climb checker =="
g++ -O2 -std=c++17 -o /tmp/check_476_char3_triple42 check.cpp
/tmp/check_476_char3_triple42

echo "== floor42 exact classes + annealing checker =="
g++ -O3 -std=c++17 -pthread -o /tmp/check_476_char3_floor42 check_floor42.cpp
/tmp/check_476_char3_floor42

echo "== independent python checker (both modes) =="
python3 check.py
python3 -O check.py
python3 check_floor42.py
python3 -O check_floor42.py

echo "ALL CHECKS PASSED"
