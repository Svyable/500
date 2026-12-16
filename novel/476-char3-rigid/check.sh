#!/usr/bin/env bash
# Certification: Lean 4.36 core-only, warnings as errors, zero sorry,
# axiom audit, C++ exhaustive checker, python certificate (both modes).
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"

echo "== toolchain =="
elan run leanprover/lean4:v4.36.0 lean --version | grep -F 'version 4.36.0'
cat lean-toolchain

echo "== build Rigid.lean (warnings as errors) =="
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true Rigid.lean \
  | tee build.log
echo "build exit 0"

echo "== zero sorry / admit / native_decide / custom axiom in source =="
if grep -nE '\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*axiom\b' \
    Rigid.lean; then
  echo "FAIL: forbidden token found" >&2
  exit 1
fi
echo "none found"

echo "== axiom audit =="
if grep -q 'sorryAx' build.log; then
  echo "FAIL: sorryAx present" >&2
  exit 1
fi
grep -E "depends on axioms|does not depend" build.log
if grep -E "depends on axioms" build.log | \
   grep -vE '\[(propext|Quot\.sound)(, (propext|Quot\.sound))*\]'; then
  echo "FAIL: non-standard axioms present" >&2
  exit 1
fi
echo "axioms subset of {propext, Quot.sound}"

echo "== C++ exhaustive checker =="
g++ -O2 -std=c++17 -o /tmp/check_476_char3_rigid check.cpp
/tmp/check_476_char3_rigid

echo "== python certificate checker (both modes) =="
python3 check.py
python3 -O check.py

rm -f build.log
echo "ALL CHECKS PASSED"
