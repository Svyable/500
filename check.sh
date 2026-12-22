#!/bin/bash
set -euo pipefail
if grep -En '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe)\b' TwoBlock.lean Density.lean Ternary.lean Four.lean Rectangular.lean Solution.lean; then exit 1; fi
lake --wfail build Solution
git diff --exit-code -- lake-manifest.json
printf '%s\n' 'import Solution' '#print axioms Trifference.ThreeBlock.long_side' '#print axioms Trifference.ThreeBlock.Wide.exact_wide' > Audit.lean
lake env lean -DwarningAsError=true Audit.lean | tee audit.log
for name in Trifference.ThreeBlock.long_side Trifference.ThreeBlock.Wide.exact_wide; do
  grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
lake env leanchecker Solution
printf '%s\n' 'import Four' 'open Trifference.ThreeBlock' 'example : opposite 2 ≠ 2 := by decide' > Bad.lean
if lake env lean Bad.lean > bad.log 2>&1; then exit 1; fi
grep -i 'is false' bad.log
lake comparator --config comparator.json
