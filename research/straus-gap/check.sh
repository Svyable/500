#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:$LEAN_PATH"
if grep -Enw 'sorry|admit|axiom|native_decide' Gap.lean Pointwise.lean Equality.lean Audit.lean; then exit 1; fi
for module in Gap Pointwise Equality; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
log=$(mktemp)
trap 'rm -f "$log" TooStrong.lean' EXIT
lean -DwarningAsError=true Audit.lean | tee "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" = 5
leanchecker -v Gap Pointwise Equality
echo 'import Gap
example : 23*(24793+1-2*12320)^2 > 22*(24793+1) := by decide' > TooStrong.lean
if lean TooStrong.lean > "$log" 2>&1; then exit 1; fi
grep -i 'is false' "$log"
