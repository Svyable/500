#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:$LEAN_PATH"
if grep -Enw 'sorry|admit|axiom|native_decide' Runner.lean Audit.lean Triple.lean TripleAudit.lean; then exit 1; fi
lean -DwarningAsError=true -o Runner.olean Runner.lean
lean -DwarningAsError=true -o Triple.olean Triple.lean
log=$(mktemp)
trap 'rm -f "$log" WrongValue.lean' EXIT
lean -DwarningAsError=true Audit.lean | tee "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" = 13
leanchecker -v Runner
lean -DwarningAsError=true TripleAudit.lean | tee "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" = 5
leanchecker -v Triple
printf '%s\n' 'import Triple' 'example : Runner.Triple.Exact3 9 5 (8/25) := by' \
  '  have h := Runner.Triple.sumSpectrum 9 5 (by decide) (by decide) (by decide)' \
  '  unfold Runner.Triple.value at h; norm_num at h; exact h' > WrongValue.lean
if lean WrongValue.lean > "$log" 2>&1; then exit 1; fi
grep -qi 'mismatch' "$log"
echo 'Rejected 8/25 for speeds 9, 5, 14 as expected.'
printf '%s\n' 'import Runner' 'example : Runner.Exact 8 11 (7/31) := Runner.counterexample.1' > WrongValue.lean
if lean WrongValue.lean > "$log" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$log"
echo 'Rejected 7/31 as expected.'
