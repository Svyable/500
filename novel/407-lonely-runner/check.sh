#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:$LEAN_PATH"
if grep -Enw 'sorry|admit|axiom|native_decide' Runner.lean Audit.lean; then exit 1; fi
lean -DwarningAsError=true -o Runner.olean Runner.lean
log=$(mktemp)
trap 'rm -f "$log" WrongValue.lean' EXIT
lean -DwarningAsError=true Audit.lean | tee "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" = 13
leanchecker -v Runner
printf '%s\n' 'import Runner' 'example : Runner.Exact 8 11 (7/31) := Runner.counterexample.1' > WrongValue.lean
if lean WrongValue.lean > "$log" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$log"
echo 'Rejected 7/31 as expected.'
