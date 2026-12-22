#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:${LEAN_PATH:-}"
lean -DwarningAsError=true -o Development.olean Development.lean
lean -DwarningAsError=true -o Rigidity.olean Rigidity.lean | tee rigidity.log
grep -Fx "'Piles.square_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]" rigidity.log
leanchecker Development
leanchecker Rigidity
if lean Negative.lean > mutation.log 2>&1; then exit 1; fi
grep -F 'is false' mutation.log
lean -DwarningAsError=true -o Tableaux.olean Tableaux.lean | tee tableaux.log
grep -Fx "'Piles.tableau_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]" tableaux.log
leanchecker Tableaux
