#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe' Markov.lean Norm.lean Coupled.lean Cross.lean Audit.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean -DwarningAsError=true -o "$tmp/Markov.olean" Markov.lean
lean -DwarningAsError=true -o "$tmp/Norm.olean" Norm.lean
lean -DwarningAsError=true -o "$tmp/Coupled.olean" Coupled.lean
lean -DwarningAsError=true -o "$tmp/Cross.olean" Cross.lean
lean -DwarningAsError=true -o "$tmp/Audit.olean" Audit.lean | tee "$tmp/log"
decls=(
  Markov.unique Markov.unique_scaled instanceFive
  Markov.collision_bound Markov.unique_coupled instanceCoupled coverage_limit
  Markov.collision_three Markov.unique_three Markov.cross_bound Markov.unique_cross
  Markov.collision_cofactors Markov.unique_cofactors close_previous_escape joint_example size_escape
)
for decl in "${decls[@]}"; do
  grep -Fxq "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
leanchecker -v Markov
leanchecker -v Norm
leanchecker -v Coupled
leanchecker -v Cross
leanchecker -v Audit
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 13782649) : b = 135138 := (instanceFive h).2' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Wrong second coordinate rejected."
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 48928105) : b = 37667 := (instanceCoupled h).2' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Wrong coupled coordinate rejected."
printf '%s\n' 'import Audit' 'example {a b : Nat} (h : Markov.Triple a b 111242465) : b = 1278819 := (joint_example h).2' > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/badlog" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$tmp/badlog"
echo "Wrong joint coordinate rejected."
