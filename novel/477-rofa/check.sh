#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
if grep -En '\b(sorry|admit|axiom|constant|native_decide|sorryAx|unsafe|implemented_by)\b' *.lean; then exit 1; fi
for m in Statement Alpha Positions Path Blocks Assembly Four Main; do
  lean -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
lean -DwarningAsError=true --stdin <<'EOF' | tee "$work/audit"
import Main
open Rofa
-- Restate both bijections independently of the construction.
example (k n : Nat) (hk : 0 < k) (hn : 0 < n) (v : Option (Fin k × Fin n)) :
    ∃ L : Option (Fin k × Fin n) → Nat,
      L v = 0 ∧ (∀ u, L u ≤ k*n) ∧
      (∀ u w, L u = L w → u = w) ∧
      (∀ x, x ≤ k*n → ∃ u, L u = x) ∧
      (∀ e, 0 < difference L e ∧ difference L e ≤ k*n) ∧
      (∀ e f, difference L e = difference L f → e = f) ∧
      (∀ x, 0 < x → x ≤ k*n → ∃ e, difference L e = x) :=
  zeroRotatable k n hk hn v
#print axioms Rofa.zeroRotatable
EOF
grep -Fxq "'Rofa.zeroRotatable' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit"
reject() {
  local src="$1" edit="$2"
  sed "$edit" "$src" > "$work/Bad.lean"
  if cmp -s "$src" "$work/Bad.lean"; then exit 1; fi
  if lean --root="$work" "$work/Bad.lean" > "$work/bad" 2>&1; then exit 1; fi
  grep -Eq 'omega could not prove|unsolved goals|tactic.*failed|Type mismatch' "$work/bad"
  echo "Rejected mutation in $src"
}
reject Blocks.lean 's/then i else k-1-i/then i else i/'
reject Four.lean 's/(M+8) 1 else/(M+8) 0 else/'
echo 'PASS Rofa.zeroRotatable'
