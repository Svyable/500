#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
build() {
  local dir=$1 m=$2
  if grep -En '\b(sorry|admit|axiom|constant|native_decide|sorryAx|unsafe|implemented_by)\b' "$dir/$m.lean"; then exit 1; fi
  lean -DwarningAsError=true --root="$dir" -o "$work/$m.olean" "$dir/$m.lean"
  leanchecker --verbose "$m"
}
for m in Alpha Positions Path Blocks; do build ../477-rofa "$m"; done
for m in Model Obstruction Classification Unequal Arbitrary; do build . "$m"; done
lean -DwarningAsError=true --stdin <<'EOF' | tee "$work/audit"
import Classification
import Unequal
import Arbitrary
open Mixed
example : ¬ ∀ ns, UnequalSpider ns → ZeroRotatable ns := notAllSpiders
example (ns : List Nat) (h : UnequalSpider ns) (s : ns.sum < 5) : ZeroRotatable ns := smaller ns h s
#print axioms Mixed.notAllSpiders
#print axioms Mixed.smaller
example : ¬ ∃ f, Grace 3 2 1 f ∧ f 1=0 := smallestWitness
example : ¬ (∀ a k n, 0<a → 2≤k → 0<n → a≠n → ∀ d, d≤a+k*n → Hit a k n d) :=
  counterexample
example (m : Nat) (hm : 2≤m) :
    (∀ d, d≤3+m*1 → ∃ f, Grace 3 m 1 f ∧ f d=0) ↔ 3 ∣ 3+m ∨ 4 ∣ 3+m :=
  classification m hm
example (a k n d : Nat) (lt : a<2*n) (hd : d≤a) (ok : a≠4 ∨ d≠2) :
    ∃ f, Grace a k n f ∧ f d=0 := unequal a k n d lt hd ok
#print axioms Mixed.Grace.full
#print axioms Mixed.shape
#print axioms Mixed.smallestWitness
#print axioms Mixed.counterexample
#print axioms Mixed.centered
#print axioms Mixed.other
#print axioms Mixed.classification
#print axioms Mixed.infiniteFailures
#print axioms Mixed.offset
#print axioms Mixed.unequal
EOF
for name in notAllSpiders smaller Grace.full shape smallestWitness counterexample centered other classification infiniteFailures offset unequal; do
  grep -Exq "'Mixed.$name' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" "$work/audit"
done
# Both nearby variants are false. Require failure at the stated type mismatch.
for bad in '¬ Hit 3 2 1 2 := smallestWitness' '¬ Hit 3 3 1 1 := smallestWitness'; do
  if printf 'import Classification\nopen Mixed\nexample : %s\n' "$bad" | lean --stdin >"$work/bad" 2>&1; then exit 1; fi
  grep -qi 'type mismatch' "$work/bad"
done
# Corrupt a real labeling. This one repeats the hub label at the next vertex.
sed 's/row 0 3 1 2 l/row 0 0 1 2 l/' Classification.lean > "$work/Bad.lean"
if cmp -s Classification.lean "$work/Bad.lean"; then exit 1; fi
if lean --root="$work" "$work/Bad.lean" > "$work/bad" 2>&1; then exit 1; fi
grep -q 'omega could not prove' "$work/bad"
echo 'PASS mixed spider audit and three negative controls'
