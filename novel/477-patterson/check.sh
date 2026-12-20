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
for m in Model Obstruction Arbitrary Unequal; do build ../477-mixed "$m"; done
for m in Insert TwoLeg Center Transfer LongSeed Longer Main; do build . "$m"; done
lean -DwarningAsError=true --stdin <<'EOF' | tee "$work/audit"
import Main
open Mixed Patterson
example (a k n : Nat) (ha : 0<a) (hn : 0<n) (hk : 2≤k)
    (ne : a≠n) (le : a≤n+1) :
    ∀ d, d≤(a :: List.replicate k n).sum →
      ∃ f, Graceful (a :: List.replicate k n) f ∧ f d=0 :=
  oneOutlier a k n ha hn hk ne le
example : ZeroRotatable [1,3,3] := oneOutlier 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
example : ZeroRotatable [4,3,3] := oneOutlier 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬ ZeroRotatable [3,1,1] := fun h => noFirst (h 1 (by decide))
#print axioms Patterson.insert
#print axioms Patterson.fromPath
#print axioms Patterson.shorter
#print axioms Patterson.longer
#print axioms Patterson.oneOutlier
EOF
for name in insert fromPath shorter longer oneOutlier; do
  grep -Fxq "'Patterson.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit"
done
# Induce a duplicate on the exceptional two-leg construction.
sed 's/| 4 => 3\*m+6/| 4 => 3*m+7/' Center.lean > "$work/Bad.lean"
if cmp -s Center.lean "$work/Bad.lean"; then exit 1; fi
if lean --root="$work" "$work/Bad.lean" > "$work/bad" 2>&1; then exit 1; fi
grep -q 'omega could not prove' "$work/bad"
echo 'PASS exact statement, replay, axiom audit and rejected repeated label'
