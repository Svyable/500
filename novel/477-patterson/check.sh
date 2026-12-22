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
for m in Insert TwoLeg Center Transfer LongSeed Longer Main Seam Return Turn Pairing Dilation Tripled Capacity Cross Fusion Relocate Doubled Reserve Seeds AllDoubled Barrier Exchange DenseThree Frontier Hook Tripod Mirror Branch Bouquet Spectrum TransportSpectrum; do build . "$m"; done
lean -DwarningAsError=true --stdin <<'EOF' | tee "$work/audit"
import Exchange
import Turn
import Hook
import DenseThree
import Frontier
import Tripled
import Tripod
import Dilation
import Bouquet
import TransportSpectrum
#print axioms Patterson.Mirror.rigidity
#print axioms Patterson.Mirror.classification
#print axioms Patterson.Mirror.rescueIff
example (m k : Nat) (hm : 5≤m) (hk : 0<k) :
    (¬ Patterson.Mirror.Rooted m ∧ Patterson.Mirror.Realized m k) ↔
      m=5 ∨ m%12=2 ∨ m%12=10 := Patterson.Mirror.rescueIff m k hm hk
#print axioms Patterson.Mirror.criterion
#print axioms Patterson.Mirror.localCriterion
#print axioms Patterson.Mirror.rescue
#print axioms Patterson.Dilation.lift
#print axioms Patterson.Dilation.layer
#print axioms Patterson.Dilation.twoLengths
#print axioms Patterson.tripodFit
#print axioms Patterson.tripod
#print axioms Patterson.beyondDouble
#print axioms Patterson.beyondLong
#print axioms Patterson.beyondInner
#print axioms Patterson.tripleSeam
#print axioms Patterson.tripledHub
open Mixed Patterson
example (a k n : Nat) (ha : 0<a) (hn : 0<n) (hk : 2≤k)
    (ne : a≠n) (le : a≤n+1) :
    ∀ d, d≤(a :: List.replicate k n).sum →
      ∃ f, Graceful (a :: List.replicate k n) f ∧ f d=0 :=
  oneOutlier a k n ha hn hk ne le
example : ZeroRotatable [1,3,3] := oneOutlier 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
example : ZeroRotatable [4,3,3] := oneOutlier 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬ ZeroRotatable [3,1,1] := fun h => noFirst (h 1 (by decide))
example (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n) (lt : a<2*n)
    (ex : a≠4*((n-1)/2)) : ZeroRotatable (a :: List.replicate k n) :=
  belowDouble a k n ha hk ne lt ex
example (n p k : Nat) (hn : 3≤n) (ok : n≠4) (hp : 1≤p) (hk : 2*p≤k+1) :
    ∀ i, i≤(List.replicate p (2*n) ++ List.replicate k n).sum →
      ∃ f, Graceful (List.replicate p (2*n) ++ List.replicate k n) f ∧ f i=0 :=
  doubled n p k hn ok hp hk
example (n p k : Nat) (hn : 0<n) (hp : 1≤p) (hk : 2*p≤k+1) :
    ∀ i, i≤(List.replicate p (2*n) ++ List.replicate k n).sum →
      ∃ f, Graceful (List.replicate p (2*n) ++ List.replicate k n) f ∧ f i=0 :=
  allDoubled n p k hn hp hk
example (xs ys : List Nat) (f : Lab) (h : Graceful xs f) (s : xs.sum=ys.sum) :
    Graceful ys f ↔ Exchange xs ys f := exchangeIff h s
example (f : Lab) (h : Graceful [4,2,2] f) (z : f 4=0) : ¬ Cuttable422 f :=
  noSingleCut f h z
example : ZeroRotatable [4,2,2] := allDoubled 2 1 2 (by decide) (by decide) (by decide)
example : ZeroRotatable [8,4,4] := allDoubled 4 1 2 (by decide) (by decide) (by decide)
example (n : Nat) (hn : 0<n) :
    ZeroRotatable (List.replicate 15 (2*n) ++ List.replicate 13 n) :=
  allDoubledSurplus n 2 hn
example : ¬HasPairs 16 42 := by
  rw [hasPairs_iff]
  decide +kernel
example (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n) (lt : a<2*n)
    (hn : n%4=2 ∨ n≤7) : ZeroRotatable (a :: List.replicate k n) :=
  belowDoubleReturn a k n ha hk ne lt hn
example (a k n : Nat) (ha : 0<a) (hk : 2≤k) (ne : a≠n) (lt : a<2*n) :
    ZeroRotatable (a :: List.replicate k n) := allBelowDouble a k n ha hk ne lt
#print axioms Patterson.belowDoubleSplice
#print axioms Patterson.allBelowDouble
#print axioms Patterson.belowDoubleReturn
#print axioms Patterson.hasPairs_iff
#print axioms Patterson.surplusBound
#print axioms Patterson.allDoubledSurplus
#print axioms Patterson.reserve
#print axioms Patterson.allDoubled
example (n : Nat) (hn : 0<n) :
    ZeroRotatable (List.replicate 11 (2*n) ++ List.replicate 11 n) :=
  allDoubledCapacity n 11 11 hn (by decide) (by decide) (by decide +kernel)
example (n : Nat) (hn : 0<n) :
    ZeroRotatable (List.replicate 100 (2*n) ++ [n]) :=
  allDoubledFree n 100 1 hn (by decide) (by decide)
#print axioms Patterson.allDoubledFree
#print axioms Patterson.allDoubledLog
#print axioms Patterson.allDoubledBalanced
#print axioms Patterson.allDoubledCapacity
#print axioms Patterson.allDoubledThree
#print axioms Patterson.exchangeIff
#print axioms Patterson.crossed422
#print axioms Patterson.noSingleCut
#print axioms Patterson.belowDouble
#print axioms Patterson.fuse
#print axioms Patterson.doubled
#print axioms Patterson.noCenterSeed
#print axioms Patterson.insert
#print axioms Patterson.fromPath
#print axioms Patterson.shorter
#print axioms Patterson.longer
#print axioms Patterson.oneOutlier
EOF
for name in Dilation.lift Dilation.layer Dilation.twoLengths Mirror.criterion Mirror.rescue Mirror.rigidity Mirror.classification Mirror.rescueIff insert fromPath shorter longer oneOutlier belowDouble belowDoubleSplice belowDoubleReturn allBelowDouble tripodFit tripod beyondDouble beyondLong beyondInner fuse doubled reserve allDoubled allDoubledCapacity allDoubledFree allDoubledLog allDoubledBalanced hasPairs_iff surplusBound allDoubledSurplus allDoubledThree exchangeIff crossed422; do
  grep -Fxq "'Patterson.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit"
done
grep -Fxq "'Patterson.Mirror.localCriterion' depends on axioms: [propext, Quot.sound]" "$work/audit"
grep -Fxq "'Patterson.tripleSeam' depends on axioms: [propext, Quot.sound]" "$work/audit"
grep -Fxq "'Patterson.tripledHub' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit"
grep -Fxq "'Patterson.noCenterSeed' depends on axioms: [propext, Quot.sound]" "$work/audit"
grep -Fxq "'Patterson.noSingleCut' depends on axioms: [propext, Quot.sound]" "$work/audit"
# Induce a duplicate on the exceptional two-leg construction.
sed 's/| 4 => 3\*m+6/| 4 => 3*m+7/' Center.lean > "$work/Bad.lean"
if cmp -s Center.lean "$work/Bad.lean"; then exit 1; fi
if lean --root="$work" "$work/Bad.lean" > "$work/bad" 2>&1; then exit 1; fi
grep -q 'omega could not prove' "$work/bad"
echo 'PASS exact statement, replay, axiom audit and rejected repeated label'
# Moving the forward slot by one breaks the pairing.
sed 's/2\*u+1 else u-1/2*u+2 else u-1/' Pairing.lean > "$work/BadSlot.lean"
if cmp -s Pairing.lean "$work/BadSlot.lean"; then exit 1; fi
if lean --root="$work" "$work/BadSlot.lean" > "$work/slot" 2>&1; then exit 1; fi
grep -q 'omega could not prove' "$work/slot"
echo 'PASS rejected shifted pair'

# Forget the crossed assignment. The two individual weights no longer match.
sed 's/fun i => 14-i/fun i => i/' Exchange.lean > "$work/Uncrossed.lean"
if cmp -s Exchange.lean "$work/Uncrossed.lean"; then exit 1; fi
if lean --root="$work" "$work/Uncrossed.lean" > "$work/uncrossed" 2>&1; then exit 1; fi
grep -Fxq 'is false' "$work/uncrossed"
echo 'PASS rejected uncrossed assignment'

# Using the same hub weight for each join is incompatible with the reflection.
sed 's/then charge p u-1 else/then u-1 else/' Cross.lean > "$work/BadCharge.lean"
if cmp -s Cross.lean "$work/BadCharge.lean"; then exit 1; fi
if lean --root="$work" "$work/BadCharge.lean" > "$work/badcharge" 2>&1; then exit 1; fi
grep -q 'omega could not prove' "$work/badcharge"
echo 'PASS rejected unpermuted hub weights'

python3 test_bouquet.py

# Deleting the isolated exception must invalidate the claimed equivalence.
echo 'import TransportSpectrum
open Patterson.Mirror
example : (¬ Rooted 5 ∧ Realized 5 1) ↔ 5%12=2 ∨ 5%12=10 :=
  rescueIff 5 1 (by decide) (by decide)' > "$work/BadFive.lean"
if lean --root="$work" "$work/BadFive.lean" > "$work/five" 2>&1; then exit 1; fi
grep -qi 'type mismatch' "$work/five"
echo 'PASS rejected loss of the five-edge exception'
