set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH=.:$LEAN_PATH
for name in Walsh Exact Fourth Blocks Links Equality Support Attain Classify Eleven OddGap Rows Twenty Anchor FourProfiles Rigidity; do
  lean -j2 -DwarningAsError=true -o "$name.olean" "$name.lean" | tee -a "$tmp/audit"
done
for name in cap nine sharpMass quartic blockDegree nineBlocks missedReturns disjointCap improved exampleCount restricted blockSupport witness noEleven nineteenSpectrum twenty blockTwenty anchor fourProfiles ones9_invariant extraCosts listed_rigid; do
  grep -Fx "'FourBias.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done
# Bound peak memory by replaying one module per process.
for name in Walsh Exact Fourth Blocks Links Equality Support Attain Classify Eleven OddGap Rows Twenty Anchor FourProfiles Rigidity; do
  leanchecker -v "$name"
done
cat > "$tmp/Bad.lean" <<'LEAN'
import Exact
open FourBias
example : mass example9 ≤ 287 := by
  have v := (nine exampleFull exampleDegree (Fintype.card_fin 9)).2.1
  rw [exampleDefects] at v
  rw [show mass example9 = 288 by omega]
  norm_num
LEAN
if lean "$tmp/Bad.lean" > "$tmp/rejection" 2>&1; then exit 1; fi
cat "$tmp/rejection"
grep -Fx '⊢ False' "$tmp/rejection"
cat > "$tmp/Overlap.lean" <<'LEAN'
import Blocks
open FourBias
-- The same one-bit block repeated twice cannot meet the hypothesis.
example : Separate (fun _ : Fin 2 => ({0} : Finset (Fin 1))) := by
  intro i j _
  simp
LEAN
if lean "$tmp/Overlap.lean" > "$tmp/overlap" 2>&1; then exit 1; fi
cat "$tmp/overlap"
grep -Fx '⊢ False' "$tmp/overlap"
cat > "$tmp/TooMany.lean" <<'LEAN'
import Attain
open FourBias
example : 28 ≤ count example9 := by
  rw [exampleCount]
  norm_num
LEAN
if lean "$tmp/TooMany.lean" > "$tmp/tooMany" 2>&1; then exit 1; fi
cat "$tmp/tooMany"
grep -Fx '⊢ False' "$tmp/tooMany"
cat > "$tmp/FalseCases.lean" <<'LEAN'
import Eleven
open Finset FourBias
-- All four-subsets of five points really do cover every triple evenly.
example : ¬ Cycle4 ((univ : Finset (Fin 5)).powersetCard 4) := by
  have h : Cycle4 ((univ : Finset (Fin 5)).powersetCard 4) := by
    unfold Cycle4
    decide +kernel
  simp only [h,not_true_eq_false]
LEAN
if lean "$tmp/FalseCases.lean" > "$tmp/cycle" 2>&1; then exit 1; fi
cat "$tmp/cycle"
grep -Fx '⊢ False' "$tmp/cycle"
cat > "$tmp/Mistake.lean" <<'LEAN'
import FourProfiles
open FourBias
example : ones9 (tableFn table0) = ones9 (tableFn table1) := by
  rw [profile0.2.2.2.2,profile1.2.2.2.2]
  norm_num
LEAN
if lean "$tmp/Mistake.lean" > "$tmp/profile" 2>&1; then exit 1; fi
cat "$tmp/profile"
grep -Fx '⊢ False' "$tmp/profile"
# Increase the weight at the empty set by one. The constant moment must fail.
cat > "$tmp/BadMoment.lean" <<'LEAN'
import Rigidity
open Finset FourBias
example : (∑ x : Input9, (decodeWeight cert0 x + if x = ∅ then 1 else 0)) = 0 := by
  have h : (∑ x : Input9, decodeWeight cert0 x) = 0 := by simpa using dual0.2 ∅ (by simp)
  rw [sum_add_distrib,h]
  simp
LEAN
if lean "$tmp/BadMoment.lean" > "$tmp/moment" 2>&1; then exit 1; fi
cat "$tmp/moment"
grep -Fx '⊢ False' "$tmp/moment"
