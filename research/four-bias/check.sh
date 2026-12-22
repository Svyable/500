set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH=.:$LEAN_PATH
for name in Walsh Exact Fourth Blocks Links Equality Support Attain Classify; do
  lean -j2 -DwarningAsError=true -o "$name.olean" "$name.lean" | tee -a "$tmp/audit"
done
for name in cap nine sharpMass quartic blockDegree nineBlocks missedReturns disjointCap improved exampleCount restricted blockSupport witness; do
  grep -Fx "'FourBias.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done
# Bound peak memory by replaying three modules per process.
leanchecker -v Walsh Exact Fourth
leanchecker -v Blocks Links Equality
leanchecker -v Support Attain Classify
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
