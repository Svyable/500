set -euo pipefail
export LEAN_PATH=.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 rotations.py > "$tmp/generated"
cmp "$tmp/generated" Certificates.lean
python3 barriers.py
for mod in Hex Union Sharp Twist Pruning Eight Roots Turns Slots Fan Rotation Certificates Circumference Bridge; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a "$tmp/audit"
done
targets=(Hex.patch Hex.localBound Hex.twoThirds Hex.defectBound Hex.sharp Hex.Twist.count Hex.Twist.nearThreshold Hex.unionBound Hex.simultaneous Hex.everyMatching Eight.hexagon Eight.reduction Eight.order100 Eight.reduction100 Eight.order102 Eight.reduction102 Rotation.unrestricted Rotation.bipartite Eight.obstruction102)
for t in "${targets[@]}"; do
  grep -Fx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done
grep -Fx "'Hex.prune' depends on axioms: [propext, Quot.sound]" "$tmp/audit"
targets+=(Hex.prune)
for mod in Hex Sharp Twist Union Pruning Eight Roots Turns Slots Fan Rotation Certificates Circumference Bridge; do
  leanchecker -v "$mod"
done
leanexport Twist Union Pruning Eight Roots Turns Slots Fan Rotation Certificates Circumference Bridge -- "${targets[@]}" > "$tmp/proof.ndjson"
leanchecker-paranoid --from-export "$tmp/proof.ndjson"
lean4lean --import "$tmp/proof.ndjson"
# Changing the last shift to 2 creates a square on L0,R1,L1,R2.
cat > "$tmp/Bad.lean" <<'LEAN'
import Sharp
open Hex
example : search (fun x : P => [x,x+1,x+2]) (fun x => [x,x-1,x-2])
    0 1 0 [] [] = false := by decide
LEAN
if lean "$tmp/Bad.lean" > "$tmp/rejection" 2>&1; then
  echo 'Wrongly accepted a square-free claim for shifts 0,1,2'
  exit 1
fi
cat "$tmp/rejection"
grep -Fx 'is false' "$tmp/rejection"
# With the high bit of the third turn discarded, distinct turn triples collide.
sed 's/4\*(bit G p 2).val/0*(bit G p 2).val/' Eight.lean > "$tmp/Collision.lean"
if lean "$tmp/Collision.lean" > "$tmp/collision" 2>&1; then
  echo 'Wrongly accepted the lossy path encoding'
  exit 1
fi
grep -F 'omega could not prove the goal' "$tmp/collision"
# At 50 vertices per side there are 392 slots for 384 paths.
sed '0,/small : n ≤ 49/s//small : n ≤ 50/' Turns.lean > "$tmp/Over.lean"
if lean "$tmp/Over.lean" > "$tmp/over" 2>&1; then
  echo 'Wrongly accepted the relaxed saturation argument'
  exit 1
fi
grep -F 'omega could not prove the goal' "$tmp/over"
# Allowing a further vertex per side breaks the bound in the packing step at n=51.
sed 's/small : n ≤ 50/small : n ≤ 51/' Slots.lean > "$tmp/Extra.lean"
if lean "$tmp/Extra.lean" > "$tmp/extra" 2>&1; then
  echo 'Wrongly accepted the relaxed endpoint budget'
  exit 1
fi
grep -F 'omega could not prove the goal' "$tmp/extra"
# The 4-cycle certificate must visit distinct vertices.
cat > "$tmp/Broken.lean" <<'LEAN'
import Certificates
open Rotation
example : verify general 4 16 (ring 4) (.cycle [0,1,2,1]) = true := by decide
LEAN
if lean "$tmp/Broken.lean" > "$tmp/broken" 2>&1; then
  echo 'Wrongly accepted a repeated vertex in the rotation certificate'
  exit 1
fi
grep -Fx 'is false' "$tmp/broken"
