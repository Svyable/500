set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH=.
mods=(Eight Roots Turns Slots Fan Grow Frontier Seed)
for mod in "${mods[@]}" Lower; do cp "$mod.lean" "$tmp/"; done
python3 grow.py 20 > "$tmp/Cap20.lean"
cd "$tmp"
echo 'e458e728e6777f2f70f4aa1d3894b595272a9e19e2f3a0bbc8a573e3cc40e2c7  Cap20.lean' | sha256sum -c -
for mod in "${mods[@]}" Cap20 Lower; do
  lean -j1 -DElab.async=false -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a audit
done
targets=(Grow.order102_of_exhaustion Grow.noHex Grow.order42)
for t in "${targets[@]}"; do
  grep -Fx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" audit
done
# A valid proof for a child state cannot replace the six-cycle root.
cat > BadCut.lean <<'LEAN'
import Cap20
open Grow
example : check 20 61 hex (.sealed 20 part20_0S part20_0) = true := by decide +kernel
LEAN
if lean BadCut.lean > rejection 2>&1; then
  echo 'Accepted a different state at a cut'
  exit 1
fi
cat rejection
grep -Fx 'is false' rejection
for mod in Grow Frontier Seed Cap20 Lower; do
  leanchecker -v "$mod"
done
leanexport Lower -- "${targets[@]}" > extension.ndjson
leanchecker-paranoid --from-export extension.ndjson
lean4lean --import extension.ndjson
