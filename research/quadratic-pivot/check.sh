set -euo pipefail
export LEAN_PATH=.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean -j2 -DwarningAsError=true -o Sens.olean Sens.lean | tee "$tmp/audit"
targets=(QuadraticPivot.exactArity QuadraticPivot.rigidity QuadraticPivot.noOneCubic)
for t in "${targets[@]}"; do
  grep -Fx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done
leanchecker -v Sens
leanexport Sens -- "${targets[@]}" > "$tmp/proof.ndjson"
leanchecker-paranoid --from-export "$tmp/proof.ndjson"
lean4lean --import "$tmp/proof.ndjson"
cat > "$tmp/Bad.lean" <<'LEAN'
import Sens
open QuadraticPivot
-- Delete the correction on the first two coordinates of one triple.
example : loss witness [0,1] = quad (fun _ => 1) (fun _ _ => 0) [0,1] := by decide
LEAN
if lean "$tmp/Bad.lean" > "$tmp/rejected" 2>&1; then exit 1; fi
cat "$tmp/rejected"
grep -Fx 'is false' "$tmp/rejected"
