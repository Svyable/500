set -euo pipefail
export LEAN_PATH=.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean -j2 -DwarningAsError=true -o Ring.olean Ring.lean | tee "$tmp/audit"
grep -Fx "'RingParity.exactParity' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
leanchecker -v Ring
leanexport Ring -- RingParity.exactParity > "$tmp/proof.ndjson"
leanchecker-paranoid --from-export "$tmp/proof.ndjson"
lean4lean --import "$tmp/proof.ndjson"
cat > "$tmp/Bad.lean" <<'LEAN'
import Ring
open RingParity
example : Fits 17 base 12 16 := by simp [base,Fits]
LEAN
if lean "$tmp/Bad.lean" > "$tmp/rejected" 2>&1; then exit 1; fi
grep -Fx '⊢ False' "$tmp/rejected"
