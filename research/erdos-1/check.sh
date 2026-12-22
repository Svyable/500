set -euo pipefail
export LEAN_NUM_THREADS=1
lean -DwarningAsError=true -s 65536 -o Extremal.olean Extremal.lean | tee audit.log
for name in classifyFive classifySix leastFive leastSix nineUpper; do
  grep -Fx "'DistinctSums.$name' depends on axioms: [propext, Quot.sound]" audit.log
done
LEAN_PATH=. leanchecker -v Extremal
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Drop.lean" <<'LEAN'
import Extremal
open DistinctSums
example : candidates 13 5 = [[6,9,11,12,13]] := by rw [five]; decide
LEAN
if LEAN_PATH=. lean "$tmp/Drop.lean" > "$tmp/out" 2>&1; then
  echo "Missing extremizer was accepted"
  exit 1
fi
cat "$tmp/out"
grep -Fx "is false" "$tmp/out"
