#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b' *.lean; then exit 1; fi
lean --version
if [[ ${1:-} != --offline ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
export LEAN_PATH="$PWD:$LEAN_PATH"
ulimit -s 65536
export LEAN_NUM_THREADS=1
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
failed=0
for m in Triangle Charge Count Upper Budget Build Matrix Tail Boundary Solution Layers Pack Bipartite Envelope General Frontier Colors Ten; do
  echo "Checking $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee -a "$audit" || { failed=1; continue; }
  leanchecker --verbose "$m"
done
if (( failed )); then exit 1; fi
for name in zarankiewicz diagonal loss eight_by_eight residueTwo divisible beyond modularRamp six_by_six tenRows earlierSix packingLimit; do
  grep -Fx "'Atlas213.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done
python3 witness.py 8 28 1 --through 225
python3 witness.py 11 110 2 --through 1156
