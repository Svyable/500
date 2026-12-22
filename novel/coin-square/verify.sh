#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=.
for m in Bounds Layers; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
done
for n in stability packing coins remainder; do
  grep -hFx "'CoinSquare.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" Bounds.log Layers.log
done
sed 's/: r ≤ t\*t := by/: r < t*t := by/' Layers.lean > Negative.lean
trap 'rm -f Negative.lean' EXIT
if lean Negative.lean > negative.log 2>&1; then exit 1; fi
grep -F 'omega could not prove the goal' negative.log
python3 audit.py
