#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0'
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' Solution.lean Switch.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Solution.lean Switch.lean lean-toolchain "$tmp/"
cd "$tmp"
export LEAN_PATH=.
for m in Solution Switch; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
done
for name in allComplexes universalFamily; do
  grep -Fx "'Fixed.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Switch.log
done
# Drop the unit in the cancellation of an active factor.
sed 's/(1-a i)/(-a i)/g' Switch.lean > Broken.lean
if lean Broken.lean > failure 2>&1; then exit 1; fi
grep -F 'omega could not prove the goal' failure
