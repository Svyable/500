#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0'
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' Solution.lean Selector.lean Translates.lean; then exit 1; fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Solution.lean Selector.lean Translates.lean "$d/"
cd "$d"
export LEAN_PATH=.
for m in Solution Selector Translates; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
done
for t in period_selector six_selector; do
  grep -Fx "'Fixed.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Selector.log
done
grep -Fx "'Fixed.period_selector_translates' depends on axioms: [propext, Classical.choice, Quot.sound]" Translates.log
# Reverse the CRT correction. The new congruence must fail.
sed 's/a i + c\*M\*k\*(a i-b i)/a i + c*M*k*(b i-a i)/' Selector.lean > Broken.lean
if lean Broken.lean > bad.log 2>&1; then exit 1; fi
grep -m1 'omega could not prove' bad.log
