#!/usr/bin/env bash
# Local replay of the CI job. Needs elan; downloads the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' $(git ls-files '*.lean' ':!:Challenge.lean'); then exit 1; fi
lake exe cache get
lake build Challenge
for m in Bridge E13 E14 E17Defs E17Valid0 E17Valid1 E17Valid2 E17Valid3 E17Coeff0 E17Coeff1 E17Coeff2 E17Coeff3 E17Count0 E17Count1 E17Count2 E17Count3 E17Count4 E17Count5 E17Count6 E17Count7 E17Count8 E17Count9 E17Count10 E17Count11 E17Count12 E17Count13 E17Count14 E17Count15 E17Count E17Rhs E17Main Solution; do
  lake build "$m" 2>&1 | tee "build-$m.log"
  if grep -E 'warning|error' "build-$m.log" | grep -v 'designed for use with the module system'; then exit 1; fi
done
lake env lean -DwarningAsError=true Solution.lean
lake comparator --paranoid --config=comparator-e13-e14.json
lake comparator --paranoid --config=comparator.json
