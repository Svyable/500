#!/usr/bin/env bash
# Local replay of the CI job. Needs elan; downloads the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' $(git ls-files '*.lean' ':!:Challenge.lean'); then exit 1; fi
lake exe cache get
lake build Challenge
lake build Solution 2>&1 | tee build-Solution.log
# The only allowed warning is Lake's advice that these files do not use the module system.
if grep -E 'warning|error' build-Solution.log | grep -v 'designed for use with the module system'; then exit 1; fi
lake env lean -DwarningAsError=true Solution.lean
lake comparator --paranoid --config=comparator.json
