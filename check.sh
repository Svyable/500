#!/usr/bin/env bash
# Local replay of the CI job. Needs elan; downloads the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
! grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' $(git ls-files '*.lean' ':!:Challenge.lean')
lake exe cache get
lake build Challenge
lake --wfail build Solution
lake env lean Solution.lean
lake comparator --paranoid --config=comparator.json
