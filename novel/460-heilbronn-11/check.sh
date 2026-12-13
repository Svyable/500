#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
lean -DwarningAsError=true Goldberg.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib/Data/Real/Basic.lean Mathlib/Tactic/LinearCombination.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/NormNum.lean Mathlib/Tactic/Ring.lean
lake env lean -DwarningAsError=true Rigidity.lean
