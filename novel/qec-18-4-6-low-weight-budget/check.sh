#!/usr/bin/env bash
# Warning-fatal replay of the [[18,4,6]] low-weight budget, zero admissions,
# axiom audit, and an independent kernel replay with leanchecker.
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD || true
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' LowWeightBudget.lean; then exit 1; fi
if [[ "${1:-}" != "--prepared" ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  lake exe cache get
  lake build QWE.Enumerator.MacWilliams QWE.Enumerator.Shadow QWE.Enumerator.Bridge
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o "$build/LowWeightBudget.olean" LowWeightBudget.lean | tee "$build/log"
grep -Fxq "'Quantum18_4_6.low_weight_budget' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/log"
checker="$(lean --print-prefix)/bin/leanchecker"
cp lean-toolchain "$build/"
(cd "$build" && "$checker" -v LowWeightBudget)
echo 'Axiom report and leanchecker module replay passed.'
