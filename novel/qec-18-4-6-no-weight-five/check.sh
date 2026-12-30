#!/usr/bin/env bash
# Warning-fatal replay of "no weight-5 stabilizer in an [[18,4,6]] code", zero
# admissions, axiom audit, and an independent kernel replay with leanchecker.
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD || true
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' NoWeightFive.lean; then exit 1; fi
if [[ "${1:-}" != "--prepared" ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  lake exe cache get
  lake build QWE.LP.Certificate QWE.Enumerator.MacWilliams QWE.Enumerator.Shadow QWE.Enumerator.Bridge
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
# One thread keeps the kernel checks of the 301 subtrees sequential (peak about 6 GB).
lean -j1 -DwarningAsError=true -o "$build/NoWeightFive.olean" NoWeightFive.lean | tee "$build/log"
grep -Fxq "'Quantum18_4_6.no_weight_five' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/log"
checker="$(lean --print-prefix)/bin/leanchecker"
cp lean-toolchain "$build/"
(cd "$build" && "$checker" -v NoWeightFive)
echo 'Axiom report and leanchecker module replay passed.'
