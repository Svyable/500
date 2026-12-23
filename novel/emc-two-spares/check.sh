#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' Spares.lean; then exit 1; fi
if [[ "${1:-}" != "--prepared" ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  lake exe cache get $(awk '/^import / {print $2}' Spares.lean)
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o "$build/Spares.olean" Spares.lean | tee "$build/log"
for name in quadratic_obstruction rank_eight_packing pair_capacity packing pair_pressure obstruction rank_eight recovery blocked_lower small_cover excess two_spares intersecting_bound sharp; do
  grep -Fxq "'TwoSpares.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/log"
done
checker="$(lean --print-prefix)/bin/leanchecker"
export PATH="$(dirname "$checker"):$PATH"
cp lean-toolchain "$build/"
(cd "$build" && "$checker" -v Spares)
echo 'Fourteen axiom reports and module replay passed.'
