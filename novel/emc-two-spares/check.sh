#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' Spares.lean Rainbow.lean Partition.lean Far.lean Middle.lean Overlap.lean; then exit 1; fi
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
lean -j2 -DwarningAsError=true -o "$build/Rainbow.olean" Rainbow.lean | tee "$build/rainbow"
for name in lower stability binary_variation exact_deletions attain minority rounding forced_partial forced matching_repair model_sharp tight_column; do
  grep -Fxq "'Rainbow.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/rainbow"
done
for module in Partition Far Middle Overlap; do
  lean -j2 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" | tee "$build/$module.log"
  case "$module" in
    Partition) names="partition_bound rigid diagonal maximum strict_above" ;;
    Far) names="gap sharp large_range maximum" ;;
    Overlap) names="incidence cliqueCharge cliquePressure blindSpot simultaneous pressure amplify step escapes_25 escapes_33 escapes_51 rigidity sharp_25 sharp_33 sharp_51" ;;
    Middle) names="shrink escape separation" ;;
  esac
  for name in $names; do
    grep -Fxq "'${module}EMC.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/$module.log"
  done
done
checker="$(lean --print-prefix)/bin/leanchecker"
export PATH="$(dirname "$checker"):$PATH"
cp lean-toolchain "$build/"
for module in Spares Rainbow Partition Far Middle Overlap; do
  (cd "$build" && "$checker" -v "$module")
done
echo 'Fifty-three axiom reports and six module replays passed.'
