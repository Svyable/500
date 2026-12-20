#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply the pinned mathlib checkout}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git diff --exit-code
git diff --cached --exit-code
unset LEAN_PATH
python3 "$src/replay.py"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
lean --version | grep -F 'version 4.36.0,'
modules=(Dilation Digits Profile Branches Periods Reverse Generator Cofactor Capacity Universal Attainment Spectrum Anchor Mixed UniversalPatterns Grid)
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' "$src"/*.lean; then
  exit 1
fi
for module in "${modules[@]}"; do
  echo "Building $module"
  lean --root="$src" -DwarningAsError=true -o "$work/$module.olean" "$src/$module.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'AUDIT'
import re, sys
from pathlib import Path
expected=set("""
Atlas426.Newman.Dilation.prime_step
Atlas426.Newman.tiles_dilate
Atlas426.Newman.disjoint_mul
Atlas426.Newman.tiles_decimate
Atlas426.Newman.standard_tile
Atlas426.Newman.digit_set
Atlas426.Newman.readAt_bijective
Atlas426.Newman.levels_lower
Atlas426.Newman.tiles_zerosAt
Atlas426.Newman.branch_at
Atlas426.Newman.common_lower
Atlas426.Newman.standard_avoid
Atlas426.Newman.standard_period_iff
Atlas426.Newman.lt_of_period
Atlas426.Newman.avoid_of_period
Atlas426.Newman.period_generator
Atlas426.Newman.choose_stride
Atlas426.Newman.common_stride
Atlas426.Newman.capacity
Atlas426.Newman.newman_iff
Atlas426.Newman.same_levels
Atlas426.Newman.family_iff
Atlas426.Newman.anchor_iff
Atlas426.Newman.single_test
Atlas426.Newman.universal_period
Atlas426.Newman.period_iff_slices
Atlas426.Newman.attain_family_period
Atlas426.Newman.attain_period
Atlas426.Newman.avoiding_stride
Atlas426.Newman.top_divisor
Atlas426.Newman.has_fundamental
Atlas426.Newman.family_spectrum
Atlas426.Newman.simultaneous_period_iff
Atlas426.Newman.shared_card
Atlas426.Newman.exact_spectrum
Atlas426.Newman.anchor_period_iff
Atlas426.Newman.Mixed.failure
Atlas426.Newman.Mixed.classification
Atlas426.Newman.Mixed.spectrum
Atlas426.Newman.Mixed.universality
Atlas426.Newman.Mixed.minimal_obstruction
Atlas426.Newman.Mixed.prime_test
Atlas426.Newman.Mixed.helly
Atlas426.Newman.Mixed.helly_sharp
Atlas426.Newman.Mixed.realize_groups
Atlas426.Newman.Mixed.facet_capacity
Atlas426.Newman.Grid.deletion
Atlas426.Newman.Grid.least
Atlas426.Newman.Grid.failure
Atlas426.Newman.Grid.counterexample
Atlas426.Newman.Grid.classify
SixTiles.obstruction
""".split())
allowed={'propext','Classical.choice','Quot.sound'}
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    if not m or m[1] not in expected:
        raise SystemExit('Unexpected report ' + line)
    expected.remove(m[1])
    if {a.strip() for a in (m[2] or '').split(',') if a.strip()} - allowed:
        raise SystemExit('Unexpected axiom ' + line)
if expected:
    raise SystemExit('Missing reports ' + str(expected))
print('All 52 axiom checks passed')
AUDIT
for module in "${modules[@]}"; do
  LEAN_NUM_THREADS=1 "$(lean --print-prefix)/bin/leanchecker" --verbose "$module"
done
