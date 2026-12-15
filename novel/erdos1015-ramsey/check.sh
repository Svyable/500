#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply the pinned mathlib checkout}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git diff --exit-code
git diff --cached --exit-code
unset LEAN_PATH
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
lean --version | grep -F 'version 4.36.0,'
modules=(Ramsey Upper Variants Blocks Sharp Repack Book Flexible AnyCross Gap Onset Clones Packing Threshold Adaptive Compare Moon StrongGap FourGap Diagonal Swap Common Exchange Link Routed Batch Return Sixteen RamseyScale ScaleCompare Growth)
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
Erdos1015.ramsey
Erdos1015.ramsey_le
Erdos1015.lower
Erdos1015.crosses
Erdos1015.pack_one_block
Erdos1015.pack_with_reserve
Erdos1015.erdos_1015_of_le
Erdos1015.erdos_1015
Erdos1015.ramsey_count
Erdos1015.ramsey_exponential
Erdos1015.exponential
Erdos1015.greedy
Erdos1015.erdos_1015.variants.linear
Erdos1015.erdos_1015.variants.root
Erdos1015.erdos_1015.variants.upper
Erdos1015.pack_blocks
Erdos1015.erdos_1015_blocks
Erdos1015.erdos_1015_exp
Erdos1015.crosses_sharp
Erdos1015.red_greedy
Erdos1015.repack
Erdos1015.book_packed
Erdos1015.rich_cross
Erdos1015.any_cross_ramsey
Erdos1015.any_cross
Erdos1015.ramsey_gap
Erdos1015.onset_spec
Erdos1015.onset_lower
Erdos1015.onset_exponential_lower
Erdos1015.choose_weight
Erdos1015.power_slack
Erdos1015.clone_bound
Erdos1015.onset_twins
Erdos1015.flexible_of_book
Erdos1015.flexible_exists
Erdos1015.pack_books
Erdos1015.erdos_1015_books
Erdos1015.books_cost_le
Erdos1015.erdos_1015_single_exp
Erdos1015.onset_upper
Erdos1015.onset_sandwich
Erdos1015.onset_exponential
Erdos1015.erdos_1015_via_books
Erdos1015.flexible_of_pages
Erdos1015.pack_flexible
Erdos1015.adaptive_reserve
Erdos1015.ramsey_gap_le
Erdos1015.adaptive_cost_le
Erdos1015.erdos_1015_adaptive
Erdos1015.erdos_1015_sixteen
Erdos1015.onset_sixteen
FCReference.Erdos1015.erdos_1015
FCReference.Erdos1015.erdos_1015.variants.linear
FCReference.Erdos1015.erdos_1015.variants.root
FCReference.Erdos1015.erdos_1015.variants.upper
FCReference.Erdos1015.single_exp
FCReference.Erdos1015.quantitative_onset
Erdos1015.ramsey_three_two
Erdos1015.ramsey_three_three
Erdos1015.moon_eight
Erdos1015.moon_formula
Erdos1015.before_ramsey
Erdos1015.triangle_all
Erdos1015.onset_three
Erdos1015.ramsey_strong_gap
Erdos1015.ramsey_four_four_lower
Erdos1015.ramsey_four_three_upper
Erdos1015.ramsey_four_gap
Erdos1015.first_tile
Erdos1015.onset_four
Erdos1015.onset_past_diagonal
Erdos1015.onset_eq_diagonal_iff
Erdos1015.second_failure
FCReference.Erdos1015.diagonal_iff
FCReference.Erdos1015.triangle_value
Erdos1015.Tiles.empty
Erdos1015.Tiles.single
Erdos1015.Tiles.union
Erdos1015.common_refined
Erdos1015.common
Erdos1015.linked_of_swaps
Erdos1015.free_triple
Erdos1015.linked_exists
Erdos1015.route_spares
Erdos1015.routed_gadget
Erdos1015.batch
Erdos1015.flexible_of_exchanges
Erdos1015.flexible_of_linked
Erdos1015.exchange_reserve
Erdos1015.pack_exchanges
Erdos1015.erdos_1015_exchanges
Erdos1015.exchange_cost_le
Erdos1015.erdos_1015_base16
Erdos1015.onset_base16
FCReference.Erdos1015.base16
Erdos1015.closed_density
Erdos1015.dense_of_free
Erdos1015.star
Erdos1015.prune
Erdos1015.linked_linear
Erdos1015.link_sides
Erdos1015.matrix_row
Erdos1015.matrix_rows
Erdos1015.matrix_gadget
Erdos1015.slots
Erdos1015.chain
Erdos1015.cross_pack
Erdos1015.pack_one_reserve
Erdos1015.pack_ramsey_scale
Erdos1015.erdos_1015_ramsey_scale
Erdos1015.onset_ramsey_scale
Erdos1015.onset_base_four
FCReference.Erdos1015.ramsey_scale
Erdos1015.packingFactor_le_eighth
Erdos1015.onset_log_gap
Erdos1015.onset_root_ratio
Erdos1015.onset_log_limit_iff
Erdos1015.onset_root_limit_iff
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
print('All 118 axiom checks passed')
AUDIT
for module in "${modules[@]}"; do
  LEAN_NUM_THREADS=1 "$(lean --print-prefix)/bin/leanchecker" --verbose "$module"
done
