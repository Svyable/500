#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b' Ryser.lean Exchange.lean Small.lean Neutral.lean Borrow.lean Five.lean Seven.lean Detour.lean Basin.lean Persistence.lean Bridge.lean Nine.lean Overlap.lean Excursion.lean Boundary.lean Completion.lean Rotation.lean Shared.lean Switch.lean Tight.lean Parity.lean Seventeen.lean TwentyOneCore.lean TwentyOne.lean Audit.lean; then exit 1; fi
export LEAN_PATH="$work"
for module in Ryser Exchange Neutral Small Borrow Five Seven Detour Basin Persistence Bridge Nine Overlap Excursion Boundary Completion Rotation Shared Switch Tight Parity TwentyOneCore Seventeen; do
  lean -j2 -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
  leanchecker --verbose "$module"
done
python3 check21.py
lean -j4 -DwarningAsError=true -o "$work/TwentyOne.olean" TwentyOne.lean | tee "$work/log21"
leanchecker --verbose TwentyOne
grep -Fxq "'Ryser.Exchange.exact_eight21' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log21"
lean -DwarningAsError=true Audit.lean | tee "$work/log"
for n in odd_diagonal odd_reordered exhaustive exact_seven parity_false seven_witness; do
  grep -Fxq "'Ryser.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
for n in swap_parity Route.trim exact_six17 Route.append six_forced rotation tight_rotation shared_three shared_four Slide.lift switch_only first_switch same_orders sparse_failure through_seven forced_cross internal_seven floor_lock global_minimum halo anchor protected_overlap retarget Descent.repair Locked.no_descent basin_criterion unlocked_seven small_descent pocket_basin nine_obstruction nine_escape nine_repair exact_three guarded persistence regenerate relay spare_install spare_seven singleton_barrier triple_seven minimum_distance sharp_block plateau stall_repair six_bridge seven_bridge detour radius_five radius_six Repair.path sharp_five latin_five through_five overlap_repair covered_repair hard_cover seven_cover hard_repair seven_repair two_states two_insufficient last_swap trapped neutral mobile_trap five_trap escape smaller four_required four_suffice unavoidable no_bipartite_order small_converse; do
  grep -Fxq "'Ryser.Exchange.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
sed 's/moved q = 4/moved q = 3/' Audit.lean > "$work/Short.lean"
if lean "$work/Short.lean" > "$work/short-error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/short-error"
python3 replay.py
sed 's/ts.length = 28/ts.length = 27/' Audit.lean > "$work/Wrong.lean"
if lean "$work/Wrong.lean" > "$work/error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/error"
python3 - <<'PY'
from itertools import permutations
from pathlib import Path
import re

rows = [tuple(map(int, r.split(','))) for r in
        re.findall(r'#v\[([0-6](?:,[0-6]){6})\]', Path('Ryser.lean').read_text().split('def order7')[0])]
idx = range(7)
assert len(rows) == 7
assert all(sorted(r) == list(idx) for r in [*rows, *zip(*rows)])
hits = [p for p in permutations(idx) if len({rows[i][p[i]] for i in idx}) == 7]
assert len(hits) == 28 and (0,3,2,6,1,4,5) in hits
print('28 transversals among 5040 permutations. Incorrect count rejected.')
PY
sed 's/example : Repair five id 3/example : Repair five id 2/' Audit.lean > "$work/Budget.lean"
if lean "$work/Budget.lean" > "$work/budget-error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/budget-error"
g++ -std=c++17 -Wall -Wextra -Werror -O3 check7.cpp -o "$work/check7"
"$work/check7"
sed 's/moves.length ≤ 8/moves.length ≤ 7/' Audit.lean > "$work/BridgeBudget.lean"
if lean "$work/BridgeBudget.lean" > "$work/bridge-error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/bridge-error"
sed 's/example : Repair nine id 3/example : Repair nine id 2/' Audit.lean > "$work/TooShort.lean"
if lean "$work/TooShort.lean" > "$work/short-nine" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/short-nine"
sed 's/(near : (diff p t).length ≤ 7)/(near : (diff p t).length ≤ 8)/' Audit.lean > "$work/Wider.lean"
if lean "$work/Wider.lean" > "$work/wider-error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/wider-error"
sed 's/(small : n ≤ 7) : Route L t p 4/(small : n ≤ 8) : Route L t p 4/' Audit.lean > "$work/RotationLimit.lean"
if lean "$work/RotationLimit.lean" > "$work/limit-error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/limit-error"
sed 's/Route distant goal17 id 6 ∧/Route distant goal17 id 5 ∧/' Audit.lean > "$work/FiveMoves.lean"
if lean "$work/FiveMoves.lean" > "$work/five-error" 2>&1; then exit 1; fi
grep -i 'type mismatch' "$work/five-error"
