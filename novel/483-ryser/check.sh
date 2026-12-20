#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b' Ryser.lean Audit.lean; then exit 1; fi
export LEAN_PATH="$work"
lean -DwarningAsError=true -o "$work/Ryser.olean" Ryser.lean
leanchecker --verbose Ryser
lean -DwarningAsError=true Audit.lean | tee "$work/log"
for n in odd_diagonal odd_reordered exhaustive exact_seven parity_false seven_witness; do
  grep -Fxq "'Ryser.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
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
