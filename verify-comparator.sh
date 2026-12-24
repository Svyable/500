#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0'
lake exe cache get
lake build Solution
lake env lean -DwarningAsError=true Solution.lean | tee solution-axioms.log
lake env leanchecker --verbose Solution
for decl in ExponentThreshold.dichotomy ExponentThreshold.uniform_downward_linear; do
  grep -F "'$decl' depends on axioms:" solution-axioms.log | grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
lake comparator --config comparator-erdos16-linear.json | tee comparator-positive.log
backup="$(mktemp)"
cp Challenge.lean "$backup"
trap 'cp "$backup" Challenge.lean; rm -f "$backup"' EXIT
python3 - <<'PY'
from pathlib import Path
p = Path("Challenge.lean")
s = p.read_text()
old = "approximable A ↔ sparse A := by"
new = "approximable A ↔ ¬ sparse A := by"
if s.count(old) != 1:
    raise RuntimeError("negative-control target must occur exactly once")
p.write_text(s.replace(old, new))
PY
if lake comparator --config comparator-erdos16-linear.json >comparator-negative.log 2>&1; then
  cat comparator-negative.log
  echo 'ERROR: Comparator accepted a deliberately false dichotomy.'
  exit 1
fi
cat comparator-negative.log
# The failure must concern the mutated theorem, not setup or infrastructure.
grep -F "Challenge and solution theorem statement do not match: 'ExponentThreshold.dichotomy'" comparator-negative.log
echo 'NEGATIVE CONTROL REJECTED'
cp "$backup" Challenge.lean
lake comparator --config comparator-erdos16-linear.json | tee comparator-restored.log
echo 'EXACT DICHOTOMY AND LINEAR TRANSITION COMPARATOR PASS'
