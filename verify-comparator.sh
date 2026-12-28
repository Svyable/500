#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
lake exe cache get
lake build Solution
for file in Gadget Bridge VariableCore VariableWidth Solution; do
  lake env lean -DwarningAsError=true "$file.lean" | tee "$file.log"
  lake env leanchecker --verbose "$file"
done
grep -F "'Erdos539.upper_76478_explicit' depends on axioms:" Solution.log | grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
prefix="$(lean --print-prefix)"
kernels="$(mktemp)"
python3 - "$kernels" "$prefix" <<'PY'
import json,sys
cfg=json.load(open("comparator-erdos539-variable-77.json"))
cfg["external_kernels"]={"nanoda":[sys.argv[2]+"/bin/nanoda_bin"],"con-ron":[sys.argv[2]+"/bin/con-ron","--jobs=2"]}
json.dump(cfg,open(sys.argv[1],"w"))
PY
lake comparator --config "$kernels" | tee comparator-kernels.log
grep -F "nanoda kernel accepts the solution" comparator-kernels.log
grep -F "con-ron kernel accepts the solution" comparator-kernels.log
rm -f "$kernels"
lake comparator --config comparator-erdos539-variable-77.json | tee comparator-positive.log
backup="$(mktemp)"
cp Challenge.lean "$backup"
trap 'cp "$backup" Challenge.lean; rm -f "$backup"' EXIT
python3 - <<'PY'
from pathlib import Path
p=Path("Challenge.lean")
s=p.read_text()
old="(76478/100000:ℝ)"
new="(76/100:ℝ)"
if s.count(old)!=1: raise SystemExit("mutation target mismatch")
p.write_text(s.replace(old,new))
PY
if lake comparator --config comparator-erdos539-variable-77.json > comparator-negative.log 2>&1; then
  cat comparator-negative.log
  echo 'ERROR: comparator accepted altered statement'
  exit 1
fi
cat comparator-negative.log
grep -F "Challenge and solution theorem statement do not match: 'Erdos539.upper_76478_explicit'" comparator-negative.log
cp "$backup" Challenge.lean
lake comparator --config comparator-erdos539-variable-77.json | tee comparator-restored.log
echo 'EXACT CUTOFF COMPARATOR AND MUTATION PASS'
