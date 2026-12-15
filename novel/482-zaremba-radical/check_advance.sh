#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check_small_digit.sh
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' SmallDigitAdvance.lean AdvanceAxioms.lean; then
  exit 1
fi
python3 check_advance.py
python3 -O check_advance.py
lake --wfail build SmallDigitAdvance
lake env lean -DwarningAsError=true AdvanceAxioms.lean | tee advance_axioms.log
python3 - <<'PY'
from pathlib import Path
import re
names = [line.split()[-1] for line in Path("AdvanceAxioms.lean").read_text().splitlines() if line.startswith("#print axioms ")]
reports = {}
for line in Path("advance_axioms.log").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if m: reports[m[1]] = {x.strip() for x in m[2].split(",") if x.strip()}
    m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
    if m: reports[m[1]] = set()
allowed = {"propext","Classical.choice","Quot.sound"}
if len(names) != 17 or len(set(names)) != len(names) or set(names) != set(reports) or any(not r <= allowed for r in reports.values()):
    raise SystemExit("invalid axiom audit: "+str(reports))
print("PASS: 17 new exact declarations, standard axioms only")
PY
lake env leanchecker --verbose SmallDigitAdvance
echo "PASS: advance kernel replay"
