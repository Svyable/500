#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check_advance.sh
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' SmallDigitGaps.lean GapAxioms.lean; then
  exit 1
fi
python3 check_gaps.py
python3 -O check_gaps.py
lake --wfail build SmallDigitGaps
lake env lean -DwarningAsError=true GapAxioms.lean | tee gap_axioms.log
python3 - <<'PY'
from pathlib import Path
import re
names = [line.split()[-1] for line in Path("GapAxioms.lean").read_text().splitlines() if line.startswith("#print axioms ")]
reports = {}
for line in Path("gap_axioms.log").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if m: reports[m[1]] = {x.strip() for x in m[2].split(",") if x.strip()}
    m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
    if m: reports[m[1]] = set()
allowed = {"propext","Classical.choice","Quot.sound"}
if len(names) != 14 or len(set(names)) != len(names) or set(names) != set(reports) or any(not r <= allowed for r in reports.values()):
    raise SystemExit("invalid dependency audit: "+str(reports))
print("PASS: 14 new exact declarations, standard axioms only")
PY
lake env leanchecker --verbose SmallDigitGaps
echo "PASS: gaps kernel replay"
