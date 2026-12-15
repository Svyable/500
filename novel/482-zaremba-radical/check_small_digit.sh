#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' SmallDigitTowers.lean SmallDigitAxioms.lean; then
  exit 1
fi
python3 check_small_digit.py
python3 -O check_small_digit.py
lake exe cache get Mathlib.Data.Nat.Squarefree Mathlib.Data.Nat.Factorization.Basic \
  Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.ENat.Lattice \
  Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Finset.Max Mathlib.Data.Nat.GCD.Basic \
  Mathlib.Data.ZMod.Basic
lake --wfail build SmallDigitTowers
lake env lean -DwarningAsError=true SmallDigitAxioms.lean | tee small_digit_axioms.log
python3 - <<'PY'
from pathlib import Path
import re
names = [line.split()[-1] for line in Path("SmallDigitAxioms.lean").read_text().splitlines() if line.startswith("#print axioms ")]
reports = {}
for line in Path("small_digit_axioms.log").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if m:
        reports[m[1]] = {x.strip() for x in m[2].split(",") if x.strip()}
    m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
    if m:
        reports[m[1]] = set()
allowed = {"propext","Classical.choice","Quot.sound"}
if len(names) != 34 or set(names) != set(reports) or any(not r <= allowed for r in reports.values()):
    raise SystemExit("incomplete or nonstandard dependency audit: "+str(reports))
print("PASS: 34 exact declarations, standard axioms only")
PY
lake env leanchecker --verbose SmallDigitTowers
echo "PASS: exact kernel replay"
