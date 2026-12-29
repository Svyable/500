#!/usr/bin/env bash
set -euo pipefail
git rev-parse HEAD
lean --version
sha256sum Phase.lean Sharp.lean PathChallenge.lean
if grep -En '\b(sorry|admit|unsafe|native_decide|axiom)\b' Phase.lean Sharp.lean PathChallenge.lean; then exit 1; fi
lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.Ring.Abs Mathlib.Algebra.BigOperators.Group.Finset.Basic
lake build Sharp PathChallenge
for m in Phase Sharp PathChallenge; do
  lake env lean -DwarningAsError=true "$m.lean" | tee "$m.log"
  lake env leanchecker --verbose "$m"
done
grep -Fx "'Phase.sharpPi' depends on axioms: [propext, Classical.choice, Quot.sound]" Sharp.log
python3 controls.py
prefix="$(lean --print-prefix)"
lake env "$prefix/bin/leanexport" Sharp -- Phase.sharpPi >phase.ndjson
grep -q '"sharpPi"' phase.ndjson
sha256sum phase.ndjson
"$prefix/bin/nanoda_bin" nano.json
echo 'NanoDa accepted Phase.sharpPi'
lake comparator --config comparator.json 2>&1 | tee positive.log
ref="$(mktemp)"
cp PathChallenge.lean "$ref"
trap 'cp "$ref" PathChallenge.lean; rm -f "$ref"' EXIT
python3 - <<'PY'
from pathlib import Path
p=Path("PathChallenge.lean")
s=p.read_text()
if s.count('√ε) - 11 <') != 2:
    raise SystemExit("unexpected count")
# A weaker lower bound also has a valid proof. Matching must still reject it.
p.write_text(s.replace("√ε) - 11 <", "√ε) - 12 <").replace("2*r) - 11 <", "2*r) - 12 <").replace("linarith only [b]\n  · apply (lt_div", "linarith only [b,hr]\n  · apply (lt_div"))
PY
if lake comparator --config comparator.json >negative.log 2>&1; then
  echo 'Unexpected acceptance of a changed claim'
  exit 1
fi
cat negative.log
grep -F "Challenge and solution theorem statement do not match: 'Phase.sharpPi'" negative.log
cp "$ref" PathChallenge.lean
lake comparator --config comparator.json
echo "Restored reference accepted"
