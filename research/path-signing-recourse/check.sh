#!/usr/bin/env bash
set -euo pipefail
if [[ "${1:-}" != local ]]; then
  lake update
  echo MANIFESTSTART
  cat lake-manifest.json
  echo MANIFESTEND
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.Ring.Abs Mathlib.Algebra.BigOperators.Group.Finset.Basic
  export LEAN_PATH=".:$(lake env printenv LEAN_PATH)"
fi
lean --version
sha256sum Phase.lean
if grep -En '\b(sorry|admit|unsafe|native_decide|axiom)\b' Phase.lean; then exit 1; fi
lean -DwarningAsError=true -o Phase.olean Phase.lean | tee audit.log
python3 - <<'PY'
from pathlib import Path
names = "exactCriterion phase critical switchCost upper lower".split()
expected = [f"'Phase.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if Path("audit.log").read_text().splitlines() != expected:
    raise SystemExit("unexpected audit")
PY
if grep -En '\b(sorry|admit|unsafe|native_decide|axiom)\b' Sharp.lean; then exit 1; fi
sha256sum Sharp.lean
lean -DwarningAsError=true -o Sharp.olean Sharp.lean | tee sharp.log
grep -Fx "'Phase.sharpPi' depends on axioms: [propext, Classical.choice, Quot.sound]" sharp.log
lean --run Replay.lean Phase Sharp
python3 controls.py
"$(lean --print-prefix)/bin/leanexport" Sharp -- Phase.sharpPi >phase.ndjson
grep -q '"sharpPi"' phase.ndjson
sha256sum phase.ndjson
"$(lean --print-prefix)/bin/nanoda_bin" nano.json
echo 'NanoDa accepted Phase.sharpPi'
