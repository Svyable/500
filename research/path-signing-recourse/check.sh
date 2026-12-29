#!/usr/bin/env bash
set -euo pipefail
if [[ "${1:-}" != local ]]; then
  lake update
  lake exe cache get Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.Ring.Abs Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
lean --run Replay.lean Phase | tee replay.log
grep -Ex 'Phase replayed [1-9][0-9]*' replay.log
python3 controls.py
"$(lean --print-prefix)/bin/leanexport" Phase -- Phase.phase Phase.critical Phase.exactCriterion Phase.switchCost Phase.upper Phase.lower >phase.ndjson
python3 - <<'PY'
from pathlib import Path
raw = Path('phase.ndjson').read_text()
for name in "phase critical exactCriterion switchCost upper lower".split():
    if '"'+name+'"' not in raw:
        raise SystemExit("export missing " + name)
PY
sha256sum phase.ndjson
"$(lean --print-prefix)/bin/nanoda_bin" nano.json
