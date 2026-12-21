#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
python3 replay.py
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' Solution.lean Blocks.lean; then exit 1; fi
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
cp Blocks.lean "$d/"
cp Solution.lean Challenge.lean.in lakefile.toml comparator.json lean-toolchain "$d/"
cd "$d"
mv Challenge.lean.in Challenge.lean
lean -DwarningAsError=true -o Solution.olean Solution.lean | tee audit
grep -Fx "'Unbounded.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]" audit
grep -Fx "'Unbounded.unbounded_period_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]" audit
LEAN_PATH=. leanchecker Solution
LEAN_PATH=. lean -DwarningAsError=true -o Blocks.olean Blocks.lean | tee blocks-audit
for decl in transfer multiples; do
  grep -Fx "'Unbounded.Blocks.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" blocks-audit
done
LEAN_PATH=. leanchecker Blocks
lake update
prefix=$(lean --print-prefix)
python3 - "$prefix" <<'PY'
import json, sys
from pathlib import Path
cfg = json.loads(Path("comparator.json").read_text())
cfg["external_kernels"] = {name: [sys.argv[1] + "/bin/" + binary]
                           for name, binary in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
Path("replay.json").write_text(json.dumps(cfg))
PY
lake comparator --config replay.json
