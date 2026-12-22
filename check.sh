#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' Solution.lean; then exit 1; fi
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
cp Solution.lean lake-manifest.json lakefile.toml comparator.json lean-toolchain "$d/"
cp Challenge.lean "$d/"
cd "$d"
lean -DwarningAsError=true -o Solution.olean Solution.lean
printf "import Solution\n#print axioms Eight.hexagon\n" > Audit.lean
LEAN_PATH=. lean Audit.lean | tee audit
grep -Fx "'Eight.hexagon' depends on axioms: [propext, Classical.choice, Quot.sound]" audit
LEAN_PATH=. leanchecker Solution
lake build Solution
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
