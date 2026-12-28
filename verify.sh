#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
export LEAN_NUM_THREADS=2
lake exe cache get $(awk '/^public import Mathlib/ {print $3}' Solution.lean)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
prefix=$(lean --print-prefix)
python3 - "$prefix" "$tmp/replay.json" <<'PY'
import json, sys
from pathlib import Path
cfg = json.loads(Path("comparator-golomb58.json").read_text())
cfg["external_kernels"] = {name: [sys.argv[1] + "/bin/" + binary]
                           for name, binary in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
Path(sys.argv[2]).write_text(json.dumps(cfg))
PY
lake comparator --config "$tmp/replay.json"
lake env lean -DwarningAsError=true -o Solution.olean Solution.lean | tee "$tmp/audit"
for decl in witness57_no_ten universal_golomb_ten_ge58 universal_packing_floor; do
  grep -Fx "'DisjointGolombRulersRefutation.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" leanchecker Solution'
