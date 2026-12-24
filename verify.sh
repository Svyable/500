#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F "version 4.36.0"
for file in Solution.lean Challenge.lean; do
  test "$(head -n1 "$file")" = module
  test "$(wc -l < "$file")" -le 10000
done
test "$(wc -l < Challenge.lean)" -le 1000
test "$(wc -c < Challenge.lean)" -le 102400
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' Solution.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true -o "$tmp/Solution.olean" Solution.lean | tee "$tmp/report"
for t in period_selector six_selector period_selector_translates; do
  grep -Fx "'Fixed.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/report"
done
LEAN_PATH="$tmp" leanchecker Solution
python3 - "$(lean --print-prefix)" "$tmp/config.json" <<'PY'
import json, sys
from pathlib import Path
cfg = json.loads(Path("comparator-period-selector.json").read_text())
assert cfg["theorem_names"] == ["Fixed.period_selector", "Fixed.six_selector", "Fixed.period_selector_translates"]
assert "external_kernels" not in cfg
cfg["external_kernels"] = {name: [sys.argv[1] + "/bin/" + binary]
                           for name, binary in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
Path(sys.argv[2]).write_text(json.dumps(cfg))
PY
lake comparator --config "$tmp/config.json"
