#!/usr/bin/env bash
# Palomar package verification for e(16,5) = 65116 (core Lean only).
# Adapted from novel/404-universality/palomar-selector/verify.sh.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F "version 4.36.0"
python3 gen_solution.py --check
python3 -O gen_solution.py --check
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
grep -Fx "'KleitmanE165Cert.e16_5' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/report"
LEAN_PATH="$tmp" leanchecker Solution
python3 - "$(lean --print-prefix)" "$tmp/config.json" <<'PY'
import json, sys
from pathlib import Path
cfg = json.loads(Path("comparator.json").read_text())
assert cfg["theorem_names"] == ["KleitmanE165Cert.e16_5"], cfg
assert cfg["definition_names"] == ["KleitmanE165Cert.Disj", "KleitmanE165Cert.No5"], cfg
assert "external_kernels" not in cfg
cfg["external_kernels"] = {name: [sys.argv[1] + "/bin/" + binary]
                           for name, binary in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
Path(sys.argv[2]).write_text(json.dumps(cfg))
PY
lake comparator --config "$tmp/config.json"
echo "verify: OK"
