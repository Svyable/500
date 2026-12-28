#!/usr/bin/env bash
# Palomar package verification for Erdős 241, Green's upper bound.
# Adapted from novel/kleitman-e16-5/package/verify.sh and
# novel/golomb58/verify.sh (Svyable/500).
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F "version 4.36.0"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

# Static hygiene: solution path sorry-free; challenge carries exactly
# three comparator placeholders.
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b' Solution.lean; then exit 1; fi
test "$(grep -cE '\bsorry$' Challenge.lean)" = 3

lake build

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Axiom audit: every `#print axioms` row for the package target must be
# a subset of the standard three.
lake env lean -DwarningAsError=true -o "$tmp/Solution.olean" Solution.lean | tee "$tmp/audit"
python3 - "$tmp/audit" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
target = [r for r in rows if r[0] == "Erdos241.erdos_241.variants.upper_bound"]
assert target, "axiom row for the package theorem missing"
for name, row in rows:
    axioms = {x.strip() for x in row.split(",") if x.strip()}
    assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (name, row)
print("axiom audit: OK", target)
PY

# Independent kernel replay of the solution module. The olean checked
# is the one `lake build` produced in this package's own build dir,
# which `lake env` puts on LEAN_PATH. (Fix for the f52359f CI failure:
# the previous invocation, run while the proof was a path dependency
# on the parent project, died at this stage with "Erdos241Counting:
# configuration file not found: …/erdos241-counting-api/lakefile.toml".
# The proof is now vendored under `proof/`, so no path outside this
# package is consulted at any stage.)
lake env leanchecker Solution

# Comparator: challenge vs solution, with nanoda + con-ron kernels.
prefix=$(lean --print-prefix)
python3 - "$prefix" "$tmp/config.json" <<'PY'
import json, sys
from pathlib import Path
cfg = json.loads(Path("comparator-erdos241-green.json").read_text())
cfg.pop("enable_nanoda", None)
assert cfg["theorem_names"] == ["Erdos241.erdos_241.variants.upper_bound", "Erdos241.green_blocks", "Erdos241.weighted_green_blocks"], cfg
assert cfg["definition_names"] == ["Erdos241.f"], cfg
assert "external_kernels" not in cfg
cfg["external_kernels"] = {name: [sys.argv[1] + "/bin/" + binary]
                           for name, binary in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
Path(sys.argv[2]).write_text(json.dumps(cfg))
PY
# Sandboxed by default. On hosts where bubblewrap cannot run (some VMs
# without user-namespace proc mounts), set COMPARATOR_NO_SANDBOX=1 to run
# the identical checks without the sandbox wrapper.
if [ "${COMPARATOR_NO_SANDBOX:-0}" = 1 ]; then
  lake comparator --inadvisably-no-sandbox --config "$tmp/config.json"
else
  lake comparator --config "$tmp/config.json"
fi
echo "verify: OK"
