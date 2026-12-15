#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version | tee "$tmp/version"
grep -q 'version 4\.36\.0,' "$tmp/version"
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom\b' Density.lean Boundary.lean AllDimensions.lean ManyCosets.lean Omission.lean CosetArray.lean Compact.lean; then
  exit 1
fi
for mod in Density Boundary AllDimensions ManyCosets Omission CosetArray Compact; do
  lean -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" | tee -a "$tmp/audit"
done
python3 - "$tmp/audit" <<'PY'
import re
import sys
expected = {'completion', 'Plane.upper', 'Plane.lower', 'Plane.sharp', 'Plane.eleven',
            'Tower.upper', 'Tower.counterexample', 'Tower.exact_threshold',
            'Family.linear', 'Family.inject', 'Family.extend', 'Family.preserve',
            'Family.counter', 'Family.exact_profile', 'Family.few_omissions',
            'Family.equality_profile', 'Family.attained',
            'Compact.inject', 'Compact.selected', 'Compact.lower', 'Compact.upper',
            'Compact.sharp', 'Compact.eleven', 'Compact.thirty', 'Compact.witness'}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in open(sys.argv[1]):
    m = re.fullmatch(r"'TernaryDensity\.([^']+)' depends on axioms: \[(.*)\]\s*", line)
    if m is None or not set(m[2].split(', ')) <= allowed:
        raise SystemExit('Unexpected output: ' + line)
    expected.remove(m[1])
if expected:
    raise SystemExit('Missing audit: ' + str(expected))
print('Passed all 25 axiom checks.')
PY
for mod in Density Boundary AllDimensions ManyCosets Omission CosetArray Compact; do
  LEAN_NUM_THREADS=1 "$(lean --print-prefix)/bin/leanchecker" --verbose "$mod"
done
