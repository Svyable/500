#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ELAN="$(command -v elan || true)"
if [ -z "$ELAN" ]; then ELAN="$HOME/.elan/bin/elan"; fi
toolchain=leanprover/lean4:v4.36.0
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$ELAN" run "$toolchain" lean --version
if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom\b' AffinePair.lean; then
  echo "forbidden proof escape" >&2
  exit 1
fi
"$ELAN" run "$toolchain" lean -DwarningAsError=true -o "$tmp/AffinePair.olean" AffinePair.lean | tee "$tmp/axioms.txt"
python3 - "$tmp/axioms.txt" <<'PY'
import sys, re
allowed = {'propext','Classical.choice','Quot.sound'}
expected = {'two_rows_small','local_exact','four_coordinate_iff','raw_four_coordinate_iff','sharp_all','sharp_no_three','sharp_four','sharp_distinct','sharp_code','paired_iff'}
seen = set()
for line in open(sys.argv[1]):
    m = re.match(r"'Atlas399\.AffinePair\.([^']+)' (.*)", line)
    if not m:
        continue
    name, report = m.groups()
    if name in seen or name not in expected:
        raise SystemExit('unexpected or duplicate audit: '+name)
    seen.add(name)
    if report.strip() == 'does not depend on any axioms':
        continue
    a = re.fullmatch(r'depends on axioms: \[(.*)\]\s*', report)
    if not a or not set(x.strip() for x in a.group(1).split(',')).issubset(allowed):
        raise SystemExit('bad axiom report: '+line)
if seen != expected:
    raise SystemExit('missing reports: '+str(expected-seen))
print('PASS: all ten endpoint axiom reports')
PY
echo "PASS: warnings fatal, zero proof escapes, standard axioms"
