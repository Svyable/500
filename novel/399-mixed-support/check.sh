#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ELAN="$(command -v elan || true)"
if [ -z "$ELAN" ]; then ELAN="$HOME/.elan/bin/elan"; fi
toolchain=leanprover/lean4:v4.36.0
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$ELAN" run "$toolchain" lean --version
for file in SingletonParity.lean SupportWitness.lean; do
  if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom\b' "$file"; then
    echo "forbidden proof escape" >&2; exit 1
  fi
  "$ELAN" run "$toolchain" lean -DwarningAsError=true -o "$tmp/${file%.lean}.olean" "$file" | tee -a "$tmp/axioms.txt"
done
python3 - "$tmp/axioms.txt" <<'PY'
import sys, re
allowed = {'propext','Classical.choice','Quot.sound'}
expected = {
'SingletonParity.p1_min','SingletonParity.p2_min','SingletonParity.cancel_doubles',
'SingletonParity.mixed_gap','SingletonParity.forty_gap','SingletonParity.project_parity',
'SingletonParity.small_even_counts','SingletonParity.p2_not_ten','SingletonParity.forty_gap_refined',
'SingletonParity.forty_actual_moments',
'SupportWitness.witness_distinct','SupportWitness.witness_sizes','SupportWitness.witness_weights',
'SupportWitness.witness_moments','SupportWitness.witness_thin'}
seen = set()
for line in open(sys.argv[1]):
    m = re.match(r"'Atlas399\.([^']+)' (.*)", line)
    if not m: continue
    name, report = m.groups()
    if name in seen or name not in expected:
        raise SystemExit('unexpected or duplicate audit: '+name)
    seen.add(name)
    if report.strip() == 'does not depend on any axioms': continue
    a = re.fullmatch(r'depends on axioms: \[(.*)\]\s*', report)
    if not a or not set(x.strip() for x in a.group(1).split(',')).issubset(allowed):
        raise SystemExit('bad axiom report: '+line)
if seen != expected:
    raise SystemExit('missing reports: '+str(expected-seen))
print('PASS: all fifteen endpoint axiom reports')
PY
echo "PASS: warnings fatal, no proof escapes, standard axioms"
