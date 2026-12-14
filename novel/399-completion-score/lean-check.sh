#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
export LEAN_NUM_THREADS=2
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' -- *.lean; then
  exit 1
fi
lake exe cache get Mathlib.Data.Fintype.Perm Mathlib.Data.Finset.Image Mathlib.Data.Finset.Card Mathlib.Data.Finset.Union \
  Mathlib.Data.Finset.SDiff Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Prod \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Finset.Prod Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.Ring Mathlib.Data.Finset.Max
lake --wfail build Trifference FixedTest Retention Thin Overlap Density Exact Wiring LocalMean
tmpdir=$(mktemp -d)
trap 'rm -rf -- "$tmpdir"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$tmpdir/audit.log"
python3 - "$tmpdir/audit.log" <<'PY'
import re,sys
from pathlib import Path
names=[s.split()[-1] for s in Path('Audit.lean').read_text().splitlines() if s.startswith('#print axioms ')]
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    result=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
    if not result or result[1] not in names or result[1] in seen:
        raise SystemExit('unexpected report '+line)
    if result[2] is not None and set(result[2].split(', '))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('unexpected dependency '+line)
    seen.add(result[1])
if len(seen)!=len(names) or not seen:
    raise SystemExit('missing or duplicate declarations')
print('Standard axiom audits passed',len(seen))
PY
lake env leanchecker --verbose Trifference
lake env leanchecker --verbose FixedTest
lake env leanchecker --verbose Retention
lake env leanchecker --verbose Thin
lake env leanchecker --verbose Overlap
lake env leanchecker --verbose Density
lake env leanchecker --verbose Exact
lake env leanchecker --verbose Wiring
lake env leanchecker --verbose LocalMean
mapfile -t names < <(awk '/^#print axioms Trifference[.]Wiring[.]/{print $3}' Audit.lean)
lake env leanexport Wiring LocalMean -- "${names[@]}" > "$tmpdir/wiring.jsonl"
lake env leanchecker --from-export "$tmpdir/wiring.jsonl"
lake env lean4lean --import "$tmpdir/wiring.jsonl"
