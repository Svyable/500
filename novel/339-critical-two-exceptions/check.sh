#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' *.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sum Mathlib.Data.Finset.SDiff Mathlib.Data.Finset.Card
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean -DwarningAsError=true CriticalRepair.lean | tee "$out"
python3 - "$out" <<'PY'
import re,sys
names={"satellite_properties","residual_properties","pay_matching","sharp_two_involutions","conflict_iff_graph","sharp_critical_domains"}
seen=set()
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'CriticalRepair\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line.strip())
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= {"propext","Classical.choice","Quot.sound"}: raise SystemExit(line)
        seen.add(name)
if seen != names: raise SystemExit(f"missing reports {names-seen}")
print("6 declarations: standard axioms only")
PY
python3 replay.py
python3 -O replay.py
