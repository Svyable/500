#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' RepeatedSumChain.lean ReflectionCorePacking.lean ManyCenterPacking.lean; then exit 1; fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -o "$build/RepeatedSumChain.olean" RepeatedSumChain.lean
lean -DwarningAsError=true -o "$build/ReflectionCorePacking.olean" ReflectionCorePacking.lean
lean -DwarningAsError=true ManyCenterPacking.lean | tee "$build/axioms"
python3 - "$build/axioms" <<'PY'
import re,sys
names={"repeated_injection_le_list","overlap_card_bound","overlap_card_bound_distinct","pairCount_formula","incidence_cons_row","pairMass_cons_row","incidence_singleton_gate","singleton_budget","incidence_budget","incidence_le","pairMass_le","centerMass_cons","many_center_packing","false_without_cover"}
seen=set()
allowed={"propext","Classical.choice","Quot.sound"}
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'ManyCenterPacking\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line.strip())
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= allowed:
            raise SystemExit("bad report: "+line)
        seen.add(name)
if seen!=names:
    raise SystemExit(f"missing reports: {names-seen}")
print("14 many-center declarations: standard axioms only")
PY
python3 check_many.py
python3 -O check_many.py
