#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' RepeatedSumChain.lean ReflectionCorePacking.lean; then exit 1; fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
lean -DwarningAsError=true -o "$build/RepeatedSumChain.olean" RepeatedSumChain.lean
LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}" lean -DwarningAsError=true ReflectionCorePacking.lean | tee "$build/axioms"
python3 - "$build/axioms" <<'PY'
import re,sys
names={"common_pair_repeated","reflection_overlap_chain","gap_exclusion","common_pair_complement","no_three_common","mem_coreList","mem_overlapList","overlap_card_le_two","filter_pair_budget","two_center_packing","interval_common_iff","sharp_two_center_example"}
seen=set()
allowed={"propext","Classical.choice","Quot.sound"}
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'ReflectionCorePacking\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line.strip())
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= allowed:
            raise SystemExit("bad report: "+line)
        seen.add(name)
if seen!=names:
    raise SystemExit(f"missing reports: {names-seen}")
print("12 reflection-core declarations: standard axioms only")
PY
python3 check_reflection.py
python3 -O check_reflection.py
