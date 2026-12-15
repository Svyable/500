#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' RepeatedSumChain.lean; then exit 1; fi
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lean -DwarningAsError=true RepeatedSumChain.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
names={"repeated_of_shift","chain_strict","chain_repeated","repeated_sums_of_chain","popular_shift_repeated_sums","interval_repeated_sum_iff","interval_shift_start_iff","two_point_no_repeat"}
seen=set()
allowed={"propext","Classical.choice","Quot.sound"}
for line in s.splitlines():
    m=re.fullmatch(r"'RepeatedSumChain\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line)
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= allowed:
            raise SystemExit("bad axiom report: "+line)
        seen.add(name)
if seen!=names:
    raise SystemExit(f"missing reports: {names-seen}")
print("8 declarations: standard axioms only")
PY
python3 check.py
python3 -O check.py
bash check_reflection.sh
bash check_many.sh
