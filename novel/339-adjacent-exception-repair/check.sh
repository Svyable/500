#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' *.lean; then exit 1; fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -o "$build/AdjacentData.olean" AdjacentData.lean
lean -DwarningAsError=true AdjacentRepair.lean | tee "$build/axioms"
python3 - "$build/axioms" <<'PY'
import re,sys
names={"adjacent_two_lower","sharp_repair","certificate_good","certificate_unique","obligation_count","uniqueB_sound","removed_exact"}
seen=set()
allowed={"propext","Classical.choice","Quot.sound"}
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'AdjacentRepair\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line.strip())
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= allowed: raise SystemExit(line)
        seen.add(name)
if seen != names: raise SystemExit(f"missing reports: {names-seen}")
print("7 named declarations: standard axioms only")
PY
python3 replay.py
python3 -O replay.py
