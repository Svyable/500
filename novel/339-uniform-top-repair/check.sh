#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' *.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.Hall.Finite Mathlib.Combinatorics.Enumerative.DoubleCounting Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Prod Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Prod Mathlib.Data.Finset.Sum
build=$(mktemp -d)
out="$build/axioms"
trap 'rm -rf "$build"' EXIT
lake env lean -DwarningAsError=true -o "$build/UniformTopRepair.olean" UniformTopRepair.lean | tee "$out"
python3 - "$out" <<'PY'
import re,sys
names={"degree_balance","matching_of_degrees","tagged_matching","uniform_lower","sharp_no_three","removed_card","removed_exact","sharp_uniform_repair"}
seen=set()
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'UniformTopRepair\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line.strip())
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= {"propext","Classical.choice","Quot.sound"}: raise SystemExit(line)
        seen.add(name)
if seen != names: raise SystemExit(f"missing reports {names-seen}")
print("8 named declarations: standard axioms only")
PY
python3 replay.py
python3 -O replay.py
LEAN_PATH="$build:$(lake env printenv LEAN_PATH)" lean -DwarningAsError=true AllRangeTopRepair.lean | tee "$build/all-axioms"
python3 - "$build/all-axioms" <<'PY'
import re,sys
names={"neighbor_count","block_balance","capacity_balance","reverse_degree","common_degree","tagged_degree","wide_neighbor_bound","wide_lower","wide_removed_exact","wide_no_three","sharp_all_range","rank_eight_transition"}
seen=set()
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'AllRangeTopRepair\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",line.strip())
    if m:
        name,axs=m.groups()
        found={x.strip() for x in axs.split(",")} if axs else set()
        if name not in names or name in seen or not found <= {"propext","Classical.choice","Quot.sound"}: raise SystemExit(line)
        seen.add(name)
if seen != names: raise SystemExit(f"missing reports {names-seen}")
print("12 all-range declarations: standard axioms only")
PY
python3 replay_all_range.py
python3 -O replay_all_range.py
