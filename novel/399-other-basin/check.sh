#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

python3 verify.py
python3 -O verify.py

g++ -std=c++17 -O3 -Wall -Wextra -Werror exchange.cpp -o "$work/exchange"
"$work/exchange" 8 > "$work/exchange.out" 2> "$work/exchange.err"
cat "$work/exchange.err" "$work/exchange.out"
grep -qx 'd=3 pools=25 eligible=11 maxPool=8 dfsNodes=69 deepest=1 found=0' "$work/exchange.out"
grep -qx 'd=4 pools=767 eligible=335 maxPool=18 dfsNodes=1920 deepest=2 found=0' "$work/exchange.out"
grep -qx 'd=5 pools=11075 eligible=4146 maxPool=26 dfsNodes=27024 deepest=3 found=0' "$work/exchange.out"
grep -qx 'd=6 pools=99792 eligible=38136 maxPool=52 dfsNodes=281740 deepest=4 found=0' "$work/exchange.out"
grep -qx 'd=7 pools=626381 eligible=249834 maxPool=60 dfsNodes=2648418 deepest=5 found=0' "$work/exchange.out"
grep -qx 'd=8 pools=2902816 eligible=1307299 maxPool=72 dfsNodes=24906607 deepest=6 found=0' "$work/exchange.out"
grep -qx 'NO 32-code within deletion radius 8 of the given 32-set' "$work/exchange.out"

g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror b1_neighborhood.cpp -o "$work/b1"
OMP_NUM_THREADS=4 "$work/b1" 6 > "$work/b1.out" 2> "$work/b1.err"
cat "$work/b1.err" "$work/b1.out"
grep -qx 'self-test pool counts PASS' "$work/b1.out"
grep -qx 'self-test planted B<=1 control PASS' "$work/b1.out"
grep -qx 'd=1 masks=6 poolTot=0 poolMax=0 dfsNodes=0 found=0' "$work/b1.out"
grep -qx 'd=2 masks=171 poolTot=56 poolMax=8 dfsNodes=214 found=0' "$work/b1.out"
grep -qx 'd=3 masks=2360 poolTot=1844 poolMax=14 dfsNodes=5558 found=0' "$work/b1.out"
grep -qx 'd=4 masks=21010 poolTot=30265 poolMax=28 dfsNodes=86761 found=0' "$work/b1.out"
grep -qx 'd=5 masks=135596 poolTot=330516 poolMax=45 dfsNodes=1164500 found=0' "$work/b1.out"
grep -qx 'd=6 masks=675962 poolTot=2701556 poolMax=72 dfsNodes=15967567 found=0' "$work/b1.out"
grep -qx 'NO B<=1 32-set within deletion radius 6 of code32' "$work/b1.out"

g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror b1_cover.cpp -o "$work/b1cover"
OMP_NUM_THREADS=4 "$work/b1cover" 1 1 2 > "$work/b1cover-pos.out" 2> "$work/b1cover-pos.err"
cat "$work/b1cover-pos.err" "$work/b1cover-pos.out"
grep -qx 'd=1 shard=0/1 pools=1 poolTot=8 poolMax=8 dfsNodes=8 found=1' "$work/b1cover-pos.out"
grep -q '^FOUND B=2 set: 243 2257 ' "$work/b1cover-pos.out"
OMP_NUM_THREADS=4 "$work/b1cover" 6 8 1 > "$work/b1cover.out" 2> "$work/b1cover.err"
cat "$work/b1cover.err" "$work/b1cover.out"
grep -qx 'd=6 shard=0/1 pools=427496 poolTot=2701556 poolMax=72 dfsNodes=15967567 found=0' "$work/b1cover.out"
grep -qx 'd=7 shard=0/1 pools=2116675 poolTot=17581648 poolMax=112 dfsNodes=229677146 found=0' "$work/b1cover.out"
grep -qx 'd=8 shard=0/1 pools=8013670 poolTot=94506771 poolMax=156 dfsNodes=3301264610 found=0' "$work/b1cover.out"

# Spine-clone shard partition: 4 hash shards at d=6 sum exactly to the
# unsharded totals above; sizing checker guards the radius-nine plan.
for s in 0 1 2 3; do
  OMP_NUM_THREADS=4 "$work/b1cover" 6 6 1 "$s" 4 > "$work/shard$s.out" 2>/dev/null
  cat "$work/shard$s.out"
done
grep -qx 'd=6 shard=0/4 pools=107147 poolTot=674945 poolMax=72 dfsNodes=3881247 found=0' "$work/shard0.out"
grep -qx 'd=6 shard=1/4 pools=106716 poolTot=674315 poolMax=67 dfsNodes=4056660 found=0' "$work/shard1.out"
grep -qx 'd=6 shard=2/4 pools=107088 poolTot=678697 poolMax=69 dfsNodes=4040724 found=0' "$work/shard2.out"
grep -qx 'd=6 shard=3/4 pools=106545 poolTot=673599 poolMax=70 dfsNodes=3988936 found=0' "$work/shard3.out"
python3 check_radius9_sizing.py
python3 -O check_radius9_sizing.py

g++ -std=c++17 -O3 -Wall -Wextra -Werror search.cpp -o "$work/search"
"$work/search" 5 3 > "$work/search.out" 2> "$work/search.err"
grep -q 'self-test PASS' "$work/search.err"
grep -q '^BEST B=' "$work/search.out"
cat "$work/search.out"

if grep -nE '\b(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler)\b|^[[:space:]]*axiom\b' OtherBasin.lean; then
  exit 1
fi
lean --version
lean -DwarningAsError=true OtherBasin.lean | tee "$work/lean.log"
python3 - "$work/lean.log" <<'PY'
import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
names = ["code32_badCount", "code32_badIndices", "code32_seed31_inter",
         "core30_trifferent", "no_one_deletion_hit",
         "trifferent_of_badCount_eq_zero", "no_extension_of_pool_empty",
         "badCount_add_badPairs_le_one_of_mem_append",
         "badPairs_le_one_of_mem_append", "badCount_append_singleton",
         "code32Neighbor_badCount"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    q = f"'OtherBasin399.{name}'"
    m = re.search(re.escape(q) + r" depends on axioms: \[([^\]]*)\]", report)
    if m:
        axioms = set(filter(None, map(str.strip, m.group(1).split(","))))
        if not axioms <= allowed:
            raise SystemExit(f"FAIL axioms {q}: {axioms}")
    elif q + " does not depend on any axioms" not in report:
        raise SystemExit(f"FAIL missing axiom report for {q}")
print(f"Passed {len(names)} named transitive axiom checks.")
PY
echo "All other-basin checks passed; exit 0"
