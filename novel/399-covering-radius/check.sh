#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
ulimit -s 65536
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp Covering.lean KnownCores.lean ../399-trifference-moment/TrifferenceMoment.lean "$work/"
python3 generate.py "$work"
python3 -O generate.py "$work"
g++ -std=c++17 -O3 -Wall -Wextra graph_replay.cpp -o "$work/graph_replay"
"$work/graph_replay" "$work/cores.txt"
g++ -std=c++17 -O3 -Wall -Wextra -Werror all_split_replay.cpp -o "$work/all_split_replay"
"$work/all_split_replay" "$work/cores.txt"
python3 verify_lift30.py
python3 -O verify_lift30.py
cd "$work"
export LEAN_PATH="$work"
lean --version
if grep -nE '\b(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler)\b|^[[:space:]]*axiom\b' ./*.lean; then
  exit 1
fi
lean -DwarningAsError=true -o TrifferenceMoment.olean TrifferenceMoment.lean | tee TrifferenceMoment.log
lean -DwarningAsError=true -o Covering.olean Covering.lean | tee Covering.log
# The independent blocks limit normalization depth and peak memory.
# Use separate processes so proof terms from one core cannot accumulate.
for f in Cert??.lean; do
  name="${f%.lean}"
  lean -DwarningAsError=true -o "$name.olean" "$f" | tee "$name.log"
done
lean -DwarningAsError=true -o KnownCores.olean KnownCores.lean | tee KnownCores.log
python3 - <<'PY'
import re
from pathlib import Path
names=["packed_sound","blocks_cover","cover_forces_five","cover_moment_contra","cover_transport",
       "all_known_cover","all_known_far","no_known_core_under_moments",
       "no_equivalent_core_under_moments","lift29_card","lift29_core","lift29_split","lift29_trifferent","lift30_all"]
names += [f"known_{kind}_{i}" for i in range(11) for kind in ("cover","far")]
report="\n".join(p.read_text() for p in Path(".").glob("*.log"))
allowed={"propext","Classical.choice","Quot.sound"}
for name in names:
    q=f"'Cover399.{name}'"
    m=re.search(re.escape(q)+r" depends on axioms: \[([^\]]*)\]",report)
    if m:
        assert set(filter(None,map(str.strip,m.group(1).split(",")))) <= allowed, q
    else:
        assert q+" does not depend on any axioms" in report, q
print(f"Passed {len(names)} named transitive axiom checks.")
PY
export LEAN_NUM_THREADS=1
for m in TrifferenceMoment Covering Cert{00..10} KnownCores; do
  leanchecker --verbose "$m"
done
echo "All covering certificates, exact moment transfer, and independent replays passed; exit 0"
