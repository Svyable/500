#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
g++ -std=c++17 -Wall -Wextra -Werror -O3 count.cpp -o "$out/count"
"$out/count" > "$out/counts"
python3 verify.py < "$out/counts"
python3 -O verify.py < "$out/counts" > "$out/optimized"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version | grep -F 'version 4.36.0'
bin="$(lean --print-prefix)/bin"
export LEAN_PATH="$out"
cp Bound.lean "$out"
cd "$out"
if grep -nE '\b(sorry|admit|unsafe|axiom|native_decide|sorryAx)\b' Bound.lean; then exit 1; fi
lean -j1 -DwarningAsError=true -o Bound.olean Bound.lean | tee audit.log
for name in previous gain normalized; do
  grep -Fqx "'K6.$name' does not depend on any axioms" audit.log
done
grep -Fqx "'K6.optimal_uint32' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
"$bin/leanchecker" -v Bound
"$bin/leanexport" Bound -- K6.previous K6.gain K6.normalized K6.optimal_uint32 > proof.jsonl
"$bin/leanchecker" --from-export proof.jsonl
"$bin/lean4lean" --import proof.jsonl
echo "All checks passed"
