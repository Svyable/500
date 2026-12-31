#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
git rev-parse HEAD
lean --version
if grep -nE '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|unsafe)\b' Prefix.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max Mathlib.Tactic
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o "$build/Prefix.olean" Prefix.lean | tee "$build/log"
for name in prefix_iff_injection lowered_rows_iff reconstruct; do
  grep -E "^'ReverseShift.$name' depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$" "$build/log"
done
checker="$(lean --print-prefix)/bin/leanchecker"
export PATH="$(dirname "$checker"):$PATH"
cp lean-toolchain "$build/"
(cd "$build" && "$checker" -v Prefix)
python3 check.py
python3 -O check.py
