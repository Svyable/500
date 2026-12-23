#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean --version | cut -d' ' -f3 | tr -d ',')" = "$(sed 's/^.*:v//' lean-toolchain)"
if grep -nE '\b(sorry|admit|axiom|native_decide|ofReduceBool)\b' Challenge.lean Solution.lean; then exit 1; fi
test "$(wc -l < Challenge.lean)" -le 1000
test "$(wc -c < Challenge.lean)" -le 102400
lake update
lake build
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for mod in Challenge Solution; do
  lean -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" | tee "$tmp/$mod.log"
done
for thm in uniform_refutation unit_coefficient once semantics; do
  grep -F "'UnitGap.$thm' depends on axioms:" "$tmp/Solution.log" |
    grep -E '\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'
done
lake env leanchecker --fresh Solution
# Remove a required residual cut monomial. Only a failed equality is acceptable.
sed 's/def minus4 : List Raw := \[(2,\[1,2,5\]),/def minus4 : List Raw := [/' Solution.lean |
  sed '/^theorem good2/,$d' > "$tmp/Corrupt.lean"
echo 'end UnitGap' >> "$tmp/Corrupt.lean"
if lean "$tmp/Corrupt.lean" >"$tmp/corrupt.log" 2>&1; then
  echo 'The mutated certificate was accepted'; exit 1
fi
cat "$tmp/corrupt.log"
grep -Ei 'is false|evaluat.*false|reduced to.*false' "$tmp/corrupt.log"
