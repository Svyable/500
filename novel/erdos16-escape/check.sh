#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Escape.lean Finite.lean; then exit 1; fi
export LEAN_PATH=".:${LEAN_PATH:-}"
lean -DwarningAsError=true -o Escape.olean Escape.lean
lean -DwarningAsError=true -o Finite.olean Finite.lean | tee "$tmp/log"
for name in erdos16 uniformEscape finiteRefutation; do
  grep -F "'Escape.$name' depends on axioms:" "$tmp/log" |
    grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
sed 's/chineseRemainder ab u (X L \^ 2)/chineseRemainder ab u (X L ^ 1)/' Escape.lean > "$tmp/Broken.lean"
if lean "$tmp/Broken.lean" > "$tmp/bad" 2>&1; then exit 1; fi
grep -F "t % 3 = 2" "$tmp/bad"
grep -F "t % 3 = 1" "$tmp/bad"

leanchecker --verbose Escape
leanchecker --verbose Finite
