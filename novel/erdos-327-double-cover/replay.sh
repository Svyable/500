#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 match.cpp -o "$tmp/match"
if printf '6 0 6 6\n' | python3 check.py 149 1 2400000 >"$tmp/out" 2>"$tmp/error"; then
  echo 'accepted a loop' >&2
  exit 1
fi
grep -q 'AssertionError' "$tmp/error"
for spec in '149 1' '97 2'; do
  read -r p k <<< "$spec"
  "$tmp/match" "$p" "$k" 2400000 | python3 check.py "$p" "$k" 2400000
done
