#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
g++ -O3 -std=c++17 "$root/star.cpp" -o star
python "$root/matrices.py" > matrices
wc -l matrices
./star < matrices > links
python "$root/reduce.py" links >stars
wc -l stars
python "$root/complete.py" "${1:-4}" > results
python "$root/verify.py" stars results
# A missing extension, even an empty one, must break coverage.
sed '1d' results > incomplete
if python "$root/verify.py" stars incomplete > failure 2>&1; then exit 1; fi
grep -Fx 'ValueError: bad classification data' failure
