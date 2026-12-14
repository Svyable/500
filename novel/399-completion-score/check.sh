#!/usr/bin/env bash
# Full local count regeneration and certificate replay. No network or search.
set -euo pipefail
cd "$(dirname "$0")"
tmpdir=$(mktemp -d)
trap 'rm -rf -- "$tmpdir"' EXIT
export PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++17 -Wall -Wextra count.cpp -o "$tmpdir/count"
g++ -O3 -std=c++17 -Wall -Wextra graph.cpp -o "$tmpdir/graph"
"$tmpdir/count" > "$tmpdir/bk.dat"
cmp bk.dat "$tmpdir/bk.dat"
python3 -O orbits.py | "$tmpdir/graph" | python3 -O recount.py > "$tmpdir/bkt.dat"
cmp bkt.dat "$tmpdir/bkt.dat"
python3 -O example.py
python3 -O barrier.py
python3 -O fixed.py
python3 -O verify.py
python3 -O negative.py
echo 'All integer checks passed.'
