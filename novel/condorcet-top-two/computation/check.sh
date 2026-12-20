#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ulimit -s 65536
g++ -std=c++17 -O3 -ffp-contract=off strong.cpp -o "$tmp/search"
g++ -std=c++17 -O3 replay.cpp -o "$tmp/replay"
"$tmp/search" 2>"$tmp/search.log" | "$tmp/replay" || { tail "$tmp/search.log"; exit 1; }
python3 examples.py
