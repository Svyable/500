#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for name in stability five; do
  g++ -std=c++17 -O3 -Wall -Wextra -Werror "$name.cpp" -o "$tmp/$name"
  "$tmp/$name"
done
