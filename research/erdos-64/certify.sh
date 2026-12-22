#!/usr/bin/env bash
# Run from a clean temporary directory, using the pinned Lean bin on PATH.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH=.
build() {
  lean -j1 -DElab.async=false -DwarningAsError=true -o "$1.olean" "$1.lean"
}
shard() {
  local mod
  printf -v mod 'Shard%03d' "$1"
  build "$mod" && leanchecker -v "$mod"
}
export -f build shard
case "${1:-all}" in
  prepare)
    g++ -std=c++17 -O3 -Wall -Wextra -Werror "$src/blocks.cpp" -o solver
    ./solver 50 > data
    echo '3b25844cedbf72457c37bbee833e66353002e2dcdc73c4346e7e0a2e8e28b0b5  data' | sha256sum -c -
    python3 "$src/shards.py" data
    for mod in Eight Roots Turns Slots Fan Grow Frontier Seed Blocks Canon Trail Pair BlockSeed; do
      cp "$src/$mod.lean" .
      build "$mod"
    done
    ;;
  batch)
    seq "$2" 16 191 | xargs -P "${JOBS:-4}" -n1 bash -ec 'shard "$1"' _
    ;;
  finish)
    for mod in Blocks Canon Trail Pair BlockSeed; do leanchecker -v "$mod"; done
    cp "$src/Order102.lean" .
    build Assembly
    build Order102 | tee audit
    for t in Grow.exhausted50 Grow.noHex50 Grow.order102; do
      grep -Fx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" audit
    done
    leanchecker -v Assembly
    leanchecker -v Order102
    # Remove the two surviving extensions of the common hexagon prefix.
    cat > Missing.lean <<'LEAN'
import BlockSeed
open Blocks
example : check (P:=True) 50 64 initial
    (.node 0 0 2 [0,513,1041,1537,0,2577,0,0] []) = true := by decide +kernel
LEAN
    if lean Missing.lean > rejection 2>&1; then
      echo 'The incomplete root proof was accepted'
      exit 1
    fi
    cat rejection
    grep -Fx 'is false' rejection
    ;;
  all)
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    cd "$tmp"
    bash "$src/certify.sh" prepare
    seq 0 191 | xargs -P "${JOBS:-4}" -n1 bash -ec 'shard "$1"' _
    bash "$src/certify.sh" finish
    ;;
  *) exit 2 ;;
esac
