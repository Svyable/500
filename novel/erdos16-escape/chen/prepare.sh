#!/usr/bin/env bash
set -euo pipefail
sha=8822f7ddef30fadbd92e1c6ab4ed897af356af5e
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git -C "$dir" init -q
git -C "$dir" fetch -q --depth 1 https://github.com/plby/lean-proofs.git "$sha"
test "$(git -C "$dir" rev-parse FETCH_HEAD)" = "$sha"
git -C "$dir" archive FETCH_HEAD:src/latest ErdosProblems/Erdos851 ErdosProblems/Erdos387 PrimeNumberTheoremAnd Util UnitFractions | tar -x
find ErdosProblems PrimeNumberTheoremAnd Util UnitFractions -type f ! -name '*.lean' -delete
