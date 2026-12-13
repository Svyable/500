#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
ulimit -s 65536
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler|unsafe)\b' *.lean; then
  exit 1
fi
if [[ "${1:-}" != --prepared ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod \
    Mathlib.Tactic.IntervalCases Mathlib.Algebra.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
  exec lake env bash check.sh --prepared
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
for module in Projection Lower Rate; do
  lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean" | tee -a "$work/log"
done
for name in anchor_bound expurgate volume projection degree charged exact_support distance \
    lower rate_transfer same_rate entropy_test far_iff beats_iff; do
  grep -Fxq "'ProofAtlas500.Trifference.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
echo 'All 14 standard-axiom checks passed'
for module in Projection Lower Rate; do
  leanchecker --verbose "$module"
done
python3 -O test.py
