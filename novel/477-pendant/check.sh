#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Spec.lean Solution.lean comparator.json ../477-patterson/Pendant.lean "$d/"
sed 's/@HOLE@/sorry/g' Challenge.lean.in > "$d/Challenge.lean"
cd "$d"
echo leanprover/lean4:v4.35.0 > lean-toolchain
cat >lakefile.toml <<'LAKE'
name = "pendantGraph"
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LAKE
lake update
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Data.Fin.Tuple.Sort Mathlib.Order.Interval.Finset.Nat Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
bash "$src/replay.sh"
bash "$src/../477-cycles/replay.sh"
