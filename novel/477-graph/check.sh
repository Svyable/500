#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp SpiderGraph.lean "$tmp/"
cp ../477-rofa/{Alpha,Positions,Path,Blocks}.lean "$tmp/"
cp ../477-mixed/{Model,Obstruction,Arbitrary,Unequal}.lean "$tmp/"
cp ../477-patterson/{Insert,TwoLeg,Center,Transfer,LongSeed,Longer,Main,Seam,Pairing,Capacity,Cross,Fusion,Relocate,Doubled,Reserve,Seeds,AllDoubled,Frontier}.lean "$tmp/"
cd "$tmp"
echo leanprover/lean4:v4.34.1 >lean-toolchain
cat > lakefile.toml <<'LAKE'
name = "spiderBridge"
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LAKE
lake update
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Order.Interval.Finset.Nat
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
for m in Alpha Positions Path Blocks Model Obstruction Arbitrary Unequal Insert TwoLeg Center Transfer LongSeed Longer Main Seam Pairing Capacity Cross Fusion Relocate Doubled Reserve Seeds AllDoubled Frontier SpiderGraph; do
  echo "Checking $m"
  if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b' "$m.lean"; then exit 1; fi
  lean -o "$m.olean" "$m.lean"
done
leanchecker --verbose SpiderGraph
lean --stdin <<'LEAN' | tee audit
import SpiderGraph
#print axioms SpiderGraph.allDoubledFree
#print axioms SpiderGraph.tree
#print axioms SpiderGraph.translate
#print axioms SpiderGraph.logarithmic
#print axioms SpiderGraph.balanced
#print axioms SpiderGraph.surplus
LEAN
for n in tree translate allDoubledFree logarithmic balanced surplus; do
  grep -Fxq "'SpiderGraph.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" audit
done
