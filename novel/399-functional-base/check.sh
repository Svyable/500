#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
curl -fsSL --retry 4 https://zenodo.org/api/records/25136973/files/Trifferences_Lean.zip/content -o donor.zip
echo "a94f80dfbc8a837392f8efe4ea1e7fff3dedc05fd219a20700dbea973bc2bee7  donor.zip" | sha256sum -c -
unzip -q donor.zip
cd TrifferentCodes_Lean
lean --version
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Algebra.Order.Field.Rat $(awk '/^import /{print $2}' TrifferentCodes/Imports.lean)
lake build TrifferentCodes.Functional
cp "$here/Rate.lean" .
lake env lean -o Rate.olean Rate.lean | tee "$tmp/audit"
for t in density_gap break_base base_lt; do
  grep -Fxq "'Atlas399.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit"
done

for m in Base Geometry Conflict Packing Census Projection FiniteBound SizeMoment Signed PairBudget Uniform; do
  cp "$here/../399-four-sqrt-two/$m.lean" .
  lake env bash -c 'export LEAN_PATH="$LEAN_PATH:."; lean -o "$1.olean" "$1.lean"' _ "$m"
done
cp "$here/Joint.lean" .
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:."; lean Joint.lean' | tee "$tmp/joint"
grep -Fxq "'Atlas399.joint' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/joint"
