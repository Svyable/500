#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
lean -DwarningAsError=true Goldberg.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Data.Fin.Tuple.Sort Mathlib.Basic.Real.Basic Mathlib.Data.Fintype.Basic Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Finset.Max Mathlib.Tactic.FinCases
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true -o Rigidity.olean Rigidity.lean | tee "$audit"
for name in local_rigidity strip_rigidity unit_square_goldberg unit_square_rigidity; do
  grep -Fqx "'ProofAtlas500.Heilbronn.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done

export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -DwarningAsError=true -o Rules.olean Rules.lean
node certificates.js > Profiles.lean
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Profiles.lean; then exit 1; fi
lake env lean -s65536 -DwarningAsError=true -o Profiles.olean Profiles.lean
lake env lean -DwarningAsError=true -o Seven.olean Seven.lean | tee "$audit"
for name in seven_strips seven_strips_upper spacing_iff; do
  grep -Fqx "'ProofAtlas500.Heilbronn.Seven.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done
# Keep each replay in its own process. Several modules import the same
# large proof objects, and the checker releases its mappings after replay.
ulimit -s 131072
export LEAN_NUM_THREADS=1
export LEAN_STACK_SIZE_KB=131072
for module in Rigidity Rules Profiles Seven; do
  echo "Checking $module"
  lake env leanchecker --verbose "$module"
done
