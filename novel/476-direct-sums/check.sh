#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
repo=$(cd "$1" && pwd)
pin=e2a6bc6fe6ab1f2eab850a5c6bf8a1e94f94cc4a
test "$(git -C "$repo" rev-parse HEAD)" = "$pin"
git -C "$repo" diff --quiet HEAD -- rota-rank-three
echo "Rank-three source $pin"
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' RotaSum.lean; then exit 1; fi
cd "$repo/rota-rank-three"
ulimit -s 65536
lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.Combinatorics.Matroid.Rank.ENat Mathlib.Combinatorics.Matroid.Constructions Mathlib.Combinatorics.Matroid.IndepAxioms Mathlib.Tactic.FinCases Mathlib.Tactic.Tauto Mathlib.Tactic.Choose Mathlib.Combinatorics.Matroid.Sum Mathlib.Algebra.Group.Fin.Basic
lake build Solution
lake env lean -DwarningAsError=true -R "$here" -o .lake/build/lib/lean/RotaSum.olean "$here/RotaSum.lean"
lake env lean -DwarningAsError=true "$here/Audit.lean" | tee "$here/audit.log"
for name in direct_sum twelve; do
  grep -F "'RotaSum.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$here/audit.log"
done
lake env leanchecker RotaSum
lake env leanexport RotaRules RotaCertificate RotaDouble RotaGrid Solution RotaSum -- RotaSum.direct_sum RotaSum.twelve > "$here/terms.jsonl"
lake env leanchecker --from-export "$here/terms.jsonl"
lake env lean4lean --import "$here/terms.jsonl"
