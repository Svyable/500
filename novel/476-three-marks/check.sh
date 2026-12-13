#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean --version | grep -F 'version 4.36.0'
bin="$(lean --print-prefix)/bin"
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|unsafe)\b' *.lean; then exit 1; fi
if [[ ${1:-} != --local ]]; then
  lake exe cache get Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
    Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.Ring Mathlib.Algebra.CharP.Basic \
    Mathlib.Algebra.MvPolynomial.Eval Mathlib.Data.Nat.Choose.Sum
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
mods=(Marks Transfer Freeze Tensor Orbits Link State Symmetry Lookup Cert Layer5 Layer4 Layer3 Layer2 Layer1 Layer0 Verified Reduction Online Basis Parity Pair Cycle Flag Large Bridge Adapted)
cp *.lean "$out"
cd "$out"
for mod in "${mods[@]}"; do
  lean -s65536 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a audit.log
  "$bin/leanchecker" "$mod"
done
names=(ThreeMarks.Triangle.exists_ne ThreeMarks.transfer ThreeMarks.ready.step
       ThreeMarks.to_count ThreeMarks.link ThreeMarks.sixteen ThreeMarks.count
       ThreeMarks.rota ThreeMarks.online ThreeMarks.rota_basis ThreeMarks.away_basis
       LastPair.half_change LastPair.complete LastPair.cycle LastPair.flag_online LastPair.obstruction
       LastPair.separation LastPair.adapted_basis)
for name in "${names[@]}"; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
"$bin/leanexport" "${mods[@]}" -- "${names[@]}" > terms.jsonl
"$bin/leanchecker" --from-export terms.jsonl
"$bin/lean4lean" --import terms.jsonl
echo 'Lean and Lean4Lean replayed the counts, rank-six theorems and the last-pair test.'
cd - >/dev/null
for src in tensor matching; do
  c++ -std=c++17 -Wall -Wextra -Werror -O3 "$src.cpp" -o "$out/$src"
  "$out/$src"
done
echo 'External cross-checks agree with the Lean proof.'
