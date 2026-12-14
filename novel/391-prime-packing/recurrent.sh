#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
base="$src/../015-prime-patterns"
ulimit -s 65536
export ELAN_TOOLCHAIN="$(cat "$base/lean-toolchain")"
lean --version | grep -F 'version 4.36.0'

if [[ ${1:-} != --local ]]; then
  cd "$base"
  lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset \
    Mathlib.Data.Nat.ChineseRemainder Mathlib.Data.Nat.Prime.Basic \
    Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Finset.Max \
    Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.Finset.Prod \
    Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Nat.Choose.Dvd Mathlib.Data.Nat.Choose.Sum
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  mathlib=.lake/packages/mathlib
else
  : "${LEAN_PATH:?Set LEAN_PATH to the cached dependencies}"
  mathlib="${MATHLIB_SRC:?Set MATHLIB_SRC to the cached Mathlib checkout}"
fi
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$base"/{Completion,Patterns,Window,Atlas,Intervals,Gain,Bitmap}.lean "$src"/{Selection,Growth,Blocks,Square,Templates,Universal,Rich,PrimeMask}.lean "$out/"
cp "$src"/{Rate,Cubes,Recurrence,Consequences,Tower,Sequence,SinglePrime,Model,Boundary,Results}.lean "$out/"
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$src/check_crest.cpp" -o "$out/check_crest"
"$out/check_crest" < "$src/omissions.txt"
python3 -O "$src/emit.py" "$out/Crest.lean"
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"
modules=(Completion Patterns Window Atlas Intervals Gain Selection Growth Blocks Square Templates Universal Rich Rate Cubes Recurrence Consequences Tower Sequence SinglePrime Model Boundary Bitmap PrimeMask Crest Results)
cat > Report.lean <<'LEAN'
import Crest
import Rate
import Results
import Model
#print axioms PrimePatterns.Crest.frontier
#print axioms PrimePatterns.Selection.uniform_loss
#print axioms PrimePatterns.Selection.both_directions
#print axioms PrimePatterns.Crest.one_sequence_dichotomy
#print axioms PrimePatterns.Selection.single_rate
#print axioms PrimePatterns.Selection.Transfers.grid
#print axioms PrimePatterns.Selection.tower_exists
#print axioms PrimePatterns.Selection.prime_sequence
#print axioms PrimePatterns.Selection.finite_rates
#print axioms PrimePatterns.Selection.complete_target
#print axioms PrimePatterns.Selection.Complete.stencil
#print axioms PrimePatterns.Selection.sharp_model
#print axioms PrimePatterns.Selection.prime_envelope
#print axioms PrimePatterns.Crest.surplus
#print axioms PrimePatterns.Crest.loss
#print axioms PrimePatterns.Crest.one_shift
#print axioms PrimePatterns.Crest.recurrent
#print axioms PrimePatterns.Crest.incompatible
#print axioms PrimePatterns.Crest.dichotomy
#print axioms PrimePatterns.Selection.recurrent_of_rate
#print axioms PrimePatterns.Selection.TailRate.stencil
#print axioms PrimePatterns.Selection.TailRate.cubes
#print axioms PrimePatterns.Selection.cube_grid
#print axioms PrimePatterns.Selection.Cube.size
#print axioms PrimePatterns.Selection.rate_iff
#print axioms PrimePatterns.Crest.size
#print axioms PrimePatterns.Crest.inside
#print axioms PrimePatterns.Crest.pi_le
#print axioms PrimePatterns.Crest.admissible
LEAN
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|ofReduceBool|trustCompiler)\b' *.lean; then
  echo 'Forbidden proof token' >&2
  exit 1
fi
export LEAN_PATH="$out:$LEAN_PATH"
modules+=(Report)
for mod in "${modules[@]}"; do
  echo "Checking $mod"
  opts=()
  if [[ $mod == Crest ]]; then opts+=(-DElab.async=false); fi
  lean -j1 -s65536 -DwarningAsError=true "${opts[@]}" -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
mapfile -t names < <(sed -n 's/^#print axioms //p' Report.lean)
test "${#names[@]}" -eq 29
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Report.log ||
  grep -Fxq "'$name' depends on axioms: [propext, Quot.sound]" Report.log ||
  grep -Fxq "'$name' depends on axioms: [propext]" Report.log ||
  grep -Fxq "'$name' does not depend on any axioms" Report.log || exit 1
done
bin="$(lean --print-prefix)/bin"
"$bin/leanexport" "${modules[@]}" -- "${names[@]}" > terms.jsonl
test -s terms.jsonl
"$bin/leanchecker" --from-export terms.jsonl &
replay=$!
"$bin/lean4lean" --import terms.jsonl
wait "$replay"
echo "Lean kernel and Lean4Lean replay passed."
