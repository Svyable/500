#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
base="$src/../015-prime-patterns"
ulimit -s 65536
export ELAN_TOOLCHAIN="$(cat "$base/lean-toolchain")"
lean --version | grep -F 'version 4.36.0'
python3 verify.py
python3 check_fixed.py
python3 check_skew.py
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
(cd "$src" && python3 -O verify.py "$out/offsets")
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$src/thinning.cpp" -o "$out/thinning"
"$out/thinning" < "$out/offsets"
cp "$base"/{Completion,Patterns,Window,Atlas,Intervals,Gain,Bitmap}.lean "$src"/*.lean "$out/"
cd "$out"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|ofReduceBool|trustCompiler)\b' *.lean; then
  echo 'Forbidden proof token' >&2
  exit 1
fi
export LEAN_PATH="$out:$LEAN_PATH"
modules=(Completion Patterns Window Atlas Intervals Gain Selection Growth Blocks Square Templates Universal Isolation Barrier Threshold Shield Transfer Spectrum Strip Asymmetric Fifths Dilation Density Periodic FixedWindow FixedDecision TripleWindows TripleGeneral FixedOptimum TripleThird TripleEndpoint TripleDichotomy SkewLower SkewRun SkewUpper SkewFormula SkewInverse SkewRigidity Rich Bitmap PrimeMask Summit Endgame Audit)
for mod in "${modules[@]}"; do
  echo "Checking $mod"
  lean -j1 -s65536 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
test "${#names[@]}" -eq 158
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Audit.log ||
  grep -Fxq "'$name' depends on axioms: [propext, Quot.sound]" Audit.log ||
  grep -Fxq "'$name' depends on axioms: [propext]" Audit.log ||
  grep -Fxq "'$name' does not depend on any axioms" Audit.log || exit 1
done
bin="$(lean --print-prefix)/bin"
for mod in "${modules[@]}"; do
  "$bin/leanchecker" --verbose "$mod"
done
"$bin/leanexport" "${modules[@]}" -- "${names[@]}" > terms.jsonl
test -s terms.jsonl
"$bin/leanchecker" --from-export terms.jsonl
"$bin/lean4lean" --import terms.jsonl
echo "Kernel replay and Lean4Lean passed for the exported declarations."
