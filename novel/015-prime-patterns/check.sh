#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version | grep -F 'version 4.36.0'
python3 check.py
python3 -O check.py
python3 verify_frontier.py
python3 -O verify_frontier.py
python3 -O incidence.py
python3 -O verify_interior.py
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|ofReduceBool|trustCompiler)\b' \
  *.lean ../../problems/lean/ElementaryStatements.lean; then
  echo 'Forbidden proof token' >&2
  exit 1
fi
if [[ ${1:-} != --local ]]; then
  lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset \
    Mathlib.Data.Nat.ChineseRemainder Mathlib.Data.Nat.Prime.Basic \
    Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Finset.Max \
    Mathlib.Data.Nat.Prime.Infinite Mathlib.Data.Finset.Prod
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  mathlib=.lake/packages/mathlib
else
  : "${LEAN_PATH:?Set LEAN_PATH to the cached dependencies}"
  mathlib="${MATHLIB_SRC:?Set MATHLIB_SRC to the cached Mathlib checkout}"
fi
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp *.lean ../../problems/lean/ElementaryStatements.lean replay.sh "$out/"
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"
for mod in ElementaryStatements Completion Patterns Window Atlas Rigid Intervals Gain Incidence Bitmap Phase Dense Frontier Interior Audit; do
  echo "Checking $mod"
  lean -j1 -s65536 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
while read -r name; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Audit.log ||
  grep -Fxq "'$name' depends on axioms: [propext, Quot.sound]" Audit.log ||
  grep -Fxq "'$name' depends on axioms: [propext]" Audit.log ||
  grep -Fxq "'$name' does not depend on any axioms" Audit.log || exit 1
done < <(sed -n 's/^#print axioms //p' Audit.lean)
bash replay.sh
