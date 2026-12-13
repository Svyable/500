#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean --version | grep -F 'version 4.36.0'
python3 prove.py > "$out/Certificate.lean"
cp *.lean "$out"
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' "$out"/*.lean; then exit 1; fi
export LEAN_PATH="$out"
bin="$(lean --print-prefix)/bin"
compile() {
  echo "Checking $1"
  lean -s65536 -DwarningAsError=true -R "$out" -o "$out/$1.olean" "$out/$1.lean" | tee "$out/$1.log"
}
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.Matroid.Basic Mathlib.Tactic.FinCases Mathlib.Tactic.Tauto Mathlib.Tactic.Convert Mathlib.Data.Fintype.EquivFin
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
compile Rules
compile Exchange
error=0
compile Triples || error=1
compile Induction || error=1
compile Certificate
compile Three || error=1
if [[ $error != 0 ]]; then exit 1; fi
"$bin/leanchecker" Certificate
echo "Rank-three propositional proof replayed"
