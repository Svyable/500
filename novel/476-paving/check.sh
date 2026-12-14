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
lake exe cache get Mathlib.Data.Finset.Max Mathlib.Combinatorics.Matroid.Basic Mathlib.Tactic.FinCases Mathlib.Tactic.Tauto Mathlib.Tactic.Convert Mathlib.Data.Fintype.EquivFin
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
compile Rules
compile Exchange
compile Triples
compile Induction
compile Certificate
compile Three
compile RotaPaving
compile Lists
compile Reverse
compile Both
names=(Paving.unblocked Paving.base_three Paving.layouts Paving.geelen_humphries Paving.rota_paving Paving.rota_six Paving.scheduled Paving.list_rota Paving.separated_layouts Paving.reverse_list_rota Paving.both_list_rota)
cat "$out"/*.log > "$out/audit.txt"
for name in "${names[@]}"; do
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt"
done
mods=(Rules Certificate Exchange Triples Induction Three RotaPaving Lists Reverse Both)
for mod in "${mods[@]}"; do
  echo "Replaying $mod"
  "$bin/leanchecker" "$mod"
done
echo "Kernel replay passed"
"$bin/leanexport" "${mods[@]}" -- "${names[@]}" > "$out/deps.jsonl"
test -s "$out/deps.jsonl"
"$bin/leanchecker" --from-export "$out/deps.jsonl"
"$bin/lean4lean" --import "$out/deps.jsonl"
echo "Lean4Lean replay passed"
