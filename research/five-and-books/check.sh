#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Five Books; do
  if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$m.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
  echo "Replayed $m"
done
for n in Five.projections Five.kakeya Five.one_block Five.works_of_pow_le Books.survives Books.conservation Books.forced_singles; do
  grep -Fx "'$n' depends on axioms: [propext, Classical.choice, Quot.sound]" "${n%%.*}.log"
done
sed 's/a q.2.1 + 4 \* b q.2.1/a q.2.1 + 3 * b q.2.1/;s/I 4/I 3/g' Five.lean > Mutant.lean
if lean Mutant.lean > mutant.log 2>&1; then exit 1; fi
grep -i 'linarith failed' mutant.log
