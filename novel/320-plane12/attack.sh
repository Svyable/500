#!/usr/bin/env bash
# Run with lake env bash attack.sh, or from subplanes.sh with a fresh Subplanes.olean.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$LEAN_PATH"
if [[ "${1-}" != --built-base ]]; then
  lean -DwarningAsError=true -o "$work/Subplanes.olean" Subplanes.lean
fi
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' \
    Completion.lean Six.lean Spread.lean Five.lean Survivors.lean Parity.lean Witness.lean ExactEight.lean; then exit 1; fi
for module in Completion Six Spread Five Survivors Parity Witness ExactEight; do
  lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean" | tee -a "$work/log"
  leanchecker --verbose "$module"
done
for name in ArcFamily.{power_sums,four_limit,nine_spectrum,extension_size,extension_meets,extension_new,extension_free,five_spectrum,matching,pair_balance_general,pair_balance,meets_four,two_or_three} \
    odd_obstruction Eight.{pair_data,no_spread,exampleDesign,selected_eight,no_pair_extension,no_ambient,all_eight,eight_witness} \
    Five.{reject0,reject1,exclusion,four} \
    Design.{spread_size,spread_flat,seven_free,four_of_exclusion,nine_completion,no_exact_nine,ambient_extension,five_of_exclusion}; do
  grep -Fxq "'ProofAtlas500.Plane12.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
echo "All 34 completion, spread and witness axiom checks passed."
python3 -O eight.py
g++ -std=c++20 -Wall -Wextra -Werror -O3 six_search.cpp -o "$work/six_search"
"$work/six_search"
if [[ "${RAW_COUNT:-0}" == 1 ]]; then "$work/six_search" --raw-count; fi

g++ -std=c++20 -Wall -Wextra -Werror -O3 five_search.cpp -o "$work/five_search"
"$work/five_search" | python3 -O check_five.py
if [[ "${RAW_COUNT:-0}" == 1 ]]; then "$work/five_search" --count; fi

bash local_eight.sh --built-parity
