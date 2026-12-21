#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for file in PathTwins CutSum Amplify Tower AllDepths Book ExactEvaluation PathCuts; do
  lean -j1 -o "$out/$file.olean" "$file.lean" | tee "$out/$file.log"
done
for decl in exponential amplify quadratic towerForests counterexample allDepths Book.towerStep Book.closed_exact_order Book.first_nonzero_of_eval5 cutTwins; do
  grep -h "'PathTwins.$decl' " "$out"/*.log | grep -Eq "(does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$"
done
python3 evaluate.py
python3 path_twins.py
