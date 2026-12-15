#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clone_exact() {
  git -c advice.detachedHead=false clone --filter=blob:none --no-checkout "$1" "$tmp/donor"
  git -C "$tmp/donor" fetch --depth=1 origin "$2"
  git -C "$tmp/donor" checkout --detach "$2"
  test "$(git -C "$tmp/donor" rev-parse HEAD)" = "$2"
}
case "${1:-}" in
  104)
    clone_exact https://github.com/isitsolved/lean-receipts.git 010b9a2bc2f78edeb3825e9e8e95a0bff90f78af
    cd "$tmp/donor/receipts/e7d95638fb12-erdos104-lake-solution/project"
    grep -F '9097e2f90e66d2f6244209cb1c07f7120d17ec53' lakefile.toml
    lake exe cache get
    lake build Proof104
    cp "$here/Audit104.lean" ./IndependentAudit104.lean
    lake env lean IndependentAudit104.lean | tee "$tmp/axioms.log"
    python3 "$here/axioms.py" "$tmp/axioms.log" audit104 audit104OMA Erdos104.solution OMA.solution Erdos104.candidate104
    ;;
  571)
    clone_exact https://github.com/tadamcz/erdos571.git 99b6bebd70f9595214790f639feda07eda2f92b9
    cd "$tmp/donor"
    lake exe cache get
    lake build Solution
    cp "$here/Audit571.lean" ./IndependentAudit571.lean
    lake env lean IndependentAudit571.lean | tee "$tmp/axioms.log"
    python3 "$here/axioms.py" "$tmp/axioms.log" audit571 Erdos571.erdos_571 UniversalHubModels.transform UniversalHubModels.all_models RootedUpperModels.realization
    bash scripts/verify-comparator.sh
    ;;
  *) echo "usage: replay.sh 104|571" >&2; exit 2;;
esac
