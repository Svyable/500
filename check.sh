#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version | grep -F 'version 4.36.0'
mapfile -t sources < <(find . -maxdepth 1 -name '*.lean' ! -name Challenge.lean | sort)
test "${#sources[@]}" = 39
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|ofReduceBool|trustCompiler)\b' "${sources[@]}"; then exit 1; fi
if [[ "${1:-}" != --offline ]]; then
  mapfile -t deps < <(awk '/^public import Mathlib\./ {print $3}' *.lean | sort -u)
  lake exe cache get "${deps[@]}"
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lake build Challenge
lake --wfail build Solution
lake env bash <<'REPLAY'
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
names=(PrimeRota.rota PrimeRota.prime_add_one PrimeRota.Two.no_lookahead
       RotaBasisConjecture.rota_basis_conjecture.variants.prime_add_one
       RotaBasisConjecture.rota_basis_conjecture.variants.online_prime_add_one)
{
  echo 'import Solution'
  for n in "${names[@]}"; do echo "#print axioms $n"; done
} > "$work/Audit.lean"
lean -DwarningAsError=true "$work/Audit.lean" | tee "$work/log"
python3 - "$work/log" "${names[@]}" <<'PYTHON'
import pathlib, sys
actual = pathlib.Path(sys.argv[1]).read_text().split()
expected = " ".join(
    f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    for name in sys.argv[2:]
).split()
if actual != expected:
    raise SystemExit("Unexpected axiom list or missing theorem")
PYTHON
leanexport Solution -- "${names[@]}" > "$work/terms.jsonl"
leanchecker --from-export "$work/terms.jsonl"
lean4lean --import "$work/terms.jsonl"
REPLAY
