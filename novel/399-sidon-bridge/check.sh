#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

python3 verify.py
python3 -O verify.py

g++ -std=c++17 -O3 -Wall -Wextra -Werror search.cpp -o "$work/search"
"$work/search" 5 3 > "$work/search.out" 2> "$work/search.err"
grep -q '^BEST B=' "$work/search.out"
cat "$work/search.out"

if grep -nE '\b(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler)\b|^[[:space:]]*axiom\b' SidonBridge.lean; then
  exit 1
fi
lean --version
lean -DwarningAsError=true SidonBridge.lean | tee "$work/lean.log"
python3 - "$work/lean.log" <<'PY'
import re, sys
from pathlib import Path
report = Path(sys.argv[1]).read_text()
names = ["two_badCount_le","seed31_signed","code32far_badCount",
         "code32far_disjoint_seed","tetra9_signed","in_subspace_V",
         "seed31_not_sidon","partition_bound","extraction_bound",
         "dissociated_partition_lower","rate_claim_no_t10_plug",
         "sdp_promotion_arithmetic"]
allowed = {"propext","Classical.choice","Quot.sound"}
for name in names:
    q = f"'SidonBridge399.{name}'"
    m = re.search(re.escape(q) + r" depends on axioms: \[([^\]]*)\]", report)
    if m:
        axioms = set(filter(None, map(str.strip, m.group(1).split(","))))
        if not axioms <= allowed:
            raise SystemExit(f"FAIL axioms {q}: {axioms}")
    elif q + " does not depend on any axioms" not in report:
        raise SystemExit(f"FAIL missing axiom report for {q}")
print(f"Passed {len(names)} named transitive axiom checks.")
PY
echo "All sidon-bridge checks passed; exit 0"
