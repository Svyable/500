#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
if grep -En '\b(sorry|admit|native_decide|axiom)\b' Goldberg.lean Replacement/*.lean Replace.lean; then exit 1; fi
for file in Goldberg Replacement/Base Replacement/Case{0..10}; do
  lean -j1 -s32768 -o "$file.olean" "$file.lean"
done
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean -j1 -s32768 Replace.lean | tee "$log"
python3 - "$log" <<'PY'
import re, sys
s=open(sys.argv[1]).read()
m=re.search(r"'ProofAtlas500.Heilbronn.global_replacement' depends on axioms: \[([^\]]*)\]",s)
if not m or set(m[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
    raise SystemExit("Missing or unexpected axiom report")
PY
