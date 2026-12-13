#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
for f in rota-parity/RotaParity.lean triff-contact/TriffContact.lean \
         sidon-demand/SidonDemand.lean order12-spectrum/Order12Spectrum.lean \
         zaremba-c57/ZarembaC57.lean; do
  if grep -nE '\b(sorry|admit|native_decide)\b' "$f"; then exit 1; fi
  echo "== $f"
  lean +leanprover/lean4:v4.36.0 -DwarningAsError=true "$f" | tee /tmp/frontier-audit.txt
  if grep -E "depends on axioms" /tmp/frontier-audit.txt | grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]'; then exit 1; fi
done
python3 check_all.py
python3 -O check_all.py
echo "ALL CHECKS PASSED"
