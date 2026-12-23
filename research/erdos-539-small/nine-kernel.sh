#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$LEAN_PATH:$PWD"
: > nine-audit.log
for mod in Erdos539 EightSpine NineCatalog NineSearch NineActual NineCertBase NineFinish; do
  lean -DwarningAsError=true -o "$mod.olean" "$PWD/$mod.lean" | tee -a nine-audit.log
done
# Each shard kernel-checks that its stored successor lists cover every computed child.
seq 0 23 | xargs -P3 -I{} bash -c 'set -e; lean -DwarningAsError=true -o "NineCert{}.olean" "NineCert{}.lean" > "NineCert{}.log" 2>&1; cat "NineCert{}.log"'
cat NineCert[0-9]*.log >> nine-audit.log
lean -DwarningAsError=true -o NineComplete.olean NineComplete.lean | tee -a nine-audit.log
python3 - <<'PY'
import re
lines=[line for line in open("nine-audit.log") if "depends on axioms" in line]
assert len(lines)>=27
for line in lines:
    axioms=set(re.search(r'\[([^\]]*)\]',line).group(1).split(', '))
    assert axioms <= {'propext','choice','Classical.choice','Quot.sound'}, line
for ep in ['nine_shadow_bound','nine_exact_positive','nine_exact']:
    assert any('.'+ep+"' depends" in line for line in lines)
print(f"{len(lines)} transitive axiom audits accepted")
PY
for mod in Erdos539 EightSpine NineCatalog NineSearch NineActual NineCertBase NineFinish $(seq -f 'NineCert%g' 0 23) NineComplete; do
  echo "Independent replay: $mod"
  leanchecker "$mod"
done
python3 audit_nine.py
python3 -O audit_nine.py
cat > BadNine.lean <<'BAD'
import NineComplete
open Erdos539Small Erdos539Nine
set_option maxRecDepth 10000 in
example : 9 ≤ (cofactorSet ({2,3,4,6,9,12,18,27,81}:Finset ℕ)).card := by decide
BAD
if lean -DwarningAsError=true BadNine.lean > bad-nine.log 2>&1; then
  echo 'False nine-point bound unexpectedly accepted'; exit 1
fi
grep -E 'is false|decide.*failed|tactic.*decide|Tactic.*decide' bad-nine.log
cat > BadTree.lean <<'BAD'
import NineCertBase
open Erdos539Nine
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
example : checkNode ⟨0,initial,[]⟩ = true := by decide +kernel
BAD
if lean -DwarningAsError=true BadTree.lean > bad-tree.log 2>&1; then
  echo 'Missing root children unexpectedly accepted'; exit 1
fi
grep -E 'is false|decide.*failed|tactic.*decide|Tactic.*decide' bad-tree.log

# Exact ten-point sequel and conditional eleven-point spine.
: > ten-eleven-audit.log
for mod in TenExact DeletionResilience ElevenSpine ElevenSearch ElevenActual ElevenCertBase ElevenFinish TransversalResilience ElevenDeletionCode DefectResilience; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee -a ten-eleven-audit.log
  echo "Independent replay: $mod"
  leanchecker "$mod"
done
python3 - <<'PY'
import re
rows=[line for line in open("ten-eleven-audit.log") if "depends on axioms" in line]
if len(rows)!=22:
    raise RuntimeError("Incomplete named theorem audit")
for row in rows:
    axioms=set(re.search(r'\[([^\]]*)\]',row).group(1).split(', '))
    if not axioms <= {'propext','choice','Classical.choice','Quot.sound'}:
        raise RuntimeError(row)
print(f"{len(rows)} ten/eleven spine transitive audits accepted")
PY

# Closed eleven-point certificate; requires the core above.
: > eleven-audit.log
seq 0 23 | xargs -P3 -I{} bash -c 'set -e; lean -DwarningAsError=true -o "ElevenCert{}.olean" "ElevenCert{}.lean" > "ElevenCert{}.log" 2>&1; cat "ElevenCert{}.log"'
cat ElevenCert[0-9]*.log >> eleven-audit.log
lean -DwarningAsError=true -o ElevenComplete.olean ElevenComplete.lean | tee -a eleven-audit.log
python3 - <<'PY'
import re
rows=[line for line in open("eleven-audit.log") if "depends on axioms" in line]
assert len(rows)==27
for row in rows:
    axioms=set(re.search(r'\[([^\]]*)\]',row).group(1).split(', '))
    assert axioms <= {'propext','choice','Classical.choice','Quot.sound'},row
print("27 eleven-point certificate and endpoint axiom audits accepted")
PY
for mod in $(seq -f 'ElevenCert%g' 0 23) ElevenComplete; do
  echo "Independent replay: $mod"
  leanchecker "$mod"
done
python3 audit_eleven.py
python3 -O audit_eleven.py
cat > BadEleven.lean <<'BAD'
import ElevenComplete
open Erdos539Small Erdos539Eleven
set_option maxRecDepth 10000 in
example : 10 ≤ (cofactorSet ({2,4,6,9,12,18,27,36,54,81,162}:Finset ℕ)).card := by decide
BAD
if lean -DwarningAsError=true BadEleven.lean > bad-eleven.log 2>&1; then
  echo 'False eleven-point bound unexpectedly accepted'; exit 1
fi
grep -E 'is false|decide.*failed|tactic.*decide|Tactic.*decide' bad-eleven.log
cat > BadElevenTree.lean <<'BAD'
import ElevenCertBase
open Erdos539Eleven
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
example : checkNode ⟨0,initial,[]⟩ = true := by decide +kernel
BAD
if lean -DwarningAsError=true BadElevenTree.lean > bad-eleven-tree.log 2>&1; then
  echo 'Missing root children unexpectedly accepted'; exit 1
fi
grep -E 'is false|decide.*failed|tactic.*decide|Tactic.*decide' bad-eleven-tree.log
