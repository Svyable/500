#!/usr/bin/env bash
# This is a proposed independent replay recipe. Not run during source preparation.
set -euo pipefail
if [[ "${1:-}" != "--execute" ]]; then
  echo "Explicit --execute required: this builds 186 donor modules and the native FC leaf."
  exit 2
fi
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
work="$(mktemp -d)"
echo "Audit workspace: $work (kept for log inspection)"
command -v lake >/dev/null
command -v leanchecker >/dev/null
cp "$root/"{Xue661Challenge.lean,Xue661Solution.lean,NativeFC.lean,lakefile.toml,lake-manifest.json,lean-toolchain,comparator.json} "$work/"
mkdir -p "$work/.lake/packages"
(cd "$work" && lean --version | grep -F 'version 4.36.0')

donor="$work/.lake/packages/conjectures"
donor_url="https://github.com/CGandGameEngineLearner/goldbach-proofs.git"
donor_sha="8903271b625a0c6b0948152ea37248092a29ea9c"
git clone --filter=blob:none --depth=1 --no-checkout "$donor_url" "$donor"
git -C "$donor" fetch --depth=1 --filter=blob:none origin "$donor_sha"
# Materialize only the audited import closure and project metadata, not the full platform.
python3 - "$root/donor-closure.json" <<'PY' | git -C "$donor" sparse-checkout set --no-cone --stdin
import json, sys
m=json.load(open(sys.argv[1]))
for p in ["LICENSE", "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"]:
    print("/"+p)
for entry in m["import_order"]:
    print("/"+entry["path"])
PY
git -C "$donor" checkout --detach "$donor_sha"
python3 - "$root/donor-closure.json" "$donor" <<'PY'
import json, subprocess, sys
from pathlib import Path
m=json.load(open(sys.argv[1])); d=Path(sys.argv[2])
assert subprocess.check_output(["git","-C",str(d),"rev-parse","HEAD"],text=True).strip()==m["source_commit"]
assert len(m["import_order"])==m["module_count"]==186
seen=set()
for e in m["import_order"]:
    assert all(x in seen for x in e["local_imports"]),e["module"]
    assert e["module"] not in seen
    seen.add(e["module"])
    p=d/e["path"]
    assert p.is_file()
    b=subprocess.check_output(["git","hash-object",str(p)],text=True).strip()
    assert b==e["git_blob"],(p,b,e["git_blob"])
for path, key in [("LICENSE","license_git_blob"),("lean/lean-toolchain","lean_toolchain_blob"),
                 ("lean/lakefile.toml","lakefile_blob"),("lean/lake-manifest.json","lake_manifest_blob")]:
    b=subprocess.check_output(["git","hash-object",str(d/path)],text=True).strip()
    assert b==m[key],(path,b,m[key])
print("Verified 186 exact donor source blobs and four metadata blobs")
PY

cd "$work"
# Full Mathlib import is unavoidable in the frozen donor; the only project build
# requested here is the single solution root and its exact reachable dependencies.
lake exe cache get Mathlib
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
# Compile the exact donor root independently, before any adapter can fail.
# The legacy donor requires ordinary (non-module) importers.
lake build '@conjectures/+Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb:olean'
echo "Stage A: exact frozen donor root built"
cat > DonorAudit.lean <<'EOF'
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb
#print axioms Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb
#print axioms Erdos89.refute_661
EOF
lake env lean DonorAudit.lean | tee donor-audit.log
python3 - donor-audit.log <<'PY'
import re,sys
s=open(sys.argv[1]).read()
groups=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
assert len(groups)+s.count("does not depend on any axioms")==2,s
for g in groups:
    assert set(map(str.strip,g.split(','))) <= {"propext","Classical.choice","Quot.sound"},g
PY
echo "Stage B: two original donor axiom audits passed"
lake build Xue661Solution
lake env lean -DwarningAsError=true Xue661Solution.lean
cat > SolutionAudit.lean <<'EOF'
import Xue661Solution
#print axioms Xue661Audit.negativeMain
EOF
lake env lean SolutionAudit.lean | tee solution-audit.log
python3 - solution-audit.log <<'PY'
import re,sys
s=open(sys.argv[1]).read()
groups=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
assert len(groups)+s.count("does not depend on any axioms")==1,s
for g in groups:
    assert set(map(str.strip,g.split(','))) <= {"propext","Classical.choice","Quot.sound"},g
PY
echo "Stage C: unfolded solution wrapper strict compile and audit passed"
lake env leanchecker --fresh -v Xue661Solution
echo "Stage D: donor + solution wrapper independently replayed; no Palomar or Comparator acceptance asserted."
# Challenge remains intentionally unproved and separate. It is not needed by
# either verification root and must never be imported into either proof.
wrapper_path="$(lake env printenv LEAN_PATH)"

# Native FC comparison uses the actual pinned definition file, not a duplicate copy.
fc="$work/fc"
fc_sha="384a0d0e79b08027ae992a3feda8fa75c794806a"
git clone --filter=blob:none --depth=1 --no-checkout \
  https://github.com/google-deepmind/formal-conjectures.git "$fc"
git -C "$fc" fetch --depth=1 --filter=blob:none origin "$fc_sha"
printf '%s\n' /lean-toolchain /lakefile.toml /lake-manifest.json /FormalConjecturesUtil.lean \
  /FormalConjecturesUtil/ /FormalConjecturesForMathlib/ /FormalConjecturesForMathlib.lean \
  /FormalConjectures/ErdosProblems/661.lean |
  git -C "$fc" sparse-checkout set --no-cone --stdin
git -C "$fc" checkout --detach "$fc_sha"
test "$(git -C "$fc" rev-parse HEAD)" = "$fc_sha"
test "$(git -C "$fc" hash-object FormalConjectures/ErdosProblems/661.lean)" = a0c0574f653fee800a3e32dbaa2edc9f081519bf
test "$(git -C "$fc" hash-object lean-toolchain)" = 00f848359b1cdaf7c12cd6b7acc5b4364752e154
test "$(git -C "$fc" hash-object lake-manifest.json)" = 0abd83005cf5132a532f8f8b5b175c9e16d4a01c
test "$(git -C "$fc" hash-object lakefile.toml)" = 06e5e817656d6a08ccf652cac4d9d0175558cafe
test "$(git -C "$fc" hash-object FormalConjecturesUtil.lean)" = 3ef5aa095bc3148f063574f108e2d42f51513ff7

# Share only the exact common pinned packages (FC adds TauCeti).
mkdir -p "$fc/.lake/packages"
for name in mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries Cli; do
  ln -s "$work/.lake/packages/$name" "$fc/.lake/packages/$name"
done
(
  cd "$fc"
  lake build 'FormalConjectures.ErdosProblems.«661»'
)
fc_path="$(cd "$fc" && lake env printenv LEAN_PATH)"
# Both paths resolve the same Mathlib commits; native FC's unrelated sorry declarations
# must not enter the new target's axiom dependencies.
export LEAN_PATH="$work:$fc_path:$wrapper_path"
lean -DwarningAsError=true -o NativeFC.olean NativeFC.lean
cat > FCAudit.lean <<'EOF'
import NativeFC
#print axioms Xue661Audit.minimum_matches
#print axioms Xue661Audit.native_main_negative
#print axioms Xue661Audit.native_via_donor_minimum
EOF
lean FCAudit.lean | tee fc-audit.log
python3 - fc-audit.log <<'PY'
import re,sys
s=open(sys.argv[1]).read()
groups=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
assert len(groups)+s.count("does not depend on any axioms")==3,s
for g in groups:
    assert set(map(str.strip,g.split(','))) <= {"propext","Classical.choice","Quot.sound"},g
PY
echo "Stage E: exact native FC strict compile and three axiom audits passed"
leanchecker --fresh -v NativeFC
echo "Exact native FC comparison independently replayed; scope is only the main negation."
