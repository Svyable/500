#!/usr/bin/env bash
# Proposed reproducible verification, not yet executed.
set -euo pipefail
mode="${1:-}"
case "$mode" in --mckenna|--fc) ;; *) echo 'Specify --mckenna or --fc explicitly'; exit 2;; esac
root="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
echo "Isolated workspace: $work"
clone_sparse() {
  local url="$1" rev="$2" dir="$3"
  shift 3
  git clone --filter=blob:none --depth=1 --no-checkout "$url" "$dir"
  git -C "$dir" fetch --depth=1 --filter=blob:none origin "$rev"
  printf '/%s\n' "$@" | git -C "$dir" sparse-checkout set --no-cone --stdin
  git -C "$dir" checkout --detach "$rev"
  test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
}
verify_blobs() {
  python3 - "$root/provenance.json" "$1" "$2" <<'PY'
import json, pathlib, subprocess,sys
p=json.load(open(sys.argv[1]))["author_credit"][sys.argv[2]]
d=pathlib.Path(sys.argv[3])
files=p.get("files",p.get("metadata",{}))
files.update({x["path"]:x["blob"] for x in p.get("closure",[])})
for path, expected in files.items():
    assert subprocess.check_output(["git","hash-object",str(d/path)],text=True).strip()==expected,path
assert subprocess.check_output(["git","-C",str(d),"rev-parse","HEAD"],text=True).strip()==p["commit"]
print("All",len(files),"pinned blobs checked",sys.argv[2])
PY
}
audit() {
  local log="$1" count="$2"
  shift 2
  lake env lean "$@" | tee "$log"
  python3 - "$log" "$count" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
groups=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text)
assert len(groups)+text.count("does not depend on any axioms")==int(sys.argv[2]),text
for group in groups:
    assert {x.strip() for x in group.split(",")} <= {"propext","Classical.choice","Quot.sound"},group
PY
}
if [[ "$mode" == --mckenna ]]; then
  clone_sparse https://github.com/mysticflounder/erdos-112.git \
    31dce0cbba797ee93a64d229b9573e3f4f7233cd "$work/mc" \
    Erdos112/Main.lean comparator/Headline/Challenge.lean LICENSE lean-toolchain lakefile.toml lake-manifest.json
  verify_blobs mckenna "$work/mc"
  mapfile -t paths < <(python3 - "$root/provenance.json" <<'PY'
import json,sys
for x in json.load(open(sys.argv[1]))["author_credit"]["dahia"]["closure"]:
    print(x["path"])
PY
  )
  test "${#paths[@]}" = 5
  clone_sparse https://github.com/gdahia/MulticolourRamsey.git \
    4b27456a58120aa45fb6597857b763de37601462 "$work/dahia" \
    "${paths[@]}" LICENSE lean-toolchain lakefile.toml lake-manifest.json
  verify_blobs dahia "$work/dahia"
  mkdir -p "$work/build/Erdos112"
  cp "$work/mc/Erdos112/Main.lean" "$work/build/Erdos112/"
  cp "$work/mc/"{lean-toolchain,lake-manifest.json} "$work/build/"
  cp "$work/mc/LICENSE" "$work/build/LICENSE.McKenna"
  cp "$work/dahia/LICENSE" "$work/build/LICENSE.Dahia"
  cp "$root/lakefile-bridge.toml" "$work/build/lakefile.toml"
  cp "$root/"{BridgeCommon112.lean,BridgeMcKenna112.lean} "$work/build/"
  for path in "${paths[@]}"; do
    mkdir -p "$work/build/$(dirname "$path")"
    cp "$work/dahia/$path" "$work/build/$path"
    cmp "$work/dahia/$path" "$work/build/$path"
  done
  cd "$work/build"
  lean --version | grep -F 'version 4.37.0,'
  # The frozen McKenna source imports all Mathlib.
  lake exe cache get Mathlib
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = b19a33db3379b26e9dd8e640ee93c4f0548fca0a
  lake build +MulticolourRamsey.GeometricLemma
  cat > DonorAudit112.lean <<'EOF'
import MulticolourRamsey.GeometricLemma
#print axioms MulticolourRamsey.exists_beta_mul_exp_le_sum_dotProduct_ge
EOF
  audit donor-audit.log 1 DonorAudit112.lean
  lake build BridgeMcKenna112
  lake env lean -DwarningAsError=true BridgeCommon112.lean
  lake env lean -DwarningAsError=true BridgeMcKenna112.lean
  cat > McKennaAudit112.lean <<'EOF'
import BridgeMcKenna112
#print axioms Erdos112.arrows_k
#print axioms Erdos112.theorem_1
#print axioms Erdos112.erdos_112
#print axioms Ramsey112Bridge.property
#print axioms Ramsey112Bridge.ramsey
#print axioms Ramsey112Bridge.geometric
#print axioms Ramsey112Bridge.indep_iff
#print axioms Ramsey112Bridge.tournament_iff
#print axioms Ramsey112Bridge.arrows_iff
#print axioms Ramsey112Bridge.ramsey_eq
#print axioms Ramsey112Bridge.near_diagonal
#print axioms Ramsey112Bridge.diagonal
EOF
  audit mckenna-audit.log 12 McKennaAudit112.lean
  lake env leanchecker --fresh -v BridgeMcKenna112
  echo "Release-toolchain donor and common statement replay completed"
else
  clone_sparse https://github.com/google-deepmind/formal-conjectures.git \
    384a0d0e79b08027ae992a3feda8fa75c794806a "$work/fc" \
    FormalConjectures/ErdosProblems/112.lean FormalConjecturesUtil.lean \
    FormalConjecturesUtil/ FormalConjecturesForMathlib/ FormalConjecturesForMathlib.lean \
    lean-toolchain lakefile.toml lake-manifest.json
  verify_blobs fc "$work/fc"
  cp "$root/"{BridgeCommon112.lean,BridgeNativeFC112.lean} "$work/fc/"
  cd "$work/fc"
  lean --version | grep -F 'version 4.36.0,'
  # FC's frozen utility module imports all Mathlib.
  lake exe cache get Mathlib
  test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  lake build 'FormalConjectures.ErdosProblems.«112»'
  mkdir -p .lake/build/lib/lean
  lake env lean -DwarningAsError=true -o .lake/build/lib/lean/BridgeCommon112.olean BridgeCommon112.lean
  lake env lean -DwarningAsError=true -o .lake/build/lib/lean/BridgeNativeFC112.olean BridgeNativeFC112.lean
  cat > NativeAudit112.lean <<'EOF'
import BridgeNativeFC112
#print axioms Ramsey112Bridge.native_property
#print axioms Ramsey112Bridge.native_ramsey
EOF
  audit native-audit.log 2 NativeAudit112.lean
  lake env leanchecker --fresh -v BridgeNativeFC112
  echo "Native FC statement comparison replay completed"
fi
