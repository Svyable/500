#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/../../.." && pwd)
math=$(cd "${1:?pinned mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/turan" "$tmp/matching"
export OUT="$tmp/turan"
cp "$here/../Spine.lean" "$here/TuranComposition.lean" "$OUT/"
cp "$repo/research/erdos-713-adapter/Erdos713Adapter.lean" "$OUT/"
test "$(sha256sum "$OUT/Erdos713Adapter.lean" | cut -d' ' -f1)" = "92862cc7cf32b934ece0c68cc46279c7a16610cd5ab4d05bf639737f3da85534"
(cd "$math"; lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$OUT:$LEAN_PATH"; cd "$OUT"
  for f in Spine Erdos713Adapter TuranComposition; do
    lean -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
    leanchecker -v "$f"
  done
')
python3 "$here/prepare_matching.py" "$repo" "$tmp/matching"
cd "$tmp/matching"
export LEAN_PATH="$PWD"
python3 -O generate_shards.py
test "$(sha256sum shards_manifest.json | cut -d' ' -f1)" = "0f36fdcc0f5b7f382a4e600f7d8529f02e5e1e658218a5f2325d1684ead9c6d3"
for f in Verifier ShardComposition; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  leanchecker -v "$f"
done
for i in 000 399 638; do
  lean -DwarningAsError=true -o "Shards/C$i.olean" "Shards/C$i.lean" | tee "Shards/C$i.log"
  leanchecker -v "Shards.C$i"
done
cat > Pilot.lean <<'LEAN'
module
public import Shards.C000
public import Shards.C399
public import Shards.C638
@[expose] public section
namespace ProofAtlas500.MatchingR8Verifier
def pilotChunks : List (List PackedRow) := [chunk000,chunk399,chunk638]
theorem pilotChunks_ok : pilotChunks.all (fun c => c.all packedRowOKB) = true := by
  simp only [pilotChunks, List.all_cons, List.all_nil, Bool.true_and, chunk000_ok, chunk399_ok, chunk638_ok]
theorem pilotStoredOK : ∀ s ∈ pilotChunks.flatten.map decodePackedRow, StoredOK s :=
  storedOK_list_shards pilotChunks pilotChunks_ok
#print axioms pilotStoredOK
end ProofAtlas500.MatchingR8Verifier
LEAN
lean -DwarningAsError=true -o Pilot.olean Pilot.lean | tee Pilot.log
leanchecker -v Pilot
cat > BadChunk.lean <<'LEAN'
import ShardComposition
open ProofAtlas500.MatchingR8Verifier
example : packedRowOKB (0, 0, 0, 0, 0) = true := by decide +kernel
LEAN
set +e
timeout 120 lean -DwarningAsError=true BadChunk.lean > BadChunk.log 2>&1
rc=$?
set -e
test "$rc" = 1
grep -F 'proved that the proposition' BadChunk.log
python3 - "$OUT" <<'PY'
import re,sys
from pathlib import Path
targets = {
 "ErdosGen.refutes_of_verified_turan_witness",
 "ErdosGen.no_turan_witness_if_partsII",
 "ProofAtlas500.MatchingR8Verifier.storedOK_shards",
 "ProofAtlas500.MatchingR8Verifier.bounded_from_shards",
 "ProofAtlas500.MatchingR8Verifier.storedOK_list_shards",
 "ProofAtlas500.MatchingR8Verifier.bounded_from_list_shards",
 "ProofAtlas500.MatchingR8Verifier.chunk000_ok",
 "ProofAtlas500.MatchingR8Verifier.chunk399_ok",
 "ProofAtlas500.MatchingR8Verifier.chunk638_ok",
 "ProofAtlas500.MatchingR8Verifier.pilotStoredOK"
}
files = [Path(sys.argv[1])/"TuranComposition.log", Path("ShardComposition.log"), Path("Pilot.log")] + list(Path("Shards").glob("*.log"))
found = set()
for file in files:
 for name,axioms in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", file.read_text()):
  if name in targets:
   if not set(filter(None,(x.strip() for x in axioms.split(",")))) <= {"propext","Classical.choice","Quot.sound"}:
    raise SystemExit("nonstandard axioms: "+name)
   found.add(name)
if found != targets:
 raise SystemExit("missing audits: "+str(targets-found))
print("All ten target declarations audited.")
PY
