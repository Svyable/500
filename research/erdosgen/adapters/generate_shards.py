#!/usr/bin/env python3
"""Untrusted exporter: deterministic full coverage of the existing packed certificate."""
from pathlib import Path
import hashlib, json
from pack_storedok_probe import load_cert, pack, check

here = Path(__file__).resolve().parent
out = here / "Shards"
out.mkdir(exist_ok=True)
vars_, S, P, M = load_cert()
v = [pack(e) for e in vars_]
pow25 = [25**i for i in range(8)]
def rows():
    for lo,k,w in S:
        check(0 <= lo < len(v) and 0 <= k < 8 and w > 0, "shift record")
        yield (0,v[lo]+pow25[k],v[lo],0,w)
    for c,w in P:
        check(0 <= c < len(v) and w > 0, "pair record")
        yield (1,v[c],0,0,w)
    for a,b,c,w in M:
        check(all(0 <= i < len(v) for i in (a,b,c)) and w > 0, "matching record")
        yield (2,v[a],v[b],v[c],w)

def write(i, chunk):
    name = f"chunk{i:03d}"
    # Keep logical 3000-row coverage, but use smaller kernel proof obligations.
    # A 3000-row mixed chunk exhausted the local runner; 250 rows bound the
    # peak reduction size while the append proof still checks every row.
    parts = [chunk[j:j+250] for j in range(0,len(chunk),250)]
    body = ("module\npublic import ShardComposition\n@[expose] public section\n"
            "namespace ProofAtlas500.MatchingR8Verifier\n"
            "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n")
    pn = []
    for j,part in enumerate(parts):
        q = f"{name}part{j:02d}"
        pn.append(q)
        body += (f"def {q} : List PackedRow :=\n  [" +
                 ",\n   ".join(str(r).replace(" ","") for r in part) + "]\n"
                 f"theorem {q}_ok : {q}.all packedRowOKB = true := by decide +kernel\n")
    body += f"def {name} : List PackedRow := " + " ++ ".join(pn) + "\n"
    body += (f"theorem {name}_ok : {name}.all packedRowOKB = true := by\n"
             f"  simp only [{name}, List.all_append, Bool.true_and, " +
             ", ".join(q+"_ok" for q in pn) + "]\n"
             f"theorem {name}_length : {name}.length = {len(chunk)} := by rfl\n"
             f"#print axioms {name}_ok\nend ProofAtlas500.MatchingR8Verifier\n")
    p = out / f"C{i:03d}.lean"
    p.write_text(body)
    return {"id":i, "rows":len(chunk), "sha256":hashlib.sha256(p.read_bytes()).hexdigest()}

manifest = []
chunk = []
for row in rows():
    chunk.append(row)
    if len(chunk) == 3000:
        manifest.append(write(len(manifest),chunk))
        chunk = []
if chunk:
    manifest.append(write(len(manifest),chunk))
check(len(manifest)==639 and sum(x["rows"] for x in manifest)==1915570, "full coverage")
check(all(x["rows"]==3000 for x in manifest[:-1]) and manifest[-1]["rows"]==1570, "shard length")
body = "module\n" + "\n".join(f"public import Shards.C{i:03d}" for i in range(639)) + "\n@[expose] public section"
names = [f"chunk{i:03d}" for i in range(639)]
body += "\nnamespace ProofAtlas500.MatchingR8Verifier\n"
body += "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n"
body += "def allChunks : List (List PackedRow) := [" + ",".join(names) + "]\n"
body += "theorem allChunks_ok : allChunks.all (fun c => c.all packedRowOKB) = true := by\n"
body += "  simp only [allChunks, List.all_cons, List.all_nil, Bool.true_and, " + ", ".join(n+"_ok" for n in names) + "]\n"
body += "theorem allChunks_count : allChunks.length = 639 := by rfl\n"
body += "theorem fullStoredOK : ∀ s ∈ allChunks.flatten.map decodePackedRow, StoredOK s :=\n  storedOK_list_shards allChunks allChunks_ok\n"
body += "#print axioms fullStoredOK\nend ProofAtlas500.MatchingR8Verifier\n"
(here/"AllChunks.lean").write_text(body)
(here/"shards_manifest.json").write_text(json.dumps({"sha256_source":hashlib.sha256((here/"cert_full.bin.gz").read_bytes()).hexdigest(),"shards":manifest}, indent=2)+"\n")
print("generated",len(manifest),"shards;",sum(x["rows"] for x in manifest),"rows")
