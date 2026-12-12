#!/usr/bin/env python3
"""Validate juiciest subfolders. Guards survive python3 -O."""
import json, pathlib, sys
root = pathlib.Path(__file__).resolve().parent.parent
probs = sorted(p for p in (root/"problems").iterdir() if p.is_dir() and p.name[0].isdigit())
def check(cond, msg):
    if not cond: print("FAIL", msg); sys.exit(1)
check(len(probs) == 20, f"expected 20 folders got {len(probs)}")
ranks = []
for p in probs:
    check((p/"README.md").exists(), f"{p} README")
    st = json.loads((p/"status.json").read_text())
    check(st["label"] in ("CLAIM","OPEN"), f"{p} label")
    check(f"{st['rank']:03d}-" == p.name[:4], f"{p} rank prefix")
    ranks.append(st["rank"])
check(len(set(ranks)) == 20, "unique ranks")
check({7,9,22,45,51,69,129} <= set(ranks), "claim-kill tier present")
lean = (root/"problems/lean/ElementaryStatements.lean").read_text()
check("sorry" not in lean and "admit" not in lean, "no sorry/admit in Lean core")
# falsifier control: a CLAIM folder must never say KILLED/PURE as label
for p in probs:
    st = json.loads((p/"status.json").read_text())
    check(st["label"] not in ("KILLED","PURE"), "no premature kill label")
print(f"PASS 20 folders ranks={sorted(ranks)}")
