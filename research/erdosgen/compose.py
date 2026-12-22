#!/usr/bin/env python3
"""Untrusted search: enumerate simple paths by exact port ID.

Lean, not this script, decides whether a generated path typechecks. Registry
identities only prune the candidate space and carry no mathematical authority.
"""
import json
from pathlib import Path
from itertools import product

root = Path(__file__).resolve().parent
r = json.loads((root / "registry.json").read_text())
ports = r["ports"]
edges = r["edges"]
assert len({e["id"] for e in edges}) == len(edges)
for e in edges:
    assert e["source"] in ports and e["target"] in ports
lines = [
    "import Example460", "namespace ErdosGen.Generated",
    "variable (F G lower : ℕ → ℝ) (C : ℝ)",
    "variable (gap : ∀ n, |F n - G n| ≤ C) (dom : ∀ n, lower n ≤ G n)",
]
matches = 0
pairs = len(edges)**2
for e, f in product(edges, repeat=2):
    if e["target"] != f["source"]:
        continue
    matches += 1
    name = e["id"] + "_to_" + f["id"]
    # Include exactly the hypotheses of both component proofs.
    premises = sorted(set(e["premises"]) | set(f["premises"]))
    lines.append("include " + " ".join(premises) + " in")
    lines.append(f"def {name} : Edge ({ports[e['source']]}) ({ports[f['target']]}) :=")
    lines.append(f"  ({e['decl']}).then ({f['decl']})")
    lines.append(f"#print axioms {name}")
lines.append("end ErdosGen.Generated")
(root / "Generated.lean").write_text("\n".join(lines) + "\n")
print(f"{matches}/{pairs} directed pairs meet typed port IDs, generated {matches} Lean compositions.")
