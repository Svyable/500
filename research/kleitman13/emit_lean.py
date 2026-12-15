#!/usr/bin/env python3
"""Produce ordinary-kernel shards from the independently checked upper tree.

No generated Lean theorem contains an admitted proof. The generator and
the Python verifier are not trusted by the generated Lean proof.
"""
from pathlib import Path
from functools import reduce
from collections import OrderedDict
from check import force_out, positions, verify, require
import sys

base = Path(__file__).parent
rows = (base / "certificate.tsv").read_text().splitlines()
verify(rows)
blocks = sorted({int(a) for row in rows for a in row.split()})
global_mask = reduce(int.__or__, map(force_out, blocks), 0)
vertices = [b for b in range(8192) if global_mask >> b & 1]
require(len(vertices) == 492 and vertices[0] == 0, "unexpected support")
index = {b:i for i,b in enumerate(vertices)}
pack = lambda z: sum((1<<i) for i,b in enumerate(vertices) if z>>b&1)
forces = {a:pack(force_out(a)) for a in blocks}
nodes, leaves, parts = OrderedDict(), OrderedDict(), OrderedDict()

def read_tree(it, m):
    p = tuple(map(int, next(it).split()))
    slots = []
    for a in p:
        child = m | forces[a]
        if child.bit_count() > 255:
            slots.append((True, leaves.setdefault(child,len(leaves))))
        else:
            slots.append(read_tree(it, child))
    pi = tuple(index[a] for a in p)
    pn = parts.setdefault(pi, len(parts))
    if m not in nodes:
        nodes[m] = len(nodes), pn, pi, tuple(slots)
    return (False, nodes[m][0])

root = read_tree(iter(rows), 1)
fmt = lambda s:"#[ " + ", ".join(map(str,s)) + " ]"
options = """set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 1000000
"""
outputs = {}
def emit(name, imports, lines):
    s = "".join(f"import {n}\n" for n in imports) + options
    s += "\nnamespace Kleitman13.Data\nopen Mask Concrete\n\n"
    s += "\n".join(lines) + "\nend Kleitman13.Data\n"
    outputs[name] = s

emit("Data", ["ConcreteCore"], [
    f"def xs : Array Nat := {fmt(vertices)}",
    f"def fs : Array Nat := {fmt([forces.get(i,0) for i in vertices])}",
    f"def cs : Array (List Ground) := {fmt(['['+','.join(map(str,positions[i]))+']' for i in vertices])}",
    "abbrev c := code xs",
    "abbrev f := force fs",
    "abbrev χ := legal 123 c",
    "def audit (i : Nat) : Bool :=",
    "  decide (c i < 8192) && decide (i = 491 ∨ c i < c (i+1)) &&",
    "    decide (lookup cs i = coords (c i)) && auditRow fs cs i"])
rowsize = 8
rowmods = []
for start in range(0,492,rowsize):
    sz = min(rowsize,492-start)
    mod = f"Rows{start:04}"
    rowmods.append((mod,start,sz))
    emit(mod, ["Data"], [
        f"theorem row{start} : (List.range' {start} {sz}).all audit = true := by cbv"])
tables = ["theorem rows_verified (i : Fin 492) : audit i.val = true := by"]
for mod,start,sz in rowmods:
    if start+sz < 492:
        tables += [f"  by_cases hi{start} : i.val < {start+sz}",
                   f"  · apply List.all_eq_true.mp row{start}",
                   f"    exact List.mem_range'.mpr ⟨i.val - {start}, by omega, by omega⟩"]
    else:
        tables += [f"  apply List.all_eq_true.mp row{start}",
                   f"  exact List.mem_range'.mpr ⟨i.val - {start}, by omega, by omega⟩"]
tables += [
    "theorem table_verified : Tables 123 c f := by",
    "  apply tables_of_audits (cs := cs) _ _ (by decide +kernel) _ _",
    "  · intro i",
    "    have h := rows_verified i",
    "    simp only [audit, Bool.and_eq_true] at h",
    "    exact of_decide_eq_true h.1.1.1",
    "  · intro i",
    "    have h := rows_verified ⟨i.val, by omega⟩",
    "    simp only [audit, Bool.and_eq_true] at h",
    "    exact (of_decide_eq_true h.1.1.2).resolve_left (by omega)",
    "  · intro i",
    "    have h := rows_verified i",
    "    simp only [audit, Bool.and_eq_true] at h",
    "    exact of_decide_eq_true h.1.2",
    "  · intro i",
    "    have h := rows_verified i",
    "    simp only [audit, Bool.and_eq_true] at h",
    "    exact h.2"]
emit("TablesAudit", ["Data"]+[m for m,_,_ in rowmods], tables)

step = 80
leafmods = []
for start in range(0,len(leaves),step):
    mod = f"Leaves{start:04}"
    leafmods.append(mod)
    L = list(leaves.items())[start:start+step]
    emit(mod, ["Data"], [
        f"theorem leaf{i} : check 123 255 χ f {m} .done = true := by cbv"
        for m,i in L])
stepP=100
partmods=[]
for start in range(0,len(parts),stepP):
    mod = f"Parts{start:04}"
    partmods.append(mod)
    L = list(parts.items())[start:start+stepP]
    emit(mod, ["Data"], [
        f"theorem part{i} : χ {' '.join(map(str,P))} = true := by decide +kernel"
        for P,i in L])

stepN=100
nodemods=[]
for start in range(0,len(nodes),stepN):
    mod = f"Nodes{start:04}"
    nodemods.append(mod)
    L = list(nodes.items())[start:start+stepN]
    need = set()
    body=[]
    for m,(i,p,P,children) in L:
        need.add(partmods[p//stepP])
        def child_node(z):
            leaf,k=z
            if leaf:
                need.add(leafmods[k//step])
                return ".done", f"leaf{k}"
            if k<start: need.add(nodemods[k//stepN])
            return f"node{k}", f"nodePass{k}"
        cc=[child_node(z) for z in children]
        body += [f"def node{i} : Tree := .split {' '.join(map(str,P))} {' '.join(x for x,_ in cc)}",
            f"theorem nodePass{i} : check 123 255 χ f {m} node{i} = true := by",
            f"  apply checkSplit part{p}"]
        body += [f"  · exact {pr}" for _,pr in cc]
    emit(mod, ["Data"]+sorted(need),body)

emit("Upper", [nodemods[-1],"TablesAudit"], [
    "/-- Erdős–Kleitman e(13,4): arbitrary families, without a shift or upset assumption. -/",
    f"theorem upper (F : Family) (hF : ¬ HasFour F) : F.card ≤ 7936 :=",
    f"  upper_of_tree table_verified nodePass{root[1]} hF",
    "theorem exact_value : ∃ F : Family, F.card = 7936 ∧ ¬ HasFour F ∧",
    "    ∀ G : Family, ¬ HasFour G → G.card ≤ F.card := by",
    "  refine ⟨witness, witness_card, witness_noFour, ?_⟩",
    "  intro G hG",
    "  rw [witness_card]",
    "  exact upper G hG",
    "#print axioms upper",
    "#print axioms exact_value"])

if len(sys.argv) == 3 and sys.argv[1] == "--stdout":
    print(outputs[sys.argv[2]], end="")
else:
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True,exist_ok=True)
    for k,v in outputs.items():
        (dest / f"{k}.lean").write_text(v)
    print(f"Nodes={len(nodes)} leaves={len(leaves)} partitions={len(parts)} shards={len(outputs)}")
