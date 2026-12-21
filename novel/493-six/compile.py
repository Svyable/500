"""Compile the exact visible-history game to a shared Lean expression.
No symmetry assumption on a policy. Hash-consing shares expressions only.
Run python3 compile.py > Six.lean.
"""
from itertools import permutations
from collections import Counter
from functools import lru_cache
from math import factorial

graph = (1,3,5,10,31,63)
bits = (1,2,4,8,16,32)
assert all(b & x for b,x in zip(bits,graph))
def rename(p,x):
    return sum(j for i,j in zip(bits,p) if i & x)

# 720 offline relabelings, including repetitions if the graph has automorphisms.
graphs = tuple(sorted(tuple(sorted(rename(p,x) for x in graph))
                      for p in permutations(bits)))
nodes = {}
def node(kind, data):
    return nodes.setdefault((kind,data), len(nodes))

@lru_cache(None)
def build(pool):
    """Return expressions for all 64 used masks before the next observation.
    pool is a multiset of unordered residual graphs, one per compatible
    relabeling and past row assignment. Each has k! equiprobable orders.
    """
    k = len(pool[0])
    if not k:
        return (node("leaf",()),)*64
    groups = {}
    for g in pool:
        for i,x in enumerate(g):
            groups.setdefault(x,[]).append(g[:i]+g[i+1:])
    branches = [[] for _ in range(64)]
    for x,h in groups.items():
        children = build(tuple(sorted(h)))
        mass = len(h)*factorial(k-1)
        for u,row in enumerate(branches):
            moves = tuple(sorted(children[u|b] for b in bits if x & b and not u & b))
            row.append(node("act",(mass,children[u],moves)))
    return tuple(node("see",tuple(sorted(Counter(row).items()))) for row in branches)

root = build(graphs)[0]
live = set()
table = list(nodes)
def mark(i):
    if i in live:
        return
    live.add(i)
    kind,d = table[i]
    if kind == "act":
        mark(d[1])
        for j in d[2]:
            mark(j)
    elif kind == "see":
        for j,_ in d:
            mark(j)
mark(root)
print("import Game\nnamespace Atlas493\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0")
scores = {}
for i in sorted(live):
    kind,d = table[i]
    if kind == "leaf":
        scores[i] = 0
        rhs = ".stop"
    elif kind == "act":
        mass,skip,moves = d
        scores[i] = max([scores[skip]] + [mass+scores[j] for j in moves])
        rhs = "g%d"%skip
        for j in moves:
            rhs = f".best (.earn {mass} g{j}) ({rhs})"
    else:
        rhs = ".stop"
        scores[i] = sum(m*scores[j] for j,m in d)
        for j,m in d:
            rhs = f".plus (.copies {m} g{j}) ({rhs})"
    print(f"def g{i} : Checked {scores[i]} := {rhs.replace('.', 'Checked.')}")
print(f"def six : Game := g{root}.game")
print(f"theorem six_value : value six = 2536938 := g{root}.exactValue")
print("""

theorem six_bound {s : Nat} (h : Attains six s) :
    172800 * s ≤ 140941 * (6 * 720 * 720) := by
  have hs := sound h
  rw [six_value] at hs
  exact Nat.le_trans (Nat.mul_le_mul_left 172800 hs) (by decide)

theorem six_tight : Attains six 2536938 := six_value ▸ tight six

/-- Fix one labeling against a mixture, after averaging policy coins.
Each entry of scores totals over the 720 arrival orders and all seeds.
The two accounting premises identify those totals with the game. -/
theorem fixed_label {ws : List (Nat × Nat)} {scores : List Nat}
    (mix : Mix six ws) (size : scores.length = 720)
    (account : scores.sum = (ws.map (fun p => p.1 * p.2)).sum) :
    ∃ s ∈ scores, 172800 * s ≤ 140941 * (6 * 720) * (ws.map Prod.fst).sum := by
  apply extract
  · intro h
    simp [h] at size
  · rw [size, account]
    have h := mix_bound mix
    rw [six_value] at h
    apply Nat.le_trans (Nat.mul_le_mul_left 172800 h)
    rw [Nat.mul_comm (ws.map Prod.fst).sum, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_refl _

#print axioms six_tight
#print axioms fixed_label
#print axioms six_value
#print axioms six_bound
end Atlas493""")

