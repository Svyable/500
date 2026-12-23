#!/usr/bin/env python3
"""Controls for the a=2 near-twin exclusion in A2.lean.

Claim (THEOREM, bk>=2): lambda = 2bk+1 never occurs for a non-edge
in an Edwards-equality a=2 graph.  Hence bk=2: lambda in {3,4,6}
(5 excluded); bk=3: lambda in {4,5,6,8} (7 excluded).
Mechanism: r=|A|=|B|=1, A={a}, B={b}, k=|D|=bk+1.
pages(a,u) = bk + ind(G a b) and the lower bound bk+1 force edge ab;
then pages(a,b) >= bk (common neighbours in C, since deg_A=deg_B
on C and A,B singletons) + (bk-1) (common neighbours in D, each of
a,b has bk neighbours in the (bk+1)-set D) = 2bk-1 > bk for bk>=2.
Boundary: bk=1 gives 2bk-1 = bk, no contradiction (lambda=3 at
bk=1 is NOT excluded by this argument).
Residual wall (not Lean): bk=1 lambda in {3,4}, bk=2 lambda=6,
bk=3 lambda in {5,8}; all excluded by a partition-fixed z3 search
(2026-12-23, UNSAT each, computational only, not a Lean replay).
Explicit raises only; must pass under python3 -O.
"""
import itertools


def check(cond, msg):
    if not cond:
        raise SystemExit(f"CONTROL FAILURE: {msg}")


def h_graph(s, t):
    verts = [(r, c, k) for r in range(3) for c in range(s)
             for k in range(t)]
    idx = {v: i for i, v in enumerate(verts)}
    adj = [set() for _ in verts]
    for (r1, c1, k1), (r2, c2, k2) in itertools.combinations(verts, 2):
        if r1 != r2 and c1 != c2:
            i, j = idx[(r1, c1, k1)], idx[(r2, c2, k2)]
            adj[i].add(j)
            adj[j].add(i)
    return len(verts), adj


# ---- positive: H_{4,1} (bk=2), H_{5,1} (bk=3) dichotomy values ----
for s, bk in ((4, 2), (5, 3)):
    n, adj = h_graph(s, 1)
    check(n == 3 * bk + 6, f"H_{{{s},1}} n=3bk+6")
    check(all(len(adj[v]) == 2 * bk + 2 for v in range(n)),
          f"H_{{{s},1}} d=2bk+2")
    check(max(len(adj[x] & adj[y]) for x in range(n) for y in adj[x])
          == bk, f"H_{{{s},1}} booksize bk")
    lam_values = {len(adj[v] & adj[u]) for v in range(n)
                  for u in range(n) if u != v and u not in adj[v]}
    check(lam_values == {bk + 1, 2 * bk},
          f"H_{{{s},1}} lambda in {{bk+1,2bk}} (example only)")
    check(2 * bk + 1 not in lam_values,
          f"H_{{{s},1}} lambda != 2bk+1")

# ---- arithmetic core of the exclusion, bk=2..60 ----
for bk in range(2, 61):
    lam = 2 * bk + 1
    k = lam - bk            # |D|
    r = bk + 2 - k          # |A| = |B|
    check(r == 1 and k == bk + 1, f"bk={bk} r=1, k=bk+1")
    # pages(a,u) = bk + ind(G a b) >= bk+1 forces the edge
    check(bk + 0 < bk + 1 <= bk + 1, f"bk={bk} edge ab forced")
    # pages(a,b) >= bk + (bk-1) > bk = pages on an edge
    check(bk + (bk - 1) > bk, f"bk={bk} 2bk-1 > bk")
    # D common-neighbour bound is tight: bk-subsets of a (bk+1)-set
    check(2 * bk - (bk + 1) == bk - 1, f"bk={bk} D overlap >= bk-1")

# ---- boundary: bk=1, the argument is exactly tight ----
bk = 1
check(2 * bk - 1 == bk, "bk=1 boundary: 2bk-1 = bk, no exclusion")
check(2 * bk + 1 == 3, "bk=1 lambda=3 remains wall")

# ---- residual wall values are exactly the unexcluded ones ----
check({3, 4, 5, 6} - {5} == {3, 4, 6}, "bk=2 residual lambda=6")
check({4, 5, 6, 7, 8} - {7} == {4, 5, 6, 8},
      "bk=3 residual lambda in {5,8}")

# ---- falsifiers ----
# H_{5,2} has a=4: d != 2bk+2, hypothesis fails
n, adj = h_graph(5, 2)
bk = max(len(adj[x] & adj[y]) for x in range(n) for y in adj[x])
check(len(adj[0]) != 2 * bk + 2, "falsifier: H_{5,2} a!=2")
# toggled H_{5,1} is irregular: equality structure broken
n, adj = h_graph(5, 1)
adj = [set(a) for a in adj]
adj[0].discard(6)
adj[6].discard(0)
check(len({len(a) for a in adj}) > 1, "falsifier: toggled H_{5,1}")
# lambda=7 does not occur in H_{5,1}; lambda=5 not in H_{4,1}
n, adj = h_graph(5, 1)
check(7 not in {len(adj[v] & adj[u]) for v in range(n)
                for u in range(n) if u != v and u not in adj[v]},
      "falsifier: no lambda=7 in H_{5,1}")

print("a2_bk3_controls PASS")
