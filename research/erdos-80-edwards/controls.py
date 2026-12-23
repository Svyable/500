#!/usr/bin/env python3
"""Controls for the Edwards / Khadzhiivanov--Nikiforov book bound.

Classical statement (Bollobas--Nikiforov, "Books in graphs",
arXiv:math/0405080, Corollary 2): if e > n^2/4 then
    bk >= 2e/n - n/3,   cross-multiplied:  6e <= n^2 + 3*n*bk.
The hypothesis e > n^2/4 is ESSENTIAL: K_{7,8} (n=15, e=56, bk=0)
falsifies the unconditional inequality.  (Prose in #421/#423 omitted
the hypothesis; this lane corrects the label.)

Proof quantities (directed, matching Edwards.lean):
  S1 = sum_{directed edge xy} pages(x,y)          (= 6 * #triangles)
  Q  = sum_{directed edge xy} eq(x,y),
       eq(x,y) = #{w : adj(x,w) == adj(y,w)}       (= pages + common non-nbrs)
  U  = sum_{directed edge xy} pages(x,y) * eq(x,y)
  D  = sum_v d(v)^2
Identities/inequalities checked on every test graph:
  Q + 2D = 2*n*e + 2*S1        (eq + d(x) + d(y) = n + 2*pages, summed)
  3*U >= n*S1                  (pigeonhole on adjacency bits to a triangle)
  U <= bk * Q                  (pages <= bk on edges)
  S1 <= 2*bk*e
  neighbourhood: sum_{u in N(v)} pages(v,u) = 2*e(N(v)) <= d(v)*bk
  Edwards conditional, and equality on H_{s,t}.
Explicit raises only; must pass under python3 -O.
"""
import itertools
import random
from fractions import Fraction as F

counts = {"graphs": 0, "edwards_hyp": 0, "hst": 0}


def check(cond, msg):
    if not cond:
        raise SystemExit(f"CONTROL FAILURE: {msg}")


def analyze(n, adj, label):
    """adj: list of sets. Returns dict of quantities; checks all claims."""
    deg = [len(adj[v]) for v in range(n)]
    e = sum(deg) // 2
    pages = {}
    bk = 0
    for x in range(n):
        for y in range(n):
            if y in adj[x]:
                p = len(adj[x] & adj[y])
                pages[(x, y)] = p
                bk = max(bk, p)
    S1 = sum(pages.values())
    Q = 0
    U = 0
    for (x, y), p in pages.items():
        eq = sum(1 for w in range(n) if (w in adj[x]) == (w in adj[y]))
        # pointwise identity eq + d(x) + d(y) = n + 2*pages
        check(eq + deg[x] + deg[y] == n + 2 * p, (label, "eq identity", x, y))
        Q += eq
        U += p * eq
    D = sum(d * d for d in deg)
    check(Q + 2 * D == 2 * n * e + 2 * S1, (label, "Q identity", Q, D, n, e, S1))
    check(3 * U >= n * S1, (label, "3U>=nS1", U, n, S1))
    check(U <= bk * Q, (label, "U<=bk Q", U, bk, Q))
    check(S1 <= 2 * bk * e, (label, "S1<=2 bk e", S1, bk, e))
    # max-degree neighbourhood counting, every vertex (max included)
    for v in range(n):
        lhs = sum(pages[(v, u)] for u in adj[v])
        eN = sum(1 for u in adj[v] for z in adj[v] if z in adj[u]) // 2
        check(lhs == 2 * eN, (label, "nbrhood pages = 2e(N(v))", v, lhs, eN))
        check(lhs <= deg[v] * bk, (label, "nbrhood <= d(v) bk", v, lhs, deg[v], bk))
    # Edwards, conditional
    if 4 * e > n * n:
        counts["edwards_hyp"] += 1
        check(6 * e <= n * n + 3 * n * bk,
              (label, "Edwards conditional", n, e, bk))
        check(bk >= 1 and 6 * bk > n, (label, "6bk>n under hyp", n, bk))
    counts["graphs"] += 1
    return {"n": n, "e": e, "bk": bk, "S1": S1, "Q": Q, "U": U, "D": D,
            "Delta": max(deg) if n else 0}


def from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        if x != y:
            adj[x].add(y)
            adj[y].add(x)
    return adj


# ---- positive: exhaustive all graphs n <= 6 ----
for n in range(0, 7):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for mask in range(1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        analyze(n, from_edges(n, edges), f"exhaustive n={n} mask={mask}")
print(f"exhaustive n<=6: {counts['graphs']} graphs, "
      f"{counts['edwards_hyp']} with 4e>n^2")

# ---- structured families ----
for n in range(0, 16):
    r = analyze(n, from_edges(n, [(i, j) for i in range(n)
                                  for j in range(i + 1, n)]), f"K{n}")
    if n >= 2:
        check(r["bk"] == n - 2 and r["Delta"] == n - 1, ("K bk/Delta", n, r))
    analyze(n, from_edges(n, []), f"empty{n}")          # e=0, Delta=0 boundary
    if n >= 2:
        r = analyze(n, from_edges(n, [(0, i) for i in range(1, n)]), f"star{n}")
        check(r["bk"] == 0 and r["Delta"] == n - 1, ("star", n, r))  # Delta=n-1, bk=0
    # complete bipartite (triangle-free boundary of the hypothesis)
    a = n // 2
    r = analyze(n, from_edges(n, [(i, j) for i in range(a)
                                  for j in range(a, n)]), f"bip{n}")
    check(r["bk"] == 0 and 4 * r["e"] <= n * n, ("bip", n, r))

# ---- H_{s,t}: equality in Edwards; s>=5 meets hypothesis strictly ----
for s in range(4, 8):
    for t in range(1, 4):
        verts = [(i, j, k) for i in range(3) for j in range(s) for k in range(t)]
        idx = {v: i for i, v in enumerate(verts)}
        edges = [(idx[x], idx[y]) for x, y in itertools.combinations(verts, 2)
                 if x[0] != y[0] and x[1] != y[1]]
        r = analyze(len(verts), from_edges(len(verts), edges), f"H{s},{t}")
        counts["hst"] += 1
        check(r["n"] == 3 * s * t and r["e"] == 3 * s * (s - 1) * t * t
              and r["bk"] == (s - 2) * t, ("H params", s, t, r))
        check(6 * r["e"] == r["n"] ** 2 + 3 * r["n"] * r["bk"],
              ("H Edwards equality", s, t, r))
        if s >= 5:
            check(4 * r["e"] > r["n"] ** 2, ("H hyp strict", s, t, r))
            # falsifier: bk-1 would violate Edwards (bound is tight)
            check(6 * r["e"] > r["n"] ** 2 + 3 * r["n"] * (r["bk"] - 1),
                  ("H bk-1 falsifier", s, t, r))

# ---- falsifier: unconditional Edwards is FALSE (hypothesis essential) ----
r = analyze(15, from_edges(15, [(i, j) for i in range(7) for j in range(7, 15)]),
            "K7,8")
check((r["n"], r["e"], r["bk"]) == (15, 56, 0), ("K7,8 params", r))
check(4 * r["e"] == 224 < 225 == r["n"] ** 2, ("K7,8 hyp fails by 1", r))
check(6 * r["e"] > r["n"] ** 2 + 3 * r["n"] * r["bk"],
      ("K7,8 falsifies unconditional Edwards", r))
check(F(r["bk"]) < 2 * F(r["e"], r["n"]) - F(r["n"], 3),
      ("K7,8 rational form", r))
# smallest such falsifier sanity: K_{2,3} n=5 e=6 bk=0, 36 > 25
r = analyze(5, from_edges(5, [(i, j) for i in range(2) for j in range(2, 5)]),
            "K2,3")
check(6 * r["e"] > r["n"] ** 2 + 3 * r["n"] * r["bk"], ("K2,3 falsifier", r))

# ---- falsifier: U <= (bk-1) Q fails on K_n (pages bound tight) ----
for n in range(4, 10):
    r = analyze(n, from_edges(n, [(i, j) for i in range(n)
                                  for j in range(i + 1, n)]), f"K{n} tight")
    check(r["U"] > (r["bk"] - 1) * r["Q"], ("U bk-1 falsifier", n, r))
    check(r["U"] == r["bk"] * r["Q"], ("U equality K_n", n, r))

# ---- bipartite + one inside edge: hypothesis met, book jumps > n/6 ----
for a in range(3, 9):
    n = 2 * a
    edges = [(i, j) for i in range(a) for j in range(a, n)] + [(0, 1)]
    r = analyze(n, from_edges(n, edges), f"bip+edge a={a}")
    check(4 * r["e"] > n * n and r["bk"] == a, ("bip+edge", a, r))
    check(6 * r["bk"] > n, ("bip+edge 6bk>n", a, r))

# ---- seeded random graphs, varied density ----
rng = random.Random(20261223)
for trial in range(400):
    n = rng.randint(0, 24)
    p = rng.choice([0.05, 0.2, 0.3, 0.5, 0.8])
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if rng.random() < p]
    analyze(n, from_edges(n, edges), f"random{trial}")

print(f"ALL CONTROLS PASS: {counts['graphs']} graphs checked, "
      f"{counts['edwards_hyp']} under Edwards hypothesis 4e>n^2, "
      f"{counts['hst']} H_{{s,t}} equality cases")
