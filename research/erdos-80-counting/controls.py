"""Checker-first controls for the Erdős 80 counting core.

Claim (classical; Edwards / Khadzhiivanov--Nikiforov circle, via
Bollobás--Nikiforov, "Books in graphs", arXiv:math/0405080):
for a finite simple graph with n vertices, e edges, degrees d(v),
and booksize bk = max over edges uv of |N(u) ∩ N(v)| (bk := 0 if e=0),

    sum_v d(v)^2 <= e * (n + bk).                      (CORE)

Proof shape: d(u)+d(v) = |N(u) ∪ N(v)| + |N(u) ∩ N(v)| <= n + bk
for every edge uv, and sum_v d(v)^2 = sum_{edges uv} (d(u)+d(v)).

Corollary via Cauchy (sum d)^2 <= n * sum d^2 and sum d = 2e:
    4e <= n * (n + bk),   i.e. bk >= 4e/n - n.         (WEAK)

WEAK is strictly weaker than the Edwards bound bk >= 2e/n - n/3
when e/n^2 < 1/3; CORE+WEAK alone do NOT imply it (arithmetic
falsifier below).  Erdős 80 growth remains OPEN.

All checks use explicit raises (survive python3 -O); no bare assert.
"""
from fractions import Fraction as F
from itertools import combinations
import random


def check(ok, payload):
    if not ok:
        raise ValueError(payload)


def stats(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        check(x != y, ("loop", x))
        adj[x].add(y)
        adj[y].add(x)
    d = [len(a) for a in adj]
    e = len(edges)
    bk = max((len(adj[x] & adj[y]) for x, y in edges), default=0)
    return d, e, bk


def core_ok(n, edges):
    d, e, bk = stats(n, edges)
    return sum(x * x for x in d) <= e * (n + bk), d, e, bk


# Positive control 1: exhaustive, every graph on n <= 6 vertices.
for n in range(0, 7):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        ok, d, e, bk = core_ok(n, edges)
        check(ok, ("CORE fails", n, edges, d, e, bk))
        check(sum(d) == 2 * e, ("handshaking", n, edges))
        check(4 * e <= n * (n + bk) or e == 0, ("WEAK fails", n, edges, e, bk))
    print(f"positive exhaustive n={n}: all {1 << len(pairs)} graphs satisfy CORE")

# Positive control 2: structured families, incl. H_{s,t} (#421 family).
def complete(n):
    return list(combinations(range(n), 2))

for n in range(2, 13):
    ok, d, e, bk = core_ok(n, complete(n))
    check(ok and sum(x * x for x in d) == e * (n + bk),
          ("K_n equality", n, d, e, bk))          # equality case of CORE
    check(bk == n - 2, ("K_n bk", n, bk))
print("positive K_n (n=2..12): CORE holds with equality, bk=n-2")

for name, n, edges in [
    ("star", 9, [(0, i) for i in range(1, 9)]),
    ("path", 9, [(i, i + 1) for i in range(8)]),
    ("cycle", 9, [(i, (i + 1) % 9) for i in range(9)]),
    ("matching", 8, [(2 * i, 2 * i + 1) for i in range(4)]),
    ("two triangles", 6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]),
]:
    ok, d, e, bk = core_ok(n, edges)
    check(ok, (name, d, e, bk))
print("positive structured: star/path/cycle/matching/two-triangles")

for s in (4, 5, 6, 7):
    for t in (1, 2, 3):
        verts = [(i, j, u) for i in range(3) for j in range(s) for u in range(t)]
        idx = {v: k for k, v in enumerate(verts)}
        edges = [(idx[x], idx[y]) for x, y in combinations(verts, 2)
                 if x[0] != y[0] and x[1] != y[1]]
        n = len(verts)
        ok, d, e, bk = core_ok(n, edges)
        check(ok, ("H_st CORE", s, t, e, bk))
        check(bk == (s - 2) * t and e == 3 * s * (s - 1) * t * t,
              ("H_st stats", s, t, e, bk))
        # CORE is strict here; WEAK only forces bk >= t at s=5, far
        # below the true bk = 3t = (2c_s - 1/3)n.
        check(sum(x * x for x in d) < e * (n + bk), ("H_st strict", s, t))
print("positive H_{s,t} s=4..7,t=1..3: CORE strict (not the tight step)")

# Positive control 3: seeded random graphs.
rng = random.Random(20261223)
for trial in range(300):
    n = rng.randint(0, 30)
    p = rng.choice([0.05, 0.2, 0.5, 0.8, 0.95])
    edges = [(x, y) for x, y in combinations(range(n), 2) if rng.random() < p]
    ok, d, e, bk = core_ok(n, edges)
    check(ok, ("random CORE", trial, n, p, e, bk))
print("positive random: 300 seeded graphs n<=30 satisfy CORE")

# Falsifier controls: nearby false statements must actually fail.
# (a) bk -> bk-1 in CORE fails already for K_n, n>=3.
for n in range(3, 9):
    d, e, bk = stats(n, complete(n))
    check(sum(x * x for x in d) > e * (n + bk - 1), ("bk-1 must fail", n))
print("falsifier: CORE with bk-1 fails for K_n (n=3..8)")

# (b) bk -> min pages over edges fails (triangle with a pendant edge:
#     pages are 1,0,0,0 so min=0 but CORE needs bk=1).
edges = [(0, 1), (1, 2), (0, 2), (2, 3)]
d, e, bk = stats(4, edges)
check(bk == 1 and sum(x * x for x in d) > e * (4 + 0), ("min-pages must fail", d, e))
print("falsifier: CORE with min-pages in place of bk fails")

# (c) Arithmetic falsifier: CORE's corollary WEAK (4e <= n(n+bk))
#     does NOT imply Edwards bk >= 2e/n - n/3.  n=15,e=60 (the
#     H_{5,1} density c=4/15) with bk=1 satisfies WEAK with
#     equality, yet 1 < 2e/n - n/3 = 3.  So the full lower bound
#     needs more than CORE + Cauchy; it is NOT derived here.
n, e, bk = 15, 60, 1
check(4 * e == n * (n + bk), ("WEAK equality witness", n, e, bk))
check(F(bk) < 2 * F(e, n) - F(n, 3), ("Edwards not implied", n, e, bk))
print("falsifier: 4e<=n(n+bk) does not imply bk>=2e/n-n/3 (n=15,e=60,bk=1)")

# Boundary controls: n=0, n=1, e=0 (bk:=0), single edge (bk=0, equality).
for n, edges in [(0, []), (1, []), (5, []), (2, [(0, 1)]), (3, [(0, 1)])]:
    ok, d, e, bk = core_ok(n, edges)
    check(ok, ("boundary", n, edges, d, e, bk))
d, e, bk = stats(2, [(0, 1)])
check(sum(x * x for x in d) == e * (2 + bk) == 2, ("single edge equality", d, e, bk))
print("boundary: n=0/1, e=0, single edge (equality, bk=0)")
print("ALL CONTROLS PASS")
