"""Checker-first controls for the H_{s,t} equality family (Erdos 80).

Construction (Erdos-Faudree-Rousseau, via Bollobas-Nikiforov,
"Books in graphs", arXiv:math/0405080, Example 4): vertices are
(i, j, u) with i in [3], j in [s], u in [t]; two vertices are adjacent
iff their rows differ AND their columns differ.  Then n = 3st,
e = 3s(s-1)t^2 = c_s n^2 with c_s = (s-1)/(3s), and every edge lies in
exactly (s-2)t triangles, so bk = (s-2)t = (2 c_s - 1/3) n exactly.

All checks use explicit raises (survive python3 -O); no bare assert.
"""
from fractions import Fraction as F
from itertools import combinations


def check(ok, payload):
    if not ok:
        raise ValueError(payload)


def build(s, t, extra=()):
    verts = [(i, j, u) for i in range(3) for j in range(s) for u in range(t)]
    adj = {v: set() for v in verts}
    for x, y in combinations(verts, 2):
        if x[0] != y[0] and x[1] != y[1]:
            adj[x].add(y)
            adj[y].add(x)
    for x, y in extra:
        adj[x].add(y)
        adj[y].add(x)
    return verts, adj


def stats(s, t, extra=()):
    verts, adj = build(s, t, extra)
    edges = [(x, y) for x, y in combinations(verts, 2) if y in adj[x]]
    pages = [len(adj[x] & adj[y]) for x, y in edges]
    return len(verts), len(edges), (max(pages) if pages else 0), \
        (min(pages) if pages else 0)


# Positive controls: s = 5, 6, 7 (c_s > 1/4), small t, exact rationals.
for s in (5, 6, 7):
    for t in (1, 2, 3):
        n, e, bk, minpages = stats(s, t)
        c = F(s - 1, 3 * s)
        check(n == 3 * s * t, ("n", s, t, n))
        check(e == 3 * s * (s - 1) * t * t, ("e", s, t, e))
        check(F(e) == c * n * n, ("density", s, t, e, c))
        check(bk == (s - 2) * t, ("bk", s, t, bk))
        check(minpages == (s - 2) * t, ("uniform pages", s, t, minpages))
        check(minpages >= 1, ("every edge in a triangle", s, t))
        check(F(bk) == (2 * c - F(1, 3)) * n, ("equality", s, t, bk, c))
        check(c > F(1, 4), ("above quarter", s, c))
    print(f"positive s={s}: c_s={F(s-1,3*s)} bk=(s-2)t=(2c-1/3)n exact")

# Falsifier controls.
# (a) Any epsilon improvement at c_s is false: c' = c_s + eps would
#     demand bk >= (2c' - 1/3)n > (s-2)t, which H_{s,t} does not have.
for s in (5, 6, 7):
    for t in (1, 2):
        n, e, bk, _ = stats(s, t)
        for eps in (F(1, 1000), F(1, 100), F(1, 10)):
            c2 = F(s - 1, 3 * s) + eps
            check(F(bk) < (2 * c2 - F(1, 3)) * n,
                  ("epsilon improvement must fail", s, t, eps))
print("falsifier: c_s + eps demand exceeds bk(H_{s,t}) for eps>0")

# (b) Perturbed graph: one added same-column edge creates a book of
#     (s-1)t pages, strictly above the equality value (s-2)t; so the
#     equality is a property of H_{s,t}, not of nearby graphs.
for s in (5, 6, 7):
    t = 2
    n, e, bk, _ = stats(s, t, extra=[((0, 0, 0), (1, 0, 0))])
    check(bk == (s - 1) * t, ("perturbed bk", s, bk))
    check(bk > (s - 2) * t, ("perturbed exceeds equality", s, bk))
print("falsifier: one same-column edge raises bk to (s-1)t > (s-2)t")

# Boundary controls.
# s = 4: c_4 = 1/4 exactly (the quarter threshold); equality arithmetic
# still holds, bk = 2t = n/6, but it is not an above-quarter example.
for t in (1, 2, 3):
    n, e, bk, minpages = stats(4, t)
    check(F(4 - 1, 12) == F(1, 4), "c_4 = 1/4")
    check(F(e) == F(1, 4) * n * n and bk == 2 * t == n // 6,
          ("s=4 boundary", t, n, e, bk))
    check(F(bk) == (2 * F(1, 4) - F(1, 3)) * n, ("s=4 equality", t))
print("boundary s=4: c=1/4, bk=2t=n/6, equality holds at threshold")

# s = 3: c_3 = 2/9 < 1/4, bk = t; below-quarter, not in the family range.
n, e, bk, minpages = stats(3, 2)
check(F(2, 9) < F(1, 4) and bk == 2 and minpages == 2, ("s=3", n, e, bk))
# s = 2: bk = 0, edges lie in no triangle -- the every-edge-in-a-triangle
# hypothesis of Erdos 80 fails, so s >= 3 is necessary for eligibility.
n, e, bk, minpages = stats(2, 2)
check(bk == 0 and minpages == 0, ("s=2 ineligible", n, e, bk))
print("boundary s=3 below quarter; s=2 ineligible (bk=0, no triangles)")

# t = 1 minimal blow-up already attains equality for every s >= 4.
for s in range(4, 11):
    n, e, bk, _ = stats(s, 1)
    c = F(s - 1, 3 * s)
    check(F(e) == c * n * n and F(bk) == (2 * c - F(1, 3)) * n,
          ("t=1", s))
print("boundary t=1: equality for s=4..10")
print("ALL CONTROLS PASS")
