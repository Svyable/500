#!/usr/bin/env python3
"""Brute-force control for the Lean statements (independent of Lean).

On small grid graphs, enumerate every n-point configuration (n <= 4) and every occupied set,
find the connected components of the occupied subgraph directly by BFS, and compare with:
  * the inclusion-exclusion count  sum_j (-1)^j C(|S|,j) (M-b-j)^n  for each connected S;
  * the Bernoulli cluster probability p^|S| (1-p)^b with p = 1/3 (exact rationals);
  * the tail bounds  (K+1) E_n[#big] <= n  and  (K+1) E_p[#big] <= M p.
Exits non-zero on any mismatch.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb
import sys


def grid(r, c):
    V = [(i, j) for i in range(r) for j in range(c)]
    adj = {v: [w for w in V if abs(v[0] - w[0]) + abs(v[1] - w[1]) == 1] for v in V}
    return V, adj


def components(O, adj):
    O = set(O)
    seen, comps = set(), []
    for v in O:
        if v in seen:
            continue
        stack, comp = [v], set()
        seen.add(v)
        while stack:
            x = stack.pop()
            comp.add(x)
            for y in adj[x]:
                if y in O and y not in seen:
                    seen.add(y)
                    stack.append(y)
        comps.append(frozenset(comp))
    return comps


def connected(S, adj):
    return len(S) > 0 and len(components(S, adj)) == 1


def check(r, c, nmax=4, p=Fraction(1, 3)):
    V, adj = grid(r, c)
    M = len(V)
    conn = [frozenset(S) for k in range(1, M + 1) for S in combinations(V, k)
            if connected(S, adj)]
    bd = {S: {w for v in S for w in adj[v] if w not in S} for S in conn}
    for n in range(nmax + 1):
        counts = {S: 0 for S in conn}
        total_k = 0
        big = {K: 0 for K in range(M + 1)}
        for w in product(V, repeat=n):
            comps = components(set(w), adj)
            total_k += len(comps)
            for C in comps:
                counts[C] += 1
            for K in range(M + 1):
                big[K] += sum(1 for C in comps if len(C) > K)
        for S in conn:
            s, b = len(S), len(bd[S])
            formula = sum((-1) ** j * comb(s, j) * (M - b - j) ** n for j in range(s + 1))
            assert counts[S] == formula, (r, c, n, sorted(S), counts[S], formula)
        assert total_k == sum(counts.values())
        for K in range(M + 1):
            assert (K + 1) * big[K] <= n * M ** n, (r, c, n, K)
    # Bernoulli model
    prob = {S: Fraction(0) for S in conn}
    ek, eo = Fraction(0), Fraction(0)
    bigp = {K: Fraction(0) for K in range(M + 1)}
    for k in range(M + 1):
        for O in combinations(V, k):
            wt = p ** k * (1 - p) ** (M - k)
            comps = components(O, adj)
            ek += len(comps) * wt
            eo += k * wt
            for C in comps:
                prob[C] += wt
            for K in range(M + 1):
                bigp[K] += sum(1 for C in comps if len(C) > K) * wt
    for S in conn:
        assert prob[S] == p ** len(S) * (1 - p) ** len(bd[S])
    assert eo == M * p
    assert ek == sum(p ** len(S) * (1 - p) ** len(bd[S]) for S in conn)
    for K in range(M + 1):
        assert (K + 1) * bigp[K] <= M * p
    return len(conn)


if __name__ == "__main__":
    for (r, c) in [(1, 4), (2, 2), (2, 3), (3, 3)]:
        k = check(r, c, nmax=4 if r * c <= 6 else 3)
        print(f"grid {r}x{c}: {k} connected cell sets, all counts match")
    # negative control: an off-by-one boundary must be caught
    V, adj = grid(2, 2)
    S = frozenset([(0, 0)])
    b = 2
    n = 2
    direct = sum(1 for w in product(V, repeat=n) if S in components(set(w), adj))
    wrong = sum((-1) ** j * comb(1, j) * (4 - (b + 1) - j) ** n for j in range(2))
    assert direct != wrong, "negative control not caught"
    print("negative control caught (boundary off by one)")
    print("CONTROL OK")
    sys.exit(0)
