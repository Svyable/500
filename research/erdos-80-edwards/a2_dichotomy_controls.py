#!/usr/bin/env python3
"""Controls for the a=2 lambda dichotomy (bk >= 6) in A2.lean.

Claim: Edwards equality, a=2 (d=2bk+2, n=3bk+6), bk>=6.  For a
vertex v, R_v = non-neighbours of v (size bk+3) and
lam_u = pages(v,u) for u in R_v satisfies lam_u in {bk+1, 2bk},
with exactly 2 vertices at bk+1 and bk+1 at 2bk.  This kills the
residual cases of a2_intermediate_excluded (lam=bk+2,
lam in {2bk+1,2bk+2}) for bk>=6.

Mechanism: sum_{u in R} lam_u = 2(bk+1)^2 (each x in N(v) has
bk+1 neighbours in R).  Low vertices (lam<=bk+2, deg_R>=bk) form
an independent set in R: adjacent lows have disjoint
R-neighbourhoods (a common R-neighbour is a triangle hit 0 times
by v), but 2bk > bk+3=|R|.  Hence low R-edges all land in the
high set, so s*bk <= cross(low,R) <= cross(high,R) and
2*cross(low,R) <= cross(R,R) = 4bk+4, giving s<=2.  The lambda
sum lower bound s(bk+1)+(bk+3-s)2bk <= 2(bk+1)^2 forces s>=2.
So s=2 and every bound is tight: lows exactly bk+1, highs 2bk.
Explicit raises only; must pass under python3 -O.
"""
import itertools


def check(cond, msg):
    if not cond:
        raise SystemExit(f"CONTROL FAILURE: {msg}")


def h_graph(s, t):
    verts = [(r, c, k) for r in range(3) for c in range(s) for k in range(t)]
    idx = {v: i for i, v in enumerate(verts)}
    adj = [set() for _ in verts]
    for (r1, c1, k1), (r2, c2, k2) in itertools.combinations(verts, 2):
        if r1 != r2 and c1 != c2:
            i, j = idx[(r1, c1, k1)], idx[(r2, c2, k2)]
            adj[i].add(j)
            adj[j].add(i)
    return len(verts), adj


def analyze(n, adj):
    deg = [len(adj[v]) for v in range(n)]
    bk = 0
    for x in range(n):
        for y in adj[x]:
            bk = max(bk, len(adj[x] & adj[y]))
    return deg, bk


# ---- positive: H_{s,1}, bk=s-2 >= 6, full mechanism at every v ----------
for s in range(8, 13):
    n, adj = h_graph(s, 1)
    deg, bk = analyze(n, adj)
    check(bk == s - 2 and bk >= 6, f"H_{{{s},1}}: bk>=6")
    check(len(set(deg)) == 1 and deg[0] == 2 * bk + 2,
          f"H_{{{s},1}}: d=2bk+2")
    for v in range(n):
        R = [u for u in range(n) if u != v and u not in adj[v]]
        Rset = set(R)
        lam = {u: len(adj[v] & adj[u]) for u in R}
        check(len(R) == bk + 3, f"H_{{{s},1}} v={v}: |R|=bk+3")
        check(sum(lam.values()) == 2 * (bk + 1) ** 2,
              f"H_{{{s},1}} v={v}: sum lam = 2(bk+1)^2")
        # each x in N(v): pages(v,x)=bk in N(v), bk+1 neighbours in R
        for x in adj[v]:
            check(len(adj[v] & adj[x]) == bk,
                  f"H_{{{s},1}} v={v}: pages on edge = bk")
            check(len(adj[x] & Rset) == bk + 1,
                  f"H_{{{s},1}} v={v}: x in N(v) has bk+1 R-neighbours")
        # deg_R(u) + lam_u = d
        for u in R:
            check(len(adj[u] & Rset) + lam[u] == 2 * bk + 2,
                  f"H_{{{s},1}} v={v}: deg_R + lam = d")
        low = [u for u in R if lam[u] <= bk + 2]
        high = [u for u in R if lam[u] >= 2 * bk]
        check(len(low) + len(high) == len(R),
              f"H_{{{s},1}} v={v}: R = low + high (intermediate excl.)")
        check(len(low) == 2 and len(high) == bk + 1,
              f"H_{{{s},1}} v={v}: exactly 2 low, bk+1 high")
        check(all(lam[u] == bk + 1 for u in low),
              f"H_{{{s},1}} v={v}: low lam exactly bk+1 (not bk+2)")
        check(all(lam[u] == 2 * bk for u in high),
              f"H_{{{s},1}} v={v}: high lam exactly 2bk (not 2bk+1/2)")
        check(all(w not in adj[u] for u in low for w in low if u != w),
              f"H_{{{s},1}} v={v}: low set independent in R")
        cross_low_r = sum(len(adj[u] & Rset) for u in low)
        cross_high_r = sum(len(adj[u] & Rset) for u in high)
        check(cross_low_r <= cross_high_r,
              f"H_{{{s},1}} v={v}: cross(low,R) <= cross(high,R)")
        check(cross_low_r + cross_high_r == 4 * bk + 4,
              f"H_{{{s},1}} v={v}: cross(R,R) = 4bk+4")
        # R is triangle-free (v hits every triangle 1 or 2 times)
        check(not any(w in adj[u] and z in adj[u] and z in adj[w]
                      for u, w, z in itertools.combinations(R, 3)),
              f"H_{{{s},1}} v={v}: R triangle-free")

# ---- arithmetic core: s=2 is the only feasible low count, bk>=6 ---------
for bk in range(6, 61):
    exact = 2 * (bk + 1) ** 2
    feasible = []
    for s_ in range(0, bk + 4):
        t = bk + 3 - s_
        if s_ * bk <= 2 * bk + 2 and s_ * (bk + 1) + t * 2 * bk <= exact:
            feasible.append(s_)
    check(feasible == [2], f"arith bk={bk}: only s=2 feasible {feasible}")
    # tightness at s=2: lower bound equals the exact sum
    check(2 * (bk + 1) + (bk + 1) * 2 * bk == exact,
          f"arith bk={bk}: s=2 lower bound tight")
    # s=3 is NOT excluded by the lambda sum alone (structural step
    # cross(low,R)<=2bk+2 is essential): its lower bound fits.
    check(3 * (bk + 1) + bk * 2 * bk <= exact,
          f"arith bk={bk}: s=3 fits sum alone, needs independence")
    check(3 * bk > 2 * bk + 2,
          f"arith bk={bk}: s=3 killed by cross(low,R) bound")
    # adjacent lows impossible: 2bk > |R| = bk+3
    check(2 * bk > bk + 3, f"arith bk={bk}: adjacent lows excluded")

# boundary: bk=3 gives 2bk = bk+3, adjacent-low step is exactly tight;
# bk<=5 intermediate exclusion is unavailable, so dichotomy proof
# as stated needs bk>=6 (H_{7,1}, bk=5, still satisfies conclusion
# but is outside this proof).
check(2 * 3 == 3 + 3, "boundary bk=3: adjacent-low inequality tight")
n, adj = h_graph(7, 1)
deg, bk = analyze(n, adj)
check(bk == 5, "H_{7,1}: bk=5 boundary")
for v in range(n):
    vals = sorted(len(adj[v] & adj[u]) for u in range(n)
                  if u != v and u not in adj[v])
    check(vals == [bk + 1, bk + 1] + [2 * bk] * (bk + 1),
          "H_{7,1}: conclusion holds at bk=5, proof route does not")

# ---- falsifiers -----------------------------------------------------------
# Dropping regularity/pages: toggle one non-edge of H_{8,1} (bk=6).
n, adj = h_graph(8, 1)
check(8 not in adj[0], "H_{8,1}: same-column pair is a non-edge")
adj[0].add(8)
adj[8].add(0)
deg, bk = analyze(n, adj)
check(len(set(deg)) > 1, "toggled H_{8,1}: irregular, hypotheses fail")

# a=4 (H_{s,2}) and a=0 (K_{t,t,t}) do not meet d=2bk+2.
for s in range(6, 9):
    n, adj = h_graph(s, 2)
    deg, bk = analyze(n, adj)
    check(deg[0] != 2 * bk + 2, f"H_{{{s},2}}: hd hypothesis fails")
for t in range(4, 7):
    n = 3 * t
    adj = [set() for _ in range(n)]
    for x, y in itertools.combinations(range(n), 2):
        if x // t != y // t:
            adj[x].add(y)
            adj[y].add(x)
    deg, bk = analyze(n, adj)
    check(deg[0] != 2 * bk + 2, f"K_{{{t},{t},{t}}}: hd fails")

# Dropping triangle-hit: a triangle inside R_v is exactly a triangle
# hit 0 times by v; exhibit one abstractly (K3 on R, v isolated from
# it) to show the independence mechanism has no content without hit.
adj = [set() for _ in range(4)]  # v=0, R={1,2,3} a triangle
for x, y in itertools.combinations([1, 2, 3], 2):
    adj[x].add(y)
    adj[y].add(x)
check(not adj[0] and all(y in adj[x] for x, y in
      itertools.combinations([1, 2, 3], 2)),
      "hit falsifier: triangle in R_v, v adjacent to none")

print("a2 dichotomy controls PASS (H_{s,1} s=8..12 mechanism at every v, "
      "arithmetic bk=6..60 only s=2, bk=5/3 boundaries, "
      "toggle/H_{s,2}/K_{t,t,t}/hit falsifiers)")
