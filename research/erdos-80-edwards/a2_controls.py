#!/usr/bin/env python3
"""Controls for A2.lean (Edwards equality, a = 2 layer).

Claim: in an Edwards-equality graph with a = d - 2*bk = 2
(d = 2*bk + 2, n = 3*bk + 6, bk > 0), every non-edge vu has
common-neighbour count lam = pages(v, u) with bk + 1 <= lam <=
2*bk + 2; and for bk >= 6 the intermediate counts
bk + 3 <= lam <= 2*bk - 1 never occur (lam <= bk + 2 or
lam >= 2*bk).  In H_{bk+2,1} the values are bk + 1 (same column)
and 2*bk (same row).  Residual: lam = bk + 2, lam in
{2*bk + 1, 2*bk + 2}, bk <= 5.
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


def partition_check(n, adj, bk, label):
    """Verify the A/B/C/D counting mechanism of A2.lean on every
    non-edge, and the lambda conclusions."""
    d = 2 * bk + 2
    lam_values = set()
    for v, u in itertools.combinations(range(n), 2):
        if u in adj[v]:
            continue
        lam = len(adj[v] & adj[u])
        lam_values.add(lam)
        check(bk + 1 <= lam <= 2 * bk + 2,
              f"{label}: bounds bk+1<=lam<=2bk+2 (lam={lam}, bk={bk})")
        if bk >= 6:
            check(lam <= bk + 2 or lam >= 2 * bk,
                  f"{label}: intermediate exclusion (lam={lam}, bk={bk})")
        A = adj[v] - adj[u]
        B = adj[u] - adj[v]
        C = adj[v] & adj[u]
        D = set(range(n)) - adj[v] - adj[u] - {v, u}
        r, k = len(A), len(D)
        check(len(B) == r and len(C) == lam,
              f"{label}: |A|=|B|=r, |C|=lam")
        check(k == lam - bk and r == bk + 2 - k,
              f"{label}: k=lam-bk, r=bk+2-k")
        check(r + lam == d, f"{label}: r+lam=d")
        # A, B independent (triangle-hit mechanism)
        check(all(not (adj[a] & A) for a in A), f"{label}: A independent")
        check(all(not (adj[a] & B) for a in B), f"{label}: B independent")
        # per-vertex class degrees
        for a in A:
            check(len(adj[a] & C) == bk, f"{label}: a in A deg_C=bk")
            check(len(adj[a] & B) + len(adj[a] & D) == bk + 1,
                  f"{label}: a in A deg_B+deg_D=bk+1")
        for a in B:
            check(len(adj[a] & C) == bk, f"{label}: b in B deg_C=bk")
            check(len(adj[a] & A) + len(adj[a] & D) == bk + 1,
                  f"{label}: b in B deg_A+deg_D=bk+1")
        for c in C:
            check(len(adj[c] & A) <= bk, f"{label}: c in C deg_A<=bk")
            check(len(adj[c] & B) + len(adj[c] & D) == bk,
                  f"{label}: c in C deg_B+deg_D=bk")
        # cross counts
        cross_ab = sum(len(adj[a] & B) for a in A)
        cross_ad = sum(len(adj[a] & D) for a in A)
        cross_bd = sum(len(adj[a] & D) for a in B)
        cross_cd = sum(len(adj[c] & D) for c in C)
        check(cross_ab <= r * r, f"{label}: cross_AB<=r^2")
        check(cross_ab + cross_ad == r * (bk + 1),
              f"{label}: cross_AB+cross_AD=r(bk+1)")
        check(cross_ab + cross_bd == r * (bk + 1),
              f"{label}: cross_BA+cross_BD=r(bk+1)")
        check(cross_cd == (lam - r) * bk, f"{label}: cross_CD=(lam-r)bk")
        check(cross_ad + cross_bd + cross_cd <= k * d,
              f"{label}: D degree sum accommodates forced edges")
    return lam_values


# ---- positive: H_{s,1}, a = 2, bk = s - 2 -------------------------------
for s in range(5, 11):
    n, adj = h_graph(s, 1)
    deg, bk = analyze(n, adj)
    check(bk == s - 2, f"H_{{{s},1}}: bk=s-2")
    check(len(set(deg)) == 1 and deg[0] == 2 * bk + 2,
          f"H_{{{s},1}}: d=2bk+2")
    check(n == 3 * bk + 6, f"H_{{{s},1}}: n=3bk+6")
    check(all(len(adj[x] & adj[y]) == bk
              for x in range(n) for y in adj[x]),
          f"H_{{{s},1}}: constant pages bk")
    lams = partition_check(n, adj, bk, f"H_{{{s},1}}")
    check(lams == {bk + 1, 2 * bk},
          f"H_{{{s},1}}: non-edge lam values exactly bk+1, 2bk (got {lams})")
    # per-vertex distribution: bk+1 row-mates (lam=2bk), 2 column-mates
    for v in range(n):
        vals = sorted(len(adj[v] & adj[u])
                      for u in range(n) if u != v and u not in adj[v])
        check(vals == [bk + 1, bk + 1] + [2 * bk] * (bk + 1),
              f"H_{{{s},1}}: local lam distribution at v={v}")

# ---- arithmetic core: (k-1)(bk+1-k) > bk+1 for 3<=k<=bk-1, bk>=6 -------
for bk in range(6, 31):
    for k in range(3, bk):
        check((k - 1) * (bk + 1 - k) > bk + 1,
              f"arith: bk={bk} k={k} intermediate excluded")
# boundary: bk=5, k=3 gives equality, so bk>=6 is essential to this step
check((3 - 1) * (5 + 1 - 3) == 5 + 1, "arith boundary bk=5,k=3 equality")
# residual cases are NOT excluded by the arithmetic step
for bk in range(6, 31):
    check((2 - 1) * (bk + 1 - 2) <= bk + 1, "arith residual k=2 allowed")
    check((bk - 1) * (bk + 1 - bk) <= bk + 1, "arith residual k=bk allowed")
    check((1 - 1) * (bk + 1 - 1) <= bk + 1, "arith k=1 allowed")

# ---- falsifiers / boundaries ---------------------------------------------
# bk = 0: C6 has d=2, bk=0, a=2, n=6, regular, edge pages 0, no
# triangles (hit vacuous), but opposite non-edge has lam=0 < bk+1.
# So bk > 0 is essential for the bounds theorem.
n = 6
adj = [set() for _ in range(n)]
for i in range(n):
    adj[i].add((i + 1) % n)
    adj[(i + 1) % n].add(i)
deg, bk = analyze(n, adj)
check(deg == [2] * 6 and bk == 0, "C6: d=2 bk=0")
check(len(adj[0] & adj[3]) == 0, "C6: opposite lam=0 violates bk+1<=lam")
check(not any(y in adj[x] and z in adj[x] and z in adj[y]
              for x, y, z in itertools.combinations(range(n), 3)),
      "C6: triangle-free, hit vacuous")

# a = 4: H_{s,2} does not meet d = 2bk+2, so A2.lean does not apply.
for s in range(5, 8):
    n, adj = h_graph(s, 2)
    deg, bk = analyze(n, adj)
    check(deg[0] - 2 * bk == 4, f"H_{{{s},2}}: a=4")
    check(deg[0] != 2 * bk + 2, f"H_{{{s},2}}: hd hypothesis fails")

# a = 0: K_{t,t,t} does not meet d = 2bk+2 either.
for t in range(3, 6):
    n = 3 * t
    adj = [set() for _ in range(n)]
    for x, y in itertools.combinations(range(n), 2):
        if x // t != y // t:
            adj[x].add(y)
            adj[y].add(x)
    deg, bk = analyze(n, adj)
    check(deg[0] - 2 * bk == 0, f"K_{{{t},{t},{t}}}: a=0")
    check(deg[0] != 2 * bk + 2, f"K_{{{t},{t},{t}}}: hd hypothesis fails")

# Dropping regularity/pages: toggle one non-edge of H_{8,1} (bk=6).
n, adj = h_graph(8, 1)
# vertices 0=(0,0,0), 8=(1,0,0) share a column: non-edge in H_{8,1}
check(8 not in adj[0], "H_{8,1}: same-column pair is a non-edge")
adj[0].add(8)
adj[8].add(0)
deg, bk = analyze(n, adj)
check(len(set(deg)) > 1, "toggled H_{8,1}: irregular")
check(any(len(adj[x] & adj[y]) != 6
          for x in range(n) for y in adj[x]),
      "toggled H_{8,1}: pages no longer constant bk=6")

print("a2 controls PASS (H_{s,1} s=5..10 partition mechanism, "
      "arithmetic bk=6..30, C6/H_{s,2}/K_{t,t,t}/toggle falsifiers)")
