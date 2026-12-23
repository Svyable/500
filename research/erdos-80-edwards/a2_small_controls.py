#!/usr/bin/env python3
"""Controls for the a=2 small cases bk=4,5 in A2.lean.

Claim: Edwards equality, a=2 (d=2bk+2, n=3bk+6).  At bk=4 the
non-edge common-neighbour count lam=7 never occurs; at bk=5
neither lam=8 nor lam=9 occurs.  Hence intermediate exclusion
(lam<=bk+2 or lam>=2bk) and the dichotomy lam in {bk+1,2bk}
hold for bk>=4.  Residual: bk<=3 dichotomy, row/column
assembly, Erdős 80 growth OPEN.

Mechanism: the D-degree count is tight at bk=5 and short by one
at bk=4.  Extra input is the C-cover inequality: for a non-edge
v,u with A/B/C/D partition, r=|A|, t_c=deg_A(c)=deg_B(c) for
c in C, N_C(a) independent for a in A gives
sum_c t_c^2 >= r*bk*(r-1).  bk=5,lam=8: 60<=sum t_c^2 but
2<=t_c<=4, sum t_c=20 forces sum t_c^2<=56.  bk=5,lam=9:
sum t_c^2>=30 and sum_{x in D} deg_A(x)deg_B(x)>=18 contradict
the A-B page sum 45.  bk=4,lam=7: D-count forces cross(A,B)
in {8,9}; 9 gives a D-edge with >=5 common neighbours vs
pages=4; 8 is an equality case (sum t_c^2=24, sum alpha*beta
=15, page sum 39) killed at the unique missing A-B pair,
forcing alpha_x=beta_x on D but sum alpha_x^2>=17>15.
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


def booksize(n, adj):
    return max((len(adj[x] & adj[y]) for x in range(n)
                for y in adj[x]), default=0)


# ---- positive: H_{6,1} (bk=4), H_{7,1} (bk=5), full mechanism ----
for s, bk in ((6, 4), (7, 5)):
    n, adj = h_graph(s, 1)
    check(booksize(n, adj) == bk, f"H_{{{s},1}} bk={bk}")
    check(all(len(adj[v]) == 2 * bk + 2 for v in range(n)),
          f"H_{{{s},1}} d=2bk+2")
    check(n == 3 * bk + 6, f"H_{{{s},1}} n=3bk+6")
    lam_values = set()
    for v in range(n):
        R = [u for u in range(n) if u != v and u not in adj[v]]
        check(len(R) == bk + 3, f"H_{{{s},1}} |R_v|=bk+3")
        dist = sorted(len(adj[v] & adj[u]) for u in R)
        check(dist == [bk + 1, bk + 1] + [2 * bk] * (bk + 1),
              f"H_{{{s},1}} dichotomy distribution at v={v}")
        lam_values.update(dist)
    check(lam_values == {bk + 1, 2 * bk},
          f"H_{{{s},1}} lam values exactly bk+1,2bk")
    # partition mechanism + C-cover inequality on every non-edge
    for v, u in itertools.combinations(range(n), 2):
        if u in adj[v]:
            continue
        A = [x for x in range(n) if x in adj[v] and x not in adj[u]]
        B = [x for x in range(n) if x not in adj[v] and x in adj[u]]
        C = [x for x in range(n) if x in adj[v] and x in adj[u]]
        D = [x for x in range(n)
             if x not in adj[v] and x not in adj[u] and x not in (v, u)]
        lam = len(C)
        r, k = len(A), len(D)
        check(len(B) == r and r + k == bk + 2 and lam == bk + k,
              f"H_{{{s},1}} partition sizes")
        check(lam <= bk + 2 or lam >= 2 * bk,
              f"H_{{{s},1}} intermediate exclusion")
        t = [sum(1 for a in A if a in adj[c]) for c in C]
        check(all(sum(1 for b in B if b in adj[c]) == tc
                  for c, tc in zip(C, t)),
              f"H_{{{s},1}} deg_A(c)=deg_B(c)")
        check(sum(t) == r * bk, f"H_{{{s},1}} sum t_c=r*bk")
        check(sum(tc * tc for tc in t) >= r * bk * (r - 1),
              f"H_{{{s},1}} C-cover inequality")
        for a in A:
            Nc = [c for c in C if c in adj[a]]
            check(all(y not in adj[x]
                      for x, y in itertools.combinations(Nc, 2)),
                  f"H_{{{s},1}} N_C(a) independent")
            M = [c for c in C if c not in adj[a]]
            eC = sum(1 for x, y in itertools.combinations(C, 2)
                     if y in adj[x])
            check(2 * sum(sum(1 for y in C if y in adj[c])
                          for c in M) >= 2 * eC,
                  f"H_{{{s},1}} M_a vertex cover count")

# ---- arithmetic cores of the three excluded values ----
# bk=4, lam=7: r=3,k=3; D-count deficit (k-1)(bk+1-k)-(bk+1)=-1
bk, lam, r, k = 4, 7, 3, 3
check((k - 1) * (bk + 1 - k) - (bk + 1) == -1,
      "bk=4 lam=7 D-count short by one")
# cross(A,B)=w, cross(D,D)=2w-16, w<=9 forces w in {8,9}
check([w for w in range(10) if 2 * w - 16 >= 0] == [8, 9],
      "bk=4 lam=7 w in {8,9}")
# w=9: D-edge pages >= 13-((13-(10-dx))+(13-(10-dy))) = 7-(dx+dy) >= 5
check(all(7 - (dx + dy) >= 5
          for dx in range(3) for dy in range(3) if dx + dy <= 2),
      "bk=4 w=9 D-edge common neighbours >=5 > pages=4")
# w=8: cover sum t^2>=24, sum alpha*beta>=15, page sum<=39,
# equality forces sum alpha^2>=17>15
check(3 * 4 * 2 == 24, "bk=4 cover bound 24")
ab_min = min(sum(a[i] * b[i] for i in range(3))
             for a in itertools.product(range(4), repeat=3)
             for b in itertools.product(range(4), repeat=3)
             if sum(a) == 7 and sum(b) == 7)
check(ab_min == 15, "bk=4 sum alpha*beta>=15")
a2_min = min(sum(x * x for x in a)
             for a in itertools.product(range(4), repeat=3)
             if sum(a) == 7)
check(a2_min == 17, "bk=4 sum alpha^2>=17")
# bk=5, lam=8: r=4,k=3, cover 60, t in [2,4], sum t=20, 8 terms
check(4 * 5 * 3 == 60, "bk=5 lam=8 cover bound 60")
t2_max = max(sum(x * x for x in t)
             for t in itertools.product(range(2, 5), repeat=8)
             if sum(t) == 20)
check(t2_max == 56 and t2_max < 60, "bk=5 lam=8 t bounds kill cover")
# bk=5, lam=9: r=3,k=4, cover 30, alpha*beta>=18, page sum 45
check(3 * 5 * 2 == 30, "bk=5 lam=9 cover bound 30")
ab_min9 = min(sum(a[i] * b[i] for i in range(4))
              for a in itertools.product(range(4), repeat=4)
              for b in itertools.product(range(4), repeat=4)
              if sum(a) == 9 and sum(b) == 9)
check(ab_min9 == 18 and 30 + 18 > 45,
      "bk=5 lam=9 cover+alpha*beta exceeds page sum 45")
# D-count tightness at bk=5: deficit zero both values
for lam, k in ((8, 3), (9, 4)):
    check((k - 1) * (5 + 1 - k) - 6 == 0,
          f"bk=5 lam={lam} D-count exactly tight")

# ---- boundary: bk=3, low-independence step fails (2bk=bk+3) ----
check(2 * 3 == 3 + 3, "bk=3 low independence boundary")
n, adj = h_graph(5, 1)
check(booksize(n, adj) == 3, "H_{5,1} bk=3")
lam_values = {len(adj[v] & adj[u]) for v in range(n)
              for u in range(n) if u != v and u not in adj[v]}
check(lam_values == {4, 6}, "H_{5,1} lam in {4,6} (example only)")

# ---- falsifiers ----
# lam=7 does not occur in H_{6,1}; lam=8,9 do not occur in H_{7,1}
n, adj = h_graph(6, 1)
check(7 not in {len(adj[v] & adj[u]) for v in range(n)
                for u in range(n) if u != v and u not in adj[v]},
      "falsifier: no lam=7 in H_{6,1}")
n, adj = h_graph(7, 1)
vals = {len(adj[v] & adj[u]) for v in range(n)
        for u in range(n) if u != v and u not in adj[v]}
check(8 not in vals and 9 not in vals,
      "falsifier: no lam=8,9 in H_{7,1}")
# H_{6,2} has a=4: d != 2bk+2, hypothesis fails
n, adj = h_graph(6, 2)
bk = booksize(n, adj)
check(len(adj[0]) != 2 * bk + 2, "falsifier: H_{6,2} a!=2")
# toggled H_{6,1} is irregular: equality structure broken
n, adj = h_graph(6, 1)
adj = [set(a) for a in adj]
adj[0].discard(7)
adj[7].discard(0)
check(len({len(a) for a in adj}) > 1, "falsifier: toggled H_{6,1}")

print("a2_small_controls PASS")
