#!/usr/bin/env python3
"""Controls for Equality.lean (Edwards equality classification layer).

Claim: an Edwards-equality graph (regular of degree d, every edge in
exactly bk triangles, every vertex adjacent to 1 or 2 vertices of
every triangle, 3d = n + 3bk, n < 6bk) has, for a := d - 2bk:
  d = a + 2bk, n = 3(a + bk), a < bk, a EVEN (a = 1 impossible),
  every edge has exactly a common non-neighbours,
  a = 0  =>  non-adjacency is an equivalence with classes of size bk
             (the graph is K_{bk,bk,bk}).
Families: H_{s,t} has a = 2t; K_{t,t,t} has a = 0.
Explicit raises only; must pass under python3 -O.
"""
import itertools
import sys

sys.setrecursionlimit(10000)


def check(cond, msg):
    if not cond:
        raise SystemExit(f"CONTROL FAILURE: {msg}")


def analyze(n, adj):
    deg = [len(adj[v]) for v in range(n)]
    e = sum(deg) // 2
    pages = {}
    bk = 0
    for x in range(n):
        for y in adj[x]:
            p = len(adj[x] & adj[y])
            pages[(x, y)] = p
            bk = max(bk, p)
    return deg, e, pages, bk


def check_equality_graph(n, adj, label):
    """Verify the full Equality.lean conclusion on a concrete graph."""
    deg, e, pages, bk = analyze(n, adj)
    check(4 * e > n * n, f"{label}: hypothesis 4e>n^2")
    check(6 * e == n * n + 3 * n * bk, f"{label}: Edwards equality")
    check(len(set(deg)) == 1, f"{label}: regular")
    d = deg[0]
    check(all(p == bk for p in pages.values()), f"{label}: constant pages")
    a = d - 2 * bk
    check(a >= 0, f"{label}: a>=0")
    check(n == 3 * (a + bk), f"{label}: n=3(a+bk)")
    check(a < bk, f"{label}: a<bk")
    check(a % 2 == 0, f"{label}: a even (a={a})")
    # every edge: exactly a common non-neighbours
    for x in range(n):
        for y in adj[x]:
            non = sum(1 for z in range(n) if z not in adj[x] and z not in adj[y])
            check(non == a, f"{label}: common non-neighbours of edge = a")
    # triangle partition: only-x count = a; hit pattern 1 or 2
    tris = [(x, y, z) for x, y, z in itertools.combinations(range(n), 3)
            if y in adj[x] and z in adj[x] and z in adj[y]]
    check(len(tris) > 0, f"{label}: has a triangle")
    for (x, y, z) in tris:
        only = sum(1 for w in range(n)
                   if w in adj[x] and w not in adj[y] and w not in adj[z])
        check(only == a, f"{label}: only-x count = a")
        for w in range(n):
            hits = (w in adj[x]) + (w in adj[y]) + (w in adj[z])
            check(hits in (1, 2), f"{label}: triangle hit 1 or 2")
        # six-part partition: only parts size a, pair parts size bk,
        # pair parts independent, complete bipartite only-x <-> pair-yz,
        # only-x vertex has exactly a neighbours in other only parts
        tri = (x, y, z)
        parts = {}
        for w in range(n):
            pat = tuple(w in adj[t] for t in tri)
            parts.setdefault(pat, []).append(w)
        check(set(parts) <= {(1,0,0),(0,1,0),(0,0,1),
                             (0,1,1),(1,0,1),(1,1,0)},
              f"{label}: at most six patterns")
        for pat in [(1,0,0),(0,1,0),(0,0,1)]:
            check(len(parts.get(pat, [])) == a,
                  f"{label}: only part size a")
            parts.setdefault(pat, [])
        for pat in [(0,1,1),(1,0,1),(1,1,0)]:
            check(len(parts.get(pat, [])) == bk,
                  f"{label}: pair part size bk")
            parts.setdefault(pat, [])
            for v, w in itertools.combinations(parts[pat], 2):
                check(w not in adj[v], f"{label}: pair part independent")
        for only_pat, pair_pat in [((1,0,0),(0,1,1)), ((0,1,0),(1,0,1)),
                                   ((0,0,1),(1,1,0))]:
            for v in parts[pair_pat]:
                check(all(u in adj[v] for u in parts[only_pat]),
                      f"{label}: complete bipartite only<->pair")
        for i, only_pat in enumerate([(1,0,0),(0,1,0),(0,0,1)]):
            others = [p for j, p in enumerate([(1,0,0),(0,1,0),(0,0,1)])
                      if j != i]
            for u in parts[only_pat]:
                cnt = sum(1 for pat in others for w in parts[pat]
                          if w in adj[u])
                check(cnt == a, f"{label}: other-only neighbours = a")
        # book pages independent: common neighbours of an edge
        for u in adj[x]:
            common = adj[x] & adj[u]
            for v, w in itertools.combinations(sorted(common), 2):
                check(w not in adj[v], f"{label}: pages independent")
    # cross count parity mechanism at v=0: d*a = sum of complement degrees
    v = 0
    comp = [u for u in range(n) if u not in adj[v]]  # includes v
    cross = sum(1 for w in adj[v] for u in comp if u not in adj[w])
    check(cross == d * a, f"{label}: cross = d*a")
    comp_deg_sum = sum(sum(1 for w in comp if w in adj[u]) for u in comp)
    check(cross == comp_deg_sum, f"{label}: cross = complement degree sum")
    check(comp_deg_sum % 2 == 0, f"{label}: complement degree sum even")
    if a == 0:
        # K_{bk,bk,bk}: non-adjacency equivalence, classes size bk
        for x in range(n):
            cls = [w for w in range(n) if w not in adj[x]]
            check(len(cls) == bk, f"{label}: class size bk")
            for z in cls:
                check(all((w not in adj[z]) == (w not in adj[x])
                          for w in range(n)),
                      f"{label}: non-adjacency transitive")
    return a, bk, d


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


def kttt(t):
    n = 3 * t
    adj = [set() for _ in range(n)]
    for x, y in itertools.combinations(range(n), 2):
        if x // t != y // t:
            adj[x].add(y)
            adj[y].add(x)
    return n, adj


# ---- positive: the two families -------------------------------------------
for s in range(5, 9):
    for t in range(1, 4):
        n, adj = h_graph(s, t)
        a, bk, d = check_equality_graph(n, adj, f"H_{{{s},{t}}}")
        check(a == 2 * t and bk == (s - 2) * t, f"H_{{{s},{t}}}: a=2t")
for t in range(1, 6):
    n, adj = kttt(t)
    a, bk, d = check_equality_graph(n, adj, f"K_{{{t},{t},{t}}}")
    check(a == 0 and bk == t and d == 2 * t, f"K_{{{t},{t},{t}}}: a=0")

# ---- positive: exhaustive all graphs n <= 6 -------------------------------
eq_count = 0
for n in range(1, 7):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for i, (x, y) in enumerate(pairs):
            if mask >> i & 1:
                adj[x].add(y)
                adj[y].add(x)
        deg, e, pages, bk = analyze(n, adj)
        if 4 * e > n * n and 6 * e == n * n + 3 * n * bk:
            eq_count += 1
            a, _, _ = check_equality_graph(n, adj, f"exhaustive n={n}")
            check(a == 0, "n<=6 equality forces a=0 (K_{2,2,2} type)")
check(eq_count > 0, "exhaustive found equality graphs")

# ---- exhaustive backtracking search for prescribed (n, d, bk) -------------
def search_count(n, d, bk, limit=1):
    """Count (up to limit) d-regular graphs, every edge in exactly bk
    triangles and exactly a=d-2bk common non-neighbours.
    Symmetry: N(0) = {1..d}; row 1 pattern fixed by counts."""
    a = d - 2 * bk
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    adj = [[-1] * n for _ in range(n)]
    for i in range(n):
        adj[i][i] = 0
    deg = [0] * n
    rem = [n - 1] * n
    sols = [0]

    def pair_ok(x, y):
        if adj[x][y] != 1:
            return True
        cG = pG = cB = pB = 0
        for z in range(n):
            if z == x or z == y:
                continue
            xz, yz = adj[x][z], adj[y][z]
            if xz == 1 and yz == 1:
                cG += 1
            elif xz != 0 and yz != 0:
                pG += 1
            if xz == 0 and yz == 0:
                cB += 1
            elif xz != 1 and yz != 1:
                pB += 1
        return cG <= bk <= cG + pG and cB <= a <= cB + pB

    def rec(idx):
        if sols[0] >= limit:
            return
        if idx == len(pairs):
            if all(deg[i] == d for i in range(n)):
                sols[0] += 1
            return
        x, y = pairs[idx]
        if x == 0:
            vals = [1 if y <= d else 0]
        elif x == 1:
            if y <= d:
                vals = [1 if y <= 1 + bk else 0]
            else:
                vals = [1 if y <= d + (a + bk - 1) else 0]
        else:
            vals = []
            for v in (1, 0):
                if v == 1 and (deg[x] >= d or deg[y] >= d):
                    continue
                if v == 0 and (deg[x] + rem[x] - 1 < d
                               or deg[y] + rem[y] - 1 < d):
                    continue
                vals.append(v)
        for v in vals:
            adj[x][y] = adj[y][x] = v
            deg[x] += v
            deg[y] += v
            rem[x] -= 1
            rem[y] -= 1
            ok = (deg[x] + rem[x] >= d and deg[y] + rem[y] >= d
                  and all(pair_ok(min(x, u), max(x, u))
                          for u in range(n) if u != x)
                  and all(pair_ok(min(y, u), max(y, u))
                          for u in range(n) if u != y))
            if ok:
                rec(idx + 1)
            adj[x][y] = adj[y][x] = -1
            deg[x] -= v
            deg[y] -= v
            rem[x] += 1
            rem[y] += 1

    rec(0)
    return sols[0]


# a = 1 is impossible: exhaustive confirmation at n = 9 and n = 15
check(search_count(9, 5, 2) == 0, "no (n,d,bk)=(9,5,2) a=1 graph")
check(search_count(15, 9, 4) == 0, "no (n,d,bk)=(15,9,4) a=1 graph")
# a = 0 exists (K_{t,t,t}) at n = 6, 9, 12
check(search_count(6, 4, 2) >= 1, "(6,4,2) exists")
check(search_count(9, 6, 3) >= 1, "(9,6,3) exists")
check(search_count(12, 8, 4) >= 1, "(12,8,4) exists")
# a = 2 exists at n = 15 (H_{5,1} parameters)
check(search_count(15, 8, 3) >= 1, "(15,8,3) a=2 exists")

# ---- falsifiers / boundaries ----------------------------------------------
# Boundary a = bk: H_{4,1} has 4e = n^2, excluded by strict hypothesis;
# a < bk fails there, so the jump hypothesis is essential.
n, adj = h_graph(4, 1)
deg, e, pages, bk = analyze(n, adj)
check(4 * e == n * n and deg[0] - 2 * bk == bk,
      "boundary H_{4,1}: a=bk at 4e=n^2")
# a odd with regular + constant pages but wrong parameters: Petersen
# (d=3, bk=0, a=3) -- parameter equation 3d=n+3bk fails (9 != 10).
pet = [set() for _ in range(10)]
for i in range(5):
    for x, y in [(i, (i + 1) % 5), (i, i + 5), (5 + i, 5 + (i + 2) % 5)]:
        pet[x].add(y)
        pet[y].add(x)
deg, e, pages, bk = analyze(10, pet)
check(len(set(deg)) == 1 and bk == 0 and deg[0] - 2 * bk == 3,
      "Petersen: a=3 odd outside equality parameters")
check(3 * deg[0] != 10 + 3 * bk, "Petersen: parameter equation fails")
# a = 0 parameters but nonPages != 0: complement of Petersen
# (d=6, bk=3, a=0, n=10 != 9); non-adjacency (= Petersen adjacency)
# is not transitive, so a=0 classification needs nonPages=0, not just a=0
# arithmetic.
comp = [set(range(10)) - {x} - pet[x] for x in range(10)]
deg, e, pages, bk = analyze(10, comp)
check(len(set(deg)) == 1 and deg[0] == 6 and bk == 3,
      "complement Petersen: d=6 bk=3")
x = 0
y = next(iter(comp[x]))
non = sum(1 for z in range(10) if z not in comp[x] and z not in comp[y])
check(non == 1, "complement Petersen: edge has 1 common non-neighbour != a=0")
check(any(z not in comp[x] and any(w not in comp[z] and w in comp[x]
                                   for w in range(10))
          for z in range(10)),
      "complement Petersen: non-adjacency not transitive")
# Dropping regularity breaks it: H_{5,1} plus one toggled edge.
n, adj = h_graph(5, 1)
adj[0].add(5)  # same column: non-edge in H_{5,1}
adj[5].add(0)
deg, e, pages, bk = analyze(n, adj)
check(len(set(deg)) > 1, "toggled H_{5,1}: irregular")
check(6 * e != n * n + 3 * n * bk, "toggled H_{5,1}: equality broken")
# Small-n arithmetic: (n,a,bk) with n=3(a+bk), a<bk, a even, n<=15
small = [(n, a, bk) for bk in range(1, 8) for a in range(0, bk)
         if a % 2 == 0 and (n := 3 * (a + bk)) <= 15]
check(all(a == 0 or (n, a, bk) == (15, 2, 3) for n, a, bk in small),
      "small-n params: a=0 or (15,2,3)")

# Partition falsifier: deleting one only-x<->pair-yz edge in H_{5,1}
# breaks complete bipartiteness (and regularity); the a=2, bk=3
# shape alone does not force it -- equality hypotheses do.
n, adj = h_graph(5, 1)
# vertices (r,c,0) index r*5+c; triangle (0,0),(1,1),(2,2) = 0,6,12
tri = (0, 6, 12)
only_x = [w for w in range(n)
          if w in adj[0] and w not in adj[6] and w not in adj[12]]
pair_yz = [w for w in range(n)
           if w not in adj[0] and w in adj[6] and w in adj[12]]
check(len(only_x) == 2 and len(pair_yz) == 3, "H_{5,1}: a=2 pair=3")
check(all(u in adj[v] for v in pair_yz for u in only_x),
      "H_{5,1}: complete bipartite before toggle")
u0, v0 = only_x[0], pair_yz[0]
adj[u0].discard(v0); adj[v0].discard(u0)
check(not all(u in adj[v] for v in pair_yz for u in only_x),
      "toggled H_{5,1}: complete bipartite fails")
deg, e, pages, bk = analyze(n, adj)
check(len(set(deg)) > 1, "toggled H_{5,1}: irregular after deletion")
# Boundary: H_{4,1} has a=bk=2, so bk>2 in a_two_triangle_partition
# is exactly the strict jump hypothesis.
n, adj = h_graph(4, 1)
deg, e, pages, bk = analyze(n, adj)
check(deg[0] - 2 * bk == 2 and bk == 2, "boundary H_{4,1}: a=2 bk=2")

print(f"equality controls PASS (exhaustive n<=6 equality graphs: {eq_count})")
