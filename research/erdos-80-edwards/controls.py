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
Stability/equality (this lane): with signed slacks
  A = 3U - nS1 (triangle-agreement excess), B = bk*Q - U,
  C = 2*bk*e - S1 (page deficit), P = nD - 4e^2 (Cauchy/variance),
  k = 6*bk - n, Delta = n^2 + 3*n*bk - 6e (Edwards deficit),
the EXACT identity 4*bk*e*Delta = 6*bk*P + n*(A + 3B + k*C) holds
(signed, every graph).  Under 4e > n^2 every slack is >= 0, so
Delta = 0 forces A = B = C = P = 0: regular, every edge has exactly
bk pages, and every vertex is adjacent to exactly 1 or 2 vertices of
every triangle.  Equality families: H_{s,t} (s >= 5) AND the complete
3-partite K_{t,t,t} (c = 1/3) -- so "equality => H_{s,t}" is FALSE.
Explicit raises only; must pass under python3 -O.
"""
import itertools
import random
from fractions import Fraction as F

counts = {"graphs": 0, "edwards_hyp": 0, "hst": 0, "equality": 0, "kttt": 0}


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
    # ---- stability identity (signed, unconditional) + slack structure ----
    A = 3 * U - n * S1
    B = bk * Q - U
    C = 2 * bk * e - S1
    P = n * D - 4 * e * e
    k = 6 * bk - n
    Delta = n * n + 3 * n * bk - 6 * e
    check(A >= 0 and B >= 0 and C >= 0 and P >= 0,
          (label, "slacks A,B,C,P >= 0", A, B, C, P))
    check(4 * bk * e * Delta == 6 * bk * P + n * (A + 3 * B + k * C),
          (label, "stability identity", n, e, bk, A, B, C, P, k, Delta))
    # A as triangle-agreement excess; C as page deficit; 2P as variance
    excess = 0
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if y in adj[x] and z in adj[x] and z in adj[y]:
                    for w in range(n):
                        agree = ((w in adj[x]) == (w in adj[y])) + \
                                ((w in adj[y]) == (w in adj[z])) + \
                                ((w in adj[z]) == (w in adj[x]))
                        check(agree in (1, 3), (label, "agree count 1 or 3", x, y, z, w, agree))
                        excess += agree - 1
    check(excess == A, (label, "A = triangle excess", excess, A))
    check(sum(bk - p for p in pages.values()) == C,
          (label, "C = page deficit", C))
    check(sum((deg[x] - deg[y]) ** 2 for x in range(n) for y in range(n)) == 2 * P,
          (label, "2P = degree variance", P))
    # Edwards, conditional
    if 4 * e > n * n:
        counts["edwards_hyp"] += 1
        check(6 * e <= n * n + 3 * n * bk,
              (label, "Edwards conditional", n, e, bk))
        check(bk >= 1 and 6 * bk > n, (label, "6bk>n under hyp", n, bk))
        check(k > 0 and Delta >= 0, (label, "k,Delta >/= 0 under hyp", k, Delta))
        # stability bounds: each slack paid for by the deficit
        check(6 * bk * P <= 4 * bk * e * Delta, (label, "P bound", P, Delta))
        check(n * A <= 4 * bk * e * Delta, (label, "A bound", A, Delta))
        check(n * k * C <= 4 * bk * e * Delta, (label, "C bound", C, Delta))
        if Delta == 0:
            counts["equality"] += 1
            check(A == 0 and B == 0 and C == 0 and P == 0,
                  (label, "equality forces all slacks 0", A, B, C, P))
            check(len(set(deg)) <= 1, (label, "equality => regular", deg))
            check(all(p == bk for p in pages.values()),
                  (label, "equality => every edge bk pages", bk))
            for x in range(n):
                for y in range(n):
                    for z in range(n):
                        if y in adj[x] and z in adj[x] and z in adj[y]:
                            for w in range(n):
                                hits = (w in adj[x]) + (w in adj[y]) + (w in adj[z])
                                check(hits in (1, 2),
                                      (label, "equality => 1-or-2 hits", x, y, z, w, hits))
    counts["graphs"] += 1
    return {"n": n, "e": e, "bk": bk, "S1": S1, "Q": Q, "U": U, "D": D,
            "Delta": max(deg) if n else 0, "A": A, "B": B, "C": C,
            "P": P, "k": k, "deficit": Delta, "deg": deg}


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

# ---- second equality family K_{t,t,t}: "equality => H_{s,t}" is FALSE ----
for t in range(1, 5):
    n = 3 * t
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if i // t != j // t]
    r = analyze(n, from_edges(n, edges), f"K{t},{t},{t}")
    counts["kttt"] += 1
    check((r["n"], r["e"], r["bk"]) == (3 * t, 3 * t * t, t), ("Kttt params", t, r))
    check(4 * r["e"] > n * n and r["deficit"] == 0, ("Kttt equality above quarter", t, r))
    check(r["A"] == r["B"] == r["C"] == r["P"] == 0, ("Kttt slacks 0", t, r))
# K_{2,2,2} (n=6) cannot be H_{s,t} with s>3: 3*s*t=6 has no such s,t
check(all(3 * s * t != 6 for s in range(4, 10) for t in range(1, 10)),
      "K222 is not H_{s,t}, s>3 (parameter falsifier)")
# boundary: H_{4,t} has deficit 0 but 4e = n^2 exactly and k = 0 --
# equality structure still holds, the jump 6bk>n does NOT (hypothesis sharp)
verts = [(i, j) for i in range(3) for j in range(4)]
idx = {v: i for i, v in enumerate(verts)}
r = analyze(12, from_edges(12, [(idx[x], idx[y]) for x, y in
            itertools.combinations(verts, 2) if x[0] != y[0] and x[1] != y[1]]), "H4,1 boundary")
check(4 * r["e"] == r["n"] ** 2 and r["k"] == 0 and r["deficit"] == 0,
      ("H4 boundary k=0, 4e=n^2", r))
# falsifier: wrong coefficient 2B (not 3B) breaks the identity where B>0.
# K_5: pages constant = bk so B=0 -- use a graph with B>0 found by search.
found = None
for mask in range(1 << 15):
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    rr = analyze(6, from_edges(6, [pairs[i] for i in range(15) if mask >> i & 1]),
                 f"coeff search {mask}")
    if rr["B"] > 0 and rr["n"] > 0:
        found = rr
        break
check(found is not None and found["B"] > 0, "found B>0 witness")
check(4 * found["bk"] * found["e"] * found["deficit"]
      != 6 * found["bk"] * found["P"]
      + found["n"] * (found["A"] + 2 * found["B"] + found["k"] * found["C"]),
      ("2B coefficient falsifier", found))
# falsifier: near-equality need not be regular / constant-pages.
# K_{2,2,2} plus one inside-part edge: deficit > 0, degrees split.
edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if i // 2 != j // 2] + [(0, 1)]
r = analyze(6, from_edges(6, edges), "K222+edge")
check(r["deficit"] > 0 and len(set(r["deg"])) > 1 and r["P"] > 0,
      ("perturbed equality: P>0 pays", r))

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
      f"{counts['hst']} H_{{s,t}} equality cases, "
      f"{counts['kttt']} K_{{t,t,t}} equality cases, "
      f"{counts['equality']} equality graphs under hypothesis "
      f"(all regular, constant pages, 1-or-2 triangle hits)")
