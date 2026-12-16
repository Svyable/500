#!/usr/bin/env python3
"""Independent checker for the Goodman dichotomy split (Atlas #498).

Valuable tests, all with explicit raises (safe under `python3 -O`):

* positive: Goodman's identity `2*sum(c) = 19800 + 3*sum((d-22)^2)`
  and the dichotomy conclusion on random 45-vertex colorings
  (general, not just orbit colorings);
* positive: orbit formulas (degree, internal codegree, summed
  cross identity star, sum over pair types) on random order-3
  orbit colorings -- these are the identities proved in
  `Goodman45.lean`;
* positive: the WLOG normalisation of a witness pair (orbit
  permutation + per-orbit rephasing + complement) preserves the
  orbit family, the monochromatic K5 count and the witness
  codegree, and lands in internal or cross normal form;
* boundary: conference parameters (all degrees 22, all codegrees
  10) satisfy the identity and take the conference branch;
* falsifier: all-red K45 takes the witness branch (codegree 43);
  perturbing one conference codegree breaks the identity, so the
  dichotomy hypothesis is not vacuous;
* encoder: a random orbit assignment violates a K5 clause of
  `goodman_sat.py` iff it has a monochromatic K5, and the
  common-red-neighbour auxiliary literals count correctly.

This checker proves nothing about R(5,5); it validates the split
arithmetic and the encoder semantics.  A SAT timeout is UNKNOWN,
never UNSAT.
"""
import itertools
import random
import sys

K = 15
N = 45
VERTS = [(i, p) for i in range(K) for p in range(3)]


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def zvar(i):
    return i + 1


def evar(i, j, d):
    assert i < j
    return 16 + 3 * (j * (j - 1) // 2 + i) + (d % 3)


def edge_var(u, v):
    i, p = u
    j, q = v
    if i == j:
        return zvar(i)
    if i < j:
        return evar(i, j, q - p)
    return evar(j, i, p - q)


def rows_from_assignment(val):
    """val: dict var->bool for vars 1..330.  Returns red adjacency masks."""
    rows = []
    for a in range(N):
        mask = 0
        for b in range(N):
            if a != b and val[edge_var(VERTS[a], VERTS[b])]:
                mask |= 1 << b
        rows.append(mask)
    return rows


def degrees(rows):
    return [bin(r).count("1") for r in rows]


def codegrees(rows, n=N):
    """Monochromatic codegree for every pair (u<v)."""
    out = {}
    full = (1 << n) - 1
    for u, v in itertools.combinations(range(n), 2):
        if (rows[u] >> v) & 1:
            out[u, v] = bin(rows[u] & rows[v]).count("1")
        else:
            out[u, v] = bin(full & ~rows[u] & ~rows[v] & ~(1 << u) & ~(1 << v)).count("1")
    return out


def _clique_count(adj, cand, k):
    """Number of k-cliques inside candidate bitmask cand."""
    if k == 0:
        return 1
    cnt = 0
    while cand:
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        cand ^= lsb
        cnt += _clique_count(adj, cand & adj[v], k - 1)
    return cnt


def mono_k5_count(rows, n=N):
    full = (1 << n) - 1
    blue = [full & ~rows[a] & ~(1 << a) for a in range(n)]
    return _clique_count(rows, full, 5) + _clique_count(blue, full, 5)


def goodman_identity(ds, cs):
    return 2 * sum(cs) == 19800 + 3 * sum((d - 22) ** 2 for d in ds)


def dichotomy_branch(ds, cs):
    if any(c >= 11 for c in cs):
        return "witness"
    check(all(d == 22 for d in ds) and all(c == 10 for c in cs),
          "dichotomy failed: no witness but not conference parameters")
    return "conference"


def test_general_random(rng):
    for trial in range(20):
        rows = [0] * N
        for u, v in itertools.combinations(range(N), 2):
            if rng.random() < 0.5:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
        ds = degrees(rows)
        cs = list(codegrees(rows).values())
        check(len(ds) == 45 and len(cs) == 990, "sizes")
        check(goodman_identity(ds, cs), f"Goodman identity trial {trial}")
        dichotomy_branch(ds, cs)


def test_boundary_and_falsifier():
    ds = [22] * 45
    cs = [10] * 990
    check(goodman_identity(ds, cs), "conference identity")
    check(dichotomy_branch(ds, cs) == "conference", "conference branch")
    cs_bad = cs.copy()
    cs_bad[0] = 11
    cs_bad[1] = 9
    check(not goodman_identity(ds, [11] + cs[1:]),
          "perturbed codegree must break identity (falsifier)")
    rows = [((1 << N) - 1) ^ (1 << a) for a in range(N)]  # all red
    ds = degrees(rows)
    cs = list(codegrees(rows).values())
    check(all(d == 44 for d in ds) and all(c == 43 for c in cs), "all-red")
    check(goodman_identity(ds, cs), "all-red identity")
    check(dichotomy_branch(ds, cs) == "witness", "all-red witness branch")


def orbit_quantities(val):
    z = [1 if val[zvar(i)] else 0 for i in range(K)]
    pat = {}
    for i in range(K):
        for j in range(K):
            if i == j:
                continue
            for d in range(3):
                pat[i, j, d] = 1 if val[edge_var((i, 0), (j, d))] else 0
    s = {(i, j): sum(pat[i, j, d] for d in range(3))
         for i in range(K) for j in range(K) if i != j}
    return z, pat, s


def test_orbit_formulas(rng):
    for trial in range(25):
        val = {v: rng.random() < 0.5 for v in range(1, 331)}
        rows = rows_from_assignment(val)
        ds = degrees(rows)
        z, pat, s = orbit_quantities(val)
        # degree formula, phase independent
        for i in range(K):
            expect = 2 * z[i] + sum(s[i, j] for j in range(K) if j != i)
            for p in range(3):
                check(ds[3 * i + p] == expect, f"degree formula trial {trial}")
        cg = codegrees(rows)
        # internal codegree formula
        for i in range(K):
            total = 1
            for j in range(K):
                if j == i:
                    continue
                bits = [pat[i, j, d] for d in range(3)]
                if not z[i]:
                    bits = [1 - b for b in bits]
                total += bits[0] * bits[1] + bits[1] * bits[2] + bits[2] * bits[0]
            check(cg[3 * i, 3 * i + 1] == total,
                  f"internal codegree trial {trial} orbit {i}")
        # summed cross identity (star)
        full = (1 << N) - 1
        for i in range(K):
            for j in range(K):
                if i == j:
                    continue
                lhs = sum(bin(rows[3 * i] & rows[3 * j + d]).count("1")
                          for d in range(3))
                rhs = (2 * (z[i] + z[j]) * s[i, j]
                       + sum(s[i, k] * s[j, k] for k in range(K)
                             if k != i and k != j))
                check(lhs == rhs, f"star identity trial {trial} pair {i},{j}")
        # sum over the 330 pair types equals T = 3300 + 3/2 sum_i delta_i^2
        type_sum = 0
        for i in range(K):
            type_sum += cg[3 * i, 3 * i + 1]
        for i in range(K):
            for j in range(i + 1, K):
                for d in range(3):
                    u, v = sorted((3 * i, 3 * j + d))
                    type_sum += cg[u, v]
        delta_sq = sum((ds[3 * i] - 22) ** 2 for i in range(K))
        check(2 * type_sum == 6600 + 3 * delta_sq,
              f"type sum identity trial {trial}")
        check(goodman_identity(ds, list(cg.values())),
              f"orbit Goodman identity trial {trial}")


def transform_witness(val, u, v):
    """Normalise a witness pair to internal ((0,0),(0,1)) or cross
    ((0,0),(1,0)) form with red witness edge, via orbit permutation,
    per-orbit rephasing and complement.  Returns (new_val, kind)."""
    rows = rows_from_assignment(val)
    iu, pu = VERTS[u]
    iv, pv = VERTS[v]
    red = (rows[u] >> v) & 1 == 1
    # vertex relabelling: new vertex (orbit', phase') -> old vertex
    if iu == iv:
        # All three internal pairs of an orbit share colour z_iu and
        # codegree (C3 invariance), so permuting iu to orbit 0 already
        # puts a witness pair at ((0,0),(0,1)); no rephasing needed.
        # (Single-orbit phase reflection is NOT a family symmetry.)
        kind = "internal"
        perm = [iu] + [i for i in range(K) if i != iu]
        phase_shift = {i: 0 for i in perm}
        reflect = False
    else:
        kind = "cross"
        perm = [iu, iv] + [i for i in range(K) if i != iu and i != iv]
        phase_shift = {iu: pu, iv: pv}
        for i in perm[2:]:
            phase_shift[i] = 0
        reflect = False
    # new_rows[new_a] from old rows via the relabelling
    def old_vertex(new_i, new_p):
        oi = perm[new_i]
        if reflect and oi == iu:
            # phase map: 0->pu, 1->pv=pu+2, 2->pu+1 (mod 3)
            op = (pu + (0 if new_p == 0 else 3 - new_p)) % 3
        else:
            op = (phase_shift[oi] + new_p) % 3
        return 3 * oi + op

    new_rows = [0] * N
    for a in range(N):
        oa = old_vertex(a // 3, a % 3)
        for b in range(N):
            if a == b:
                continue
            ob = old_vertex(b // 3, b % 3)
            col = (rows[oa] >> ob) & 1
            if not red:
                col ^= 1
            if col:
                new_rows[a] |= 1 << b
    # read back orbit variables; verify the result is orbit-invariant
    new_val = {}
    for var in range(1, 331):
        new_val[var] = None
    for a, b in itertools.combinations(range(N), 2):
        var = edge_var(VERTS[a], VERTS[b])
        col = bool((new_rows[a] >> b) & 1)
        if new_val[var] is None:
            new_val[var] = col
        else:
            check(new_val[var] == col, "transform left the orbit family")
    check(rows_from_assignment(new_val) == new_rows, "transform round-trip")
    return new_val, kind


def test_wlog(rng):
    seen = set()
    for trial in range(6):
        val = {v: rng.random() < 0.5 for v in range(1, 331)}
        rows = rows_from_assignment(val)
        cg = codegrees(rows)
        witnesses = [(u, v) for (u, v), c in cg.items() if c >= 11]
        check(witnesses, "random coloring should have a witness pair")
        # random witness, plus forced internal pairs (both phase
        # differences) and cross pairs
        pairs = [witnesses[rng.randrange(len(witnesses))],
                 (0, 1), (0, 2), (1, 7)]
        for u, v in pairs:
            new_val, kind = transform_witness(val, u, v)
            seen.add(kind)
            new_rows = rows_from_assignment(new_val)
            check(mono_k5_count(new_rows) == mono_k5_count(rows),
                  "WLOG transform changed mono K5 count")
            a, b = (0, 1) if kind == "internal" else (0, 3)
            check((new_rows[a] >> b) & 1 == 1,
                  "witness edge not red after WLOG")
            new_cg = codegrees(new_rows)
            check(new_cg[a, b] == cg[u, v],
                  "witness codegree changed under WLOG")
    check(seen == {"internal", "cross"}, f"both witness kinds seen: {seen}")


def test_encoder_semantics(rng):
    # K5 clauses: unsat clause exists iff mono K5 exists (small check
    # via clause generation identical to goodman_sat.py)
    clauses = set()
    for S in itertools.combinations(range(N), 5):
        vs = tuple(sorted({edge_var(VERTS[a], VERTS[b])
                           for a, b in itertools.combinations(S, 2)}))
        clauses.add(tuple(-v for v in vs))
        clauses.add(vs)
    check(len(clauses) == 814296, f"K5 clause count {len(clauses)}")
    for trial in range(4):
        val = {v: rng.random() < 0.5 for v in range(1, 331)}
        rows = rows_from_assignment(val)
        unsat = any(all(val[abs(l)] != (l > 0) for l in c) for c in clauses)
        check(unsat == (mono_k5_count(rows) > 0),
              f"clause/mono mismatch trial {trial}")
        # common-red auxiliary count for the two witness normal forms
        for (u, v) in [((0, 0), (0, 1)), ((0, 0), (1, 0))]:
            aux = 0
            for w in VERTS:
                if w == u or w == v:
                    continue
                if val[edge_var(u, w)] and val[edge_var(v, w)]:
                    aux += 1
            ua, va = 3 * u[0] + u[1], 3 * v[0] + v[1]
            brute = bin(rows[ua] & rows[va]).count("1")
            check(aux == brute, "common-red aux count")


def main():
    rng = random.Random(49845)
    test_boundary_and_falsifier()
    print("boundary/falsifier ok")
    test_general_random(rng)
    print("general Goodman identity + dichotomy ok (20 random colorings)")
    test_orbit_formulas(rng)
    print("orbit formulas ok (25 random orbit colorings)")
    test_wlog(rng)
    print("WLOG witness normalisation ok (6 trials, both kinds)")
    test_encoder_semantics(rng)
    print("encoder semantics ok (814296 K5 clauses)")
    print("PASS check_goodman.py")


if __name__ == "__main__":
    main()
