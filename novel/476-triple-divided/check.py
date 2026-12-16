#!/usr/bin/env python3
"""Exact checker for the triple-repartition divided count (char 3).

Definitions (see README.md): three rainbow bases B1,B2,B3, columns by
colour i=0..5.  A triple repartition pi in (S3)^6 gives new basis k the
column v^{(pi_i(k))}_i in colour i.  Weight w(pi) = (prod_i sgn pi_i)
prod_k det(new basis k).  Cyclic label shift preserves w and acts
freely; D = sum of w over orbit representatives pi_0 in {id, (0 1)}
(15552 reps), F = 3D.  Coefficient theorem (check.cpp): F = 48 G, so
D = 16 G.  Sufficient test: G + det(B1)det(B2)det(B3) != 0 mod 3
implies a nonconstant triple repartition into bases mod 3 exists.

This checker verifies, with exact integer arithmetic and explicit
raises (safe under python3 -O):
  * D divisible by 16 on random integer basis triples mod 3 lifts and
    on controls (identical bases D=0; two equal bases D=0);
  * the sufficient-test implication against an independent echelon-DP
    existence search for a nonconstant repartition mod 3;
  * the test is not necessary: at least one seeded trial has a
    nonconstant repartition but G + detprod = 0 mod 3 (falsifier
    control for necessity);
  * no triple-rigid example (no nonconstant repartition) in the seeded
    trials -- computational evidence only, not a proof.
"""
import itertools
import random
import sys

S3 = list(itertools.permutations(range(3)))
REPS = [p for p in itertools.product(S3, repeat=6)
        if p[0] in [(0, 1, 2), (1, 0, 2)]]


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def sgn(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


def det_int(rows):
    """Exact determinant of a 6x6 integer matrix (Bareiss)."""
    A = [row[:] for row in rows]
    n = 6
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if piv is None:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def det_of_cols(cols):
    return det_int([[cols[i][r] for i in range(6)] for r in range(6)])


def divided_count(B):
    """D = sum of w(pi) over orbit representatives.  B[t][i] = column."""
    total = 0
    for pis in REPS:
        w = 1
        for p in pis:
            w *= sgn(p)
        for k in range(3):
            w *= det_of_cols([B[pis[i][k]][i] for i in range(6)])
            if w == 0:
                break
        total += w
    return total


def exists_nonconstant(B):
    """Independent search mod 3: nonconstant pi with all three new
    bases of rank 6, via incremental echelon forms over colours."""
    def insert(form, v):
        v = [x % 3 for x in v]
        for piv, row in form:
            if v[piv]:
                f = v[piv] * pow(row[piv], -1, 3) % 3
                v = [(v[j] - f * row[j]) % 3 for j in range(6)]
        piv = next((j for j in range(6) if v[j]), None)
        if piv is None:
            return None
        return tuple(sorted(form + ((piv, tuple(v)),)))

    stack = [(0, ((), (), ()), ())]
    while stack:
        i, forms, pis = stack.pop()
        if i == 6:
            if all(len(f) == 6 for f in forms) and len(set(pis)) > 1:
                return True
            continue
        for p in S3:
            nf = []
            ok = True
            for k in range(3):
                f = insert(forms[k], B[p[k]][i])
                if f is None:
                    ok = False
                    break
                nf.append(f)
            if ok:
                stack.append((i + 1, tuple(nf), pis + (p,)))
    return False


def evaluate(B, label):
    D = divided_count(B)
    check(D % 16 == 0, f"{label}: D={D} not divisible by 16")
    G = D // 16
    detprod = 1
    for t in range(3):
        detprod *= det_of_cols(B[t])
    fire = (G + detprod) % 3 != 0
    nonconst = exists_nonconstant(B)
    check(not fire or nonconst,
          f"{label}: test fired but no nonconstant repartition")
    return fire, nonconst


def main():
    check(len(REPS) == 15552, "representative count")
    ident = [tuple(1 if r == i else 0 for r in range(6)) for i in range(6)]

    # Boundary controls.
    fire, nonconst = evaluate([ident, ident, ident], "identical")
    check(fire and nonconst, "identical bases: test must fire, "
                             "nonconstant repartition exists")
    print("control identical bases: D=0, G+detprod=1 mod 3, fires")

    rng = random.Random(42)
    # Two-equal-bases control: F = 0 (antisymmetriser with a repeat).
    while True:
        B2 = [[tuple(rng.randrange(3) for _ in range(6))
               for _ in range(6)] for _ in range(2)]
        if all(det_of_cols(B2[t]) % 3 for t in range(2)):
            break
    D = divided_count([B2[0], B2[0], B2[1]])
    check(D == 0, f"two equal bases: D={D} != 0")
    print("control two equal bases: D=0")

    # Monomial control: B2 = 6-cycle, B3 = inverse 6-cycle.
    def perm_cols(p):
        return [tuple(1 if r == p[i] else 0 for r in range(6))
                for i in range(6)]
    cyc = (1, 2, 3, 4, 5, 0)
    inv = (5, 0, 1, 2, 3, 4)
    fire, nonconst = evaluate(
        [ident, perm_cols(cyc), perm_cols(inv)], "monomial")
    print(f"control monomial 6-cycle/inverse: fire={fire} "
          f"nonconst={nonconst}")

    # Seeded random trials over F3 (lifts 0..2, bases mod 3).
    rng = random.Random(42)
    trials = 8
    fires = nonconsts = not_necessary = rigid = 0
    done = 0
    while done < trials:
        B = [[[rng.randrange(3) for _ in range(6)]
              for _ in range(6)] for _ in range(3)]
        B = [[tuple(B[t][i]) for i in range(6)] for t in range(3)]
        if not all(det_of_cols(B[t]) % 3 for t in range(3)):
            continue
        fire, nonconst = evaluate(B, f"trial {done}")
        fires += fire
        nonconsts += nonconst
        not_necessary += nonconst and not fire
        rigid += not nonconst
        done += 1
    print(f"random F3 trials: {trials}, test fired {fires}, "
          f"nonconstant exists {nonconsts}, "
          f"exists-but-test-silent {not_necessary}, rigid {rigid}")
    check(not_necessary >= 1,
          "falsifier control: expected a trial where a nonconstant "
          "repartition exists but the test is silent (not necessary)")
    check(rigid == 0,
          "a triple-rigid example was found; update README verdict")
    print("ALL PYTHON CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
