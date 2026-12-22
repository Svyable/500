#!/usr/bin/env python3
"""Independent exact checker for the char-3 triple-rigidity lane.

Labels: computational (exact arithmetic over F_3, deterministic).
Positive, falsifier and boundary controls; explicit raises so
python3 -O cannot strip the guards.
"""
import itertools
import random
import sys


def expect(cond, msg):
    if not cond:
        raise AssertionError(msg)


def parse(s):
    return [[int(ch) for ch in row] for row in s.strip(";").split(";")]


def det3(M):
    """Determinant mod 3 via Bareiss fraction-free elimination."""
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(5):
        piv = next((r for r in range(k, 6) if A[r][k]), None)
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[5][5] % 3


PERMS = list(itertools.permutations(range(3)))
SGN = {p: (1 if sum(1 for a in range(3) for b in range(a + 1, 3)
                     if p[a] > p[b]) % 2 == 0 else -1) for p in PERMS}


def analyse(A, C):
    """Return (valid, nonconstant, D, detprod) for bases I, A, C.

    D is the divided-count numerator from novel/476-triple-divided:
    signed sum over representatives pi_0 in {id, (0 1)}, D = 16 G.
    """
    bases = [[[int(i == j) for j in range(6)] for i in range(6)], A, C]
    valid = nonconst = D = 0
    for pi in itertools.product(PERMS, repeat=6):
        ds = [det3([[bases[pi[i][k]][r][i] for i in range(6)]
                    for r in range(6)]) for k in range(3)]
        if all(ds):
            valid += 1
            if len(set(pi)) > 1:
                nonconst += 1
        if pi[0] in [(0, 1, 2), (1, 0, 2)]:
            w = 1
            for p in pi:
                w *= SGN[p]
            for d in ds:
                w *= d if d != 2 else -1
            D += w
    detprod = 1
    for B in bases:
        d = det3(B)
        detprod *= d if d != 2 else -1
    return valid, nonconst, D, detprod


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(6)) % 3
             for j in range(6)] for i in range(6)]


def tr(A):
    return sum(A[i][i] for i in range(6)) % 3


def H(Bs):
    p = [[tr(mm(Bs[i], Bs[j])) for j in range(4)] for i in range(4)]
    tot = 2 * (p[0][1] * p[2][3] + p[0][2] * p[1][3] + p[0][3] * p[1][2])
    for perm in itertools.permutations([1, 2, 3]):
        M = Bs[0]
        for i in perm:
            M = mm(M, Bs[i])
        tot += tr(M)
    return tot % 3


def main():
    # 1. Certificate: non-monomial triple attaining 42.
    A = parse("100121;202012;211211;000021;000002;001011;")
    C = parse("002200;200001;101011;220000;020000;220100;")
    expect(det3(A) != 0 and det3(C) != 0, "certificate invertible")
    supp = [sum(1 for row in B for x in row if x) for B in (A, C)]
    expect(all(s > 6 for s in supp), "certificate non-monomial")
    valid, nonconst, D, detprod = analyse(A, C)
    expect((valid, nonconst) == (48, 42),
           f"certificate counts {(valid, nonconst)} != (48, 42)")
    expect(D % 16 == 0, "D divisible by 16")
    expect((D // 16 + detprod) % 3 == 1,
           "G + detprod = 1 mod 3 (divided test fires)")
    print(f"1. certificate valid=48 nonconstant=42 support={supp} "
          f"D={D} G+detprod=1 mod 3")

    # 2. Boundary: identical bases, everything valid, D = 0.
    I = [[int(i == j) for j in range(6)] for i in range(6)]
    valid, nonconst, D, detprod = analyse(I, I)
    expect((valid, nonconst, D) == (46656, 46650, 0),
           "identical bases counts")
    print("2. identical bases valid=46656 nonconstant=46650 D=0")

    # 3. Falsifier: singular trap must be rejected, not scored rigid.
    Csing = parse("112000;001000;111110;021002;222000;202000;")
    expect(det3(Csing) == 0, "singular trap is singular")
    print("3. singular trap detected (det = 0)")

    # 4. H flag witness, numeric: random strictly-upper entries with
    #    the Lean diagonal patterns give H = 2; equal diagonals give 0.
    rng = random.Random(20261222)
    diags = [[1, 2, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0],
             [0, 0, 1, 2, 0, 0], [0, 0, 1, 2, 0, 0]]
    for _ in range(50):
        Bs = []
        for d in diags:
            B = [[0] * 6 for _ in range(6)]
            for i in range(6):
                B[i][i] = d[i]
                for j in range(i + 1, 6):
                    B[i][j] = rng.randrange(3)
            Bs.append(B)
        expect(all(tr(B) == 0 for B in Bs), "flag witness trace zero")
        expect(H(Bs) == 2, "flag witness H = 2")
        Bs[2] = [[Bs[0][i][j] for j in range(6)] for i in range(6)]
        Bs[3] = [[Bs[1][i][j] for j in range(6)] for i in range(6)]
        expect(H(Bs) == 0, "equal-diagonal control H = 0")
    print("4. H flag witness = 2 (50 random upper parts); "
          "equal-diagonal control = 0")

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
