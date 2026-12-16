#!/usr/bin/env python3
"""Exact checker for the char-3 six-mark form F and four-operator H.

Labels: computational (exact arithmetic over F_3 / F_5, deterministic
seeds).  Positive, falsifier and boundary controls; explicit raises so
python3 -O cannot strip the guards.
"""
import itertools
import random
import sys


def expect(cond, msg):
    if not cond:
        raise AssertionError(msg)


def mm(A, B, m):
    return [[sum(A[i][k] * B[k][j] for k in range(6)) % m for j in range(6)]
            for i in range(6)]


def tr(A, m):
    return sum(A[i][i] for i in range(6)) % m


def H(Bs, m=3):
    p = [[tr(mm(Bs[i], Bs[j], m), m) for j in range(4)] for i in range(4)]
    tot = 2 * (p[0][1] * p[2][3] + p[0][2] * p[1][3] + p[0][3] * p[1][2])
    for perm in itertools.permutations([1, 2, 3]):
        cyc = (0,) + perm
        M = Bs[cyc[0]]
        for i in cyc[1:]:
            M = mm(M, Bs[i], m)
        tot += tr(M, m)
    return tot % m


def F(As, m=3):
    s = [tr(A, m) for A in As]
    tot = 0
    for singles in itertools.combinations(range(6), 2):
        rest = [i for i in range(6) if i not in singles]
        tot += s[singles[0]] * s[singles[1]] * H([As[i] for i in rest], m)
    return tot % m


def rand_basis(rng):
    B = [[int(i == j) for j in range(6)] for i in range(6)]
    Bi = [[int(i == j) for j in range(6)] for i in range(6)]
    for _ in range(40):
        i, j = rng.sample(range(6), 2)
        c = rng.choice([1, 2])
        for k in range(6):
            B[i][k] = (B[i][k] + c * B[j][k]) % 3
        for k in range(6):
            Bi[k][j] = (Bi[k][j] - c * Bi[k][i]) % 3
    return B, Bi


def proj(basis, a):
    B, Bi = basis
    return [[B[r][a] * Bi[a][c] % 3 for c in range(6)] for r in range(6)]


def diag_op(basis, eigs):
    B, Bi = basis
    return [[sum(B[r][a] * eigs[a] * Bi[a][c] for a in range(6)) % 3
             for c in range(6)] for r in range(6)]


def cyc_type(p):
    seen = [0] * 6
    lens = []
    for i in range(6):
        if not seen[i]:
            l, j = 0, i
            while not seen[j]:
                seen[j] = 1
                j = p[j]
                l += 1
            lens.append(l)
    return tuple(sorted(lens, reverse=True))


PERMS = list(itertools.permutations(range(6)))
DT = [p for p in PERMS if cyc_type(p) == (2, 2, 1, 1)]
FC = [p for p in PERMS if cyc_type(p) == (4, 1, 1)]


def E_of_M(M):
    return (2 * sum(M[0][p[0]] * M[1][p[1]] * M[2][p[2]] * M[3][p[3]]
                    * M[4][p[4]] * M[5][p[5]] for p in DT)
            + sum(M[0][p[0]] * M[1][p[1]] * M[2][p[2]] * M[3][p[3]]
                  * M[4][p[4]] * M[5][p[5]] for p in FC)) % 3


def main():
    rng = random.Random(20261216)
    expect(len(DT) == 45 and len(FC) == 90, "permutation type counts")

    # 1. F(P(a)) = E(a) = 2D + C, identical and random bases.
    ident = [([[int(i == j) for j in range(6)] for i in range(6)],
              [[int(i == j) for j in range(6)] for i in range(6)])] * 6
    for trial in range(4):
        bases = ident if trial == 0 else [rand_basis(rng) for _ in range(6)]
        T = [[[[sum(bases[j][1][aj][r] * bases[i][0][r][ai]
                     for r in range(6)) % 3
                for aj in range(6)] for ai in range(6)]
              for j in range(6)] for i in range(6)]
        labels_list = [(0, 0, 1, 1, 2, 3), (0, 1, 2, 3, 4, 5),
                       (5, 4, 3, 2, 1, 0)] + [
            tuple(rng.randrange(6) for _ in range(6)) for _ in range(20)]
        for a in labels_list:
            M = [[T[i][j][a[i]][a[j]] for j in range(6)] for i in range(6)]
            Ps = [proj(bases[i], a[i]) for i in range(6)]
            expect(F(Ps) == E_of_M(M), f"F(P(a)) != E(a) trial {trial} {a}")
        if trial == 0:
            cnt = sum(1 for a in itertools.product(range(6), repeat=6)
                      if E_of_M([[T[i][j][a[i]][a[j]] for j in range(6)]
                                 for i in range(6)]))
            expect(cnt == 16200, f"identical nonzero count {cnt} != 16200")
            a = (0, 0, 1, 1, 2, 3)
            expect(E_of_M([[int(x == y) for y in a] for x in a]) == 2,
                   "E(0,0,1,1,2,3) != 2 for identical bases")
    print("1. F(P(a)) = E(a); identical count 16200, E(0,0,1,1,2,3)=2")

    # 2. Reduction: trace-zero last four slots.
    for trial in range(6):
        bases = [rand_basis(rng) for _ in range(6)]
        As = [proj(bases[0], rng.randrange(6)), proj(bases[1], rng.randrange(6))]
        Bs = []
        for i in range(2, 6):
            e = [rng.randrange(3) for _ in range(6)]
            e[0] = (e[0] - sum(e)) % 3
            Bs.append(diag_op(bases[i], e))
        expect(all(tr(B, 3) == 0 for B in Bs), "trace-zero setup")
        expect(F(As + Bs) == H(Bs), "F_reduction numeric")
    print("2. F(A0,A1,B2..B5) = H(B2..B5) for trace-zero diagonal B")

    # 3. Shift invariance in char 3 (random matrices, every slot),
    #    and its failure in char 5 (boundary control).
    def rand_mat(m):
        return [[rng.randrange(m) for _ in range(6)] for _ in range(6)]
    for _ in range(30):
        As = [rand_mat(3) for _ in range(6)]
        slot = rng.randrange(6)
        alpha = rng.choice([1, 2])
        Bs = [list(map(list, A)) for A in As]
        for i in range(6):
            Bs[slot][i][i] = (Bs[slot][i][i] + alpha) % 3
        expect(F(As) == F(Bs), "char-3 shift invariance")
    e = lambda a, m: [[int(i == j == a) for j in range(6)] for i in range(6)]
    I5 = [[int(i == j) for j in range(6)] for i in range(6)]
    Z5 = [[0] * 6 for _ in range(6)]
    rest = [e(0, 5), e(0, 5), e(0, 5), e(0, 5), e(1, 5)]
    expect(F([I5] + rest, 5) == 2, "char-5 shift counterexample value")
    expect(F([Z5] + rest, 5) == 0, "char-5 zero slot")
    print("3. shift invariance char 3 (all slots); fails char 5 (2 vs 0)")

    # 4. H witness and degenerate controls.
    d = lambda eigs: [[eigs[i] if i == j else 0 for j in range(6)]
                      for i in range(6)]
    B = [d([1, 2, 0, 0, 0, 0]), d([1, 2, 0, 0, 0, 0]),
         d([0, 0, 1, 2, 0, 0]), d([0, 0, 1, 2, 0, 0])]
    expect(all(tr(x, 3) == 0 for x in B), "witness trace zero")
    expect(H(B) == 2, "H witness != 2")
    expect(H([Z5] * 4) == 0, "H zero control")
    # Falsifier control for necessity: H can vanish on trace-zero
    # quadruples even when E does not (identical bases, all B equal).
    expect(H([B[0]] * 4) == 0, "H(B,B,B,B) identical control")
    print("4. H witness = 2; zero and equal-quadruple controls vanish")

    # 5. H nonzero search: B_i = P_i(a) - P_i(b) sampled, random and
    #    flag-adapted (upper-triangular) bases.  Computational only.
    def flag_basis(rng):
        B = [[0] * 6 for _ in range(6)]
        for i in range(6):
            B[i][i] = rng.choice([1, 2])
            for j in range(i + 1, 6):
                B[i][j] = rng.randrange(3)
        # inverse by back-substitution over F_3
        Bi = [[0] * 6 for _ in range(6)]
        for col in range(6):
            x = [0] * 6
            for i in range(5, -1, -1):
                v = (int(i == col) - sum(B[i][j] * x[j]
                                         for j in range(i + 1, 6))) % 3
                x[i] = v * B[i][i] % 3  # B[i][i] = +-1, self-inverse
            for i in range(6):
                Bi[i][col] = x[i]
        return B, Bi

    for name, gen in [("identical", lambda: ident),
                      ("random", lambda: [rand_basis(rng) for _ in range(6)]),
                      ("flag", lambda: [flag_basis(rng) for _ in range(6)])]:
        found = 0
        trials = 200
        for _ in range(trials):
            bases = gen()
            Bs = []
            for i in range(2, 6):
                a, b = rng.sample(range(6), 2)
                e_ = [0] * 6
                e_[a], e_[b] = 1, 2
                Bs.append(diag_op(bases[i], e_))
            found += H(Bs) != 0
        print(f"5. H != 0 rate ({name}): {found}/{trials}")
        expect(found > trials // 3, f"H search rate too low: {name}")

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
