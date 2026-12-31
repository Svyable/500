#!/usr/bin/env python3
"""Exact-rational controls for WhiteTransferStep.lean / WhiteTransfer.lean.

Checks (all with fractions.Fraction, no floats in assertions):
  1. step-profile energy, computed exactly from the piecewise-linear
     autoconvolution, satisfies 1/2 <= energy <= L*Q/|P|^4;
  2. for every B3 subset A of [1,12] and u in {1..4}:
       Q <= 2 m (u^4 + u^3 D)  and  D^2 <= 16 m^2 u;
  3. falsifier: the non-B3 interval [1..k] violates Q <= 2m(u^4+u^3 D);
  4. constants: (2/0.574639607151) < (2/0.574636066), cube < 1.51547^3,
     decic ceiling 2/E_decic > 3.4631.
Run with and without -O (no bare asserts carry logic).
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import sys


def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def is_b3(A):
    seen = {}
    for t in combinations_with_replacement(sorted(A), 3):
        s = sum(t)
        if s in seen:
            return False
        seen[s] = t
    return True


def cells(A, u):
    return [a + i for a in A for i in range(u)]


def quad_energy(pos):
    from collections import Counter
    c = Counter(p + q for p in pos for q in pos)
    return sum(v * v for v in c.values()), c


def near_pairs(A, u):
    return sum(1 for a in A for c in A if abs(a - c) <= 2 * u)


def step_energy(pos, L):
    """Exact energy of stepF: f*f = K^2 sum_n c_n T(t+1-nh), T tent of
    width 2h height h; int T_n^2 = 2h^3/3, int T_n T_{n+1} = h^3/6."""
    S = len(pos)
    K = F(L, S)
    h = F(1, L)
    _, c = quad_energy(pos)
    diag = sum(F(2, 3) * h ** 3 * v * v for v in c.values())
    off = sum(2 * F(1, 6) * h ** 3 * c[n] * c.get(n + 1, 0) for n in c)
    return K ** 4 * (diag + off)


def main():
    # 1. analytic lemma, exact
    tested = 0
    for A in [[1], [1, 2], [1, 2, 5], [1, 2, 5, 11], [1, 3, 8, 19], [2, 7, 9]]:
        for u in (1, 2, 3):
            N = max(A)
            L = N + u + 1
            pos = cells(A, u)
            Q, _ = quad_energy(pos)
            E = step_energy(pos, L)
            check(E >= F(1, 2), f"energy floor A={A} u={u}")
            check(E <= F(L * Q, len(pos) ** 4), f"step bound A={A} u={u} E={E}")
            tested += 1
    # 2. counting chain over all B3 subsets of [1,12]
    nb3 = 0
    for r in range(1, 7):
        for A in combinations(range(1, 13), r):
            if not is_b3(A):
                continue
            nb3 += 1
            m = len(A)
            for u in range(1, 5):
                Q, _ = quad_energy(cells(A, u))
                D = near_pairs(A, u)
                check(Q <= 2 * m * (u ** 4 + u ** 3 * D), f"Q bound A={A} u={u}")
                check(D * D <= 16 * m * m * u, f"window A={A} u={u}")
    # 3. falsifier: B3 is load-bearing
    fals = None
    for k in range(2, 40):
        A = list(range(1, k + 1))
        for u in (1, 2):
            Q, _ = quad_energy(cells(A, u))
            if Q > 2 * k * (u ** 4 + u ** 3 * near_pairs(A, u)):
                fals = (k, u)
                break
        if fals:
            break
    check(fals is not None and not is_b3(range(1, fals[0] + 1)), "falsifier found")
    check(not is_b3([1, 2, 3]), "{1,2,3} not B3")
    # 4. constants
    R, W = F("0.574639607151"), F("0.574636066")
    check(2 / R < 2 / W, "ultra < white (cubes)")
    check(2 / R < F("1.51547") ** 3, "ultra cube < 1.51547^3")
    E_dec = F(59498424346652682120390662899, 103026745486901486250000000000)
    check(F("3.4631") * E_dec < 2, "ceiling cube")
    print(f"ok: {tested} exact step-energy checks, {nb3} B3 sets x 4 shifts, "
          f"falsifier [1..{fals[0]}] u={fals[1]}, constants")


if __name__ == "__main__":
    main()
