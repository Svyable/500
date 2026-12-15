#!/usr/bin/env python3
"""Independent exact checker (stdlib only, explicit guards).

Checks:
  * coefficient-table arithmetic and falsifiers (mutating the table
    breaks the gcd / divided-pattern claims);
  * C5 on the explicit example matrix (odd), identity and all-ones
    matrices (even), by direct enumeration of 5+1 permutations;
  * the squared placement sum is NOT determined by the marked
    projections: two explicit dimension-4 configurations with the
    same marked projections (same transition matrix M, all ones) but
    different normalised squared sums S/(prod det)^2.  Hence the
    characteristic-three squared test genuinely uses the full bases,
    unlike E(a), and cannot be reduced to the M-matrix machinery;
  * saturation-versus-decomposition abstract core: semigroup {2,3}
    contains every k in [2, 200], misses 1, and 1 = 3 - 2;
  * Lin threshold arithmetic 2*6^5 = 15552.

Passes under both `python3` and `python3 -O` (no bare asserts).
"""
import itertools
import sys
from fractions import Fraction

FAILURES = []


def expect(ok, msg):
    if not ok:
        FAILURES.append(msg)
        print("FAIL:", msg)
    else:
        print("ok:", msg)


def cycle_type(p):
    seen = [0] * len(p)
    types = []
    for i in range(len(p)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = 1
                j = p[j]
                length += 1
            types.append(length)
    return tuple(sorted(types, reverse=True))


# --- coefficient table arithmetic + falsifiers ---
table = [1536, 1536, 0, -1024, 256, -1152, 576, 6144, 768, 5376, -384]
import math

g = 0
for c in table:
    g = math.gcd(g, abs(c))
expect(g == 64, "complete six-mark gcd is 64")
expect([((c // 64) % 2) for c in table] == [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
       "divided mod-2 pattern only 5+1 odd")
expect([c % 3 for c in table] == [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0],
       "mod-3 pattern only 2^2 and 4 survive")
# Falsifier: dropping the 5+1 coefficient (the old sublist) changes gcd.
sub = [table[i] for i in (0, 1, 2, 3, 4, 10, 9, 7)]
g_sub = 0
for c in sub:
    g_sub = math.gcd(g_sub, abs(c))
expect(g_sub == 128 and g_sub != g,
       "falsifier: old sublist gcd 128 differs from complete gcd 64")
# Falsifier: hafnian / 6-cycle divided coefficients are even.
expect(table[7] // 64 == 96 and (table[7] // 64) % 2 == 0,
       "falsifier: hafnian divided coefficient even")
expect(table[10] // 64 == -6 and (table[10] // 64) % 2 == 0,
       "falsifier: 6-cycle divided coefficient even")


# --- C5 direct enumeration ---
def c5(M):
    total = 0
    for s in itertools.permutations(range(6)):
        if cycle_type(s) != (5, 1):
            continue
        prod = 1
        for i in range(6):
            prod *= M[i][s[i]]
        total += prod
    return total


example = [[1 if (j == i or (i < 5 and j == (i + 1) % 5)) else 0
            for j in range(6)] for i in range(6)]
expect(c5(example) % 2 == 1, "C5 explicit example odd")
expect(c5([[1 if i == j else 0 for j in range(6)] for i in range(6)]) == 0,
       "C5 identity zero (negative control)")
expect(c5([[1] * 6 for _ in range(6)]) == 144,
       "C5 all-ones 144 even (negative control)")
# Symmetric matrices: C5 even on random symmetric examples.
import random

rng = random.Random(7)
sym_ok = True
for _ in range(20):
    M = [[0] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(i, 6):
            M[i][j] = M[j][i] = rng.randrange(4)
    if c5(M) % 2 != 0:
        sym_ok = False
expect(sym_ok, "C5 even on 20 random symmetric matrices")


# --- squared sum not determined by marked projections (dim 4) ---
def sign(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p))
              if p[i] > p[j])
    return -1 if inv % 2 else 1


def det_int(M):
    n = len(M)
    total = 0
    for p in itertools.permutations(range(n)):
        term = sign(p)
        for i in range(n):
            term *= M[i][p[i]]
        total += term
    return total


def squared_sum(B, a):
    """S(a) = sum over placements pi_i(i)=a_i of sign(pi) D(pi)^2,
    and the normalised value S/(prod det B_i)^2."""
    n = len(B)
    perms = list(itertools.permutations(range(n)))
    choices = [[p for p in perms if p[i] == a[i]] for i in range(n)]
    coldet = {}
    for labels in itertools.product(range(n), repeat=n):
        coldet[labels] = det_int(
            [[B[i][r][labels[i]] for i in range(n)] for r in range(n)])
    total = 0
    for pis in itertools.product(*choices):
        s = 1
        for pi in pis:
            s *= sign(pi)
        D = 1
        for j in range(n):
            D *= coldet[tuple(pis[i][j] for i in range(n))]
        total += s * D * D
    prod = 1
    for i in range(n):
        prod *= det_int(B[i])
    return total, Fraction(total, prod * prod)


# Marked label 0 in every basis.  B_i = [[1,0,0,0],[x_i | C_i]] has
# marked vector v_i = (1, x_i) and dual functional phi_i = e_0^*, so
# the marked projection P_i = v_i phi_i depends only on x_i, and the
# transition matrix M_ij = phi_j(v_i) = 1 for all i, j.  Varying the
# blocks C_i (bases of ker phi_i) keeps every P_i fixed.
xs = [[-1, 2, -2], [0, -2, 1], [1, 1, 1], [-1, -2, 1]]
blocks_a = [
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[1, 1, 0], [0, 1, 1], [1, 0, 1]],
    [[2, 0, 1], [0, 1, 0], [1, 1, 0]],
    [[1, 2, 0], [0, 1, 1], [0, 0, 2]],
]
blocks_b = [
    [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
    [[1, 0, 2], [2, 1, 0], [0, 1, 1]],
    [[1, 1, 0], [0, 2, 0], [1, 0, 1]],
    [[2, 1, 0], [0, 1, 0], [1, 0, 1]],
]


def build(blocks):
    B = []
    for i in range(4):
        Bi = [[1, 0, 0, 0]]
        for r in range(3):
            Bi.append([xs[i][r]] + blocks[i][r])
        B.append(Bi)
    return B


Ba, Bb = build(blocks_a), build(blocks_b)
expect(all(det_int(Ba[i]) != 0 and det_int(Bb[i]) != 0 for i in range(4)),
       "dim-4 configurations are bases")
Sa, Ra = squared_sum(Ba, [0, 0, 0, 0])
Sb, Rb = squared_sum(Bb, [0, 0, 0, 0])
print("dim-4 squared sums:", Sa, Ra, "|", Sb, Rb)
expect(Ra != Rb,
       "squared sum not determined by marked projections (same M, "
       "different normalised S)")

# --- saturation versus decomposition ---
expect(all(any(k == 2 * a + 3 * b for a in range(k + 1)
               for b in range(k + 1)) for k in range(2, 201)),
       "semigroup {2,3} contains every k in [2,200]")
expect(not any(1 == 2 * a + 3 * b for a in range(3) for b in range(3)),
       "1 not in semigroup {2,3} (falsifier for descent)")
expect(1 == 3 - 2, "1 = 3 - 2 in the lattice")
expect(2 * 6 ** 5 == 15552, "Lin threshold at rank six is 15552")

if FAILURES:
    print(len(FAILURES), "FAILURES")
    sys.exit(1)
print("ALL PYTHON CHECKS PASSED")
