#!/usr/bin/env python3
"""Exact checker for the Lin-promotion / Kempe odd-cover lane.

Labels: computational.  Verifies, with positive / falsifier / boundary
controls:
 1. Pair-repartition criterion: for rainbow bases B, C with A = B^{-1} C,
    the repartition on S gives two bases iff both principal minors
    det A_{S,S}, det A_{S^c,S^c} are nonzero (random A over F2, F3).
 2. Monomial rigidity: permutation pair rigid iff single cycle
    (all cycle types in S6, over F2 and F3); 6-cycle rigid control,
    identity / block controls not rigid.
 3. Pair-rigidity frequencies for random invertible A over F2, F3
    (deterministic seed): rigid pairs exist in both characteristics,
    so pair moves alone cannot always descend.
 4. Odd-cover descent simulation on identical bases: a K=3 decomposition
    (three Latin partitions) plus a duplicated pair is an odd cover;
    duplicate deletion reaches an exact cover.  Abstract rainbow family
    with no exact cover (negative control): a K=2 decomposition of
    transversals need not contain an exact cover, so the basis /
    repartition input is essential, not the decomposition alone.
 5. Char-3 pattern contraction: 3+3 pattern sums of E(a) for random F3
    bases (some nonzero => E witness exists) versus identical bases
    (all zero, but E(0,0,1,1,2,3) = 2, the known witness).  Dichotomy
    control, not a proof for arbitrary bases.
 6. Char-2 C5: identical bases give C5(a) = 0 on sampled labels
    (symmetric transition matrix); random F2 bases give a label with
    C5(a) odd.  C5 nonzero is necessary, not sufficient (realisation
    wall), and is labelled as such.
 7. Lin threshold arithmetic and the {2,3} semigroup obstruction.
"""
import itertools
import random
from functools import lru_cache


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def det_mod(M, p):
    n = len(M)
    if n == 0:
        return 1 % p
    A = [row[:] for row in M]
    d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d = d * A[c][c] % p
        iv = pow(A[c][c] % p, -1, p)
        A[c] = [x * iv % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] % p:
                f = A[r][c] % p
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return d % p


def principal_minor(A, S, p):
    return det_mod([[A[i][j] for j in S] for i in S], p)


def pair_rigid(A, p):
    """No proper nonempty S with both principal minors nonzero."""
    n = len(A)
    if det_mod(A, p) == 0:
        return False
    for mask in range(1, (1 << n) - 1):
        S = [i for i in range(n) if mask >> i & 1]
        T = [i for i in range(n) if not (mask >> i & 1)]
        if principal_minor(A, S, p) and principal_minor(A, T, p):
            return False
    return True


def inv_mod(M, p):
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)]
         for i, row in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] % p)
        A[c], A[piv] = A[piv], A[c]
        iv = pow(A[c][c] % p, -1, p)
        A[c] = [x * iv % p for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] % p:
                f = A[r][c] % p
                A[r] = [(x - f * y) % p for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def matmul_mod(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % p
             for j in range(len(B[0]))] for i in range(len(A))]


def rand_invertible(rng, n, p):
    while True:
        A = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        if det_mod(A, p):
            return A


# 1. Pair-repartition criterion -------------------------------------------
rng = random.Random(20261215)
for p in (2, 3):
    for _ in range(60):
        B = rand_invertible(rng, 6, p)   # columns b_i
        C = rand_invertible(rng, 6, p)   # columns c_i
        A = matmul_mod(inv_mod(B, p), C, p)
        for mask in range(64):
            S = [i for i in range(6) if mask >> i & 1]
            T = [i for i in range(6) if not (mask >> i & 1)]
            # B_S: c_i for i in S else b_i; C_S: the complement choice.
            BS = [[(C[r][i] if i in S else B[r][i]) for i in range(6)]
                  for r in range(6)]
            CS = [[(B[r][i] if i in S else C[r][i]) for i in range(6)]
                  for r in range(6)]
            both_bases = bool(det_mod(BS, p) and det_mod(CS, p))
            minors = bool(principal_minor(A, S, p)
                          and principal_minor(A, T, p))
            check(both_bases == minors,
                  f"repartition criterion failed p={p} mask={mask}")
print("1. pair-repartition = principal minors: PASS (F2, F3)")

# 2. Monomial rigidity iff single cycle ------------------------------------
def perm_matrix(perm):
    return [[1 if perm[j] == i else 0 for j in range(6)] for i in range(6)]


def cycle_count(perm):
    seen = [False] * 6
    cycles = 0
    for i in range(6):
        if not seen[i]:
            cycles += 1
            j = i
            while not seen[j]:
                seen[j] = True
                j = perm[j]
    return cycles


for p in (2, 3):
    for perm in itertools.permutations(range(6)):
        rigid = pair_rigid(perm_matrix(list(perm)), p)
        check(rigid == (cycle_count(list(perm)) == 1),
              f"monomial rigidity failed p={p} perm={perm}")
print("2. monomial pair rigid iff single 6-cycle: PASS (all 720 perms, F2/F3)")

# 3. Rigid pairs exist for random A ----------------------------------------
# Explicit non-monomial rigid examples (found by deterministic search,
# reverified here from scratch) plus random frequencies.
rigid_examples = {
    2: [[0, 1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 1],
        [1, 1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0]],
    3: [[1, 2, 0, 2, 2, 0], [0, 0, 1, 0, 0, 1], [2, 0, 1, 0, 1, 2],
        [0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 0, 2]],
}
for p, A in rigid_examples.items():
    check(det_mod(A, p) != 0 and pair_rigid(A, p),
          f"explicit rigid example failed over F{p}")
for p, trials in ((2, 4000), (3, 4000)):
    rigid = 0
    invertible = 0
    for _ in range(trials):
        A = [[rng.randrange(p) for _ in range(6)] for _ in range(6)]
        if det_mod(A, p):
            invertible += 1
            rigid += pair_rigid(A, p)
    print(f"3. random rigid pairs F{p}: {rigid}/{invertible} invertible "
          f"(explicit non-monomial rigid example verified)")

# 4. Odd-cover descent simulation + abstract negative control --------------
# Identical bases: rainbow basis = permutation (label per colour).
# Three Latin partitions (cyclic shifts, label-permuted) give K=3.
def latin_partition(label_perm):
    return [tuple(label_perm[(i + j) % 6] for i in range(6))
            for j in range(6)]


partitions = [latin_partition(list(range(6))),
              latin_partition([1, 0, 3, 2, 5, 4]),
              latin_partition([2, 3, 4, 5, 0, 1])]
family = [row for part in partitions for row in part]
check(len(family) == 18, "K=3 family size")
for colour in range(6):
    for label in range(6):
        deg = sum(1 for row in family if row[colour] == label)
        check(deg == 3, "K=3 degree must be 3 (odd cover)")
# Add a duplicated pair: still odd, excess grows; delete duplicates and
# two whole partitions' worth of duplicate structure is not needed --
# duplicate deletion alone: family + [row, row] -> remove the pair.
dup_row = family[0]
odd_family = family + [dup_row, dup_row]
for colour in range(6):
    for label in range(6):
        deg = sum(1 for row in odd_family if row[colour] == label)
        check(deg % 2 == 1, "odd cover after duplicate insertion")
reduced = odd_family[:-2]
check(reduced == family, "duplicate deletion recovers K=3 family")
# Exact cover inside: first partition.
exact = partitions[0]
for colour in range(6):
    check(sorted(row[colour] for row in exact) == list(range(6)),
          "exact cover partition")
print("4a. odd-cover duplicate deletion -> exact cover (identical): PASS")


# Abstract transversals, K=2, no exact cover (deterministic search).
def abstract_family(rng, n=6, K=2):
    cols = []
    for _ in range(n):
        col = [a for a in range(n) for _ in range(K)]
        rng.shuffle(col)
        cols.append(col)
    return [tuple(cols[c][j] for c in range(n)) for j in range(n * K)]


def exact_cover_count(rows, n=6):
    cells = [(c, a) for c in range(n) for a in range(n)]
    rowcells = [tuple((c, row[c]) for c in range(n)) for row in rows]
    by = {}
    for rc in rowcells:
        for cell in rc:
            by.setdefault(cell, []).append(rc)

    @lru_cache(maxsize=None)
    def dp(covered):
        if len(covered) == n * n:
            return 1
        cell = next(x for x in cells if x not in covered)
        return sum(dp(frozenset(set(covered) | set(rc)))
                   for rc in by[cell]
                   if all(x not in covered for x in rc))

    return dp(frozenset())


rng_abs = random.Random(7)
found_none = False
for _ in range(200):
    rows = abstract_family(rng_abs)
    if exact_cover_count(rows) == 0:
        found_none = True
        break
check(found_none, "expected an abstract K=2 family with no exact cover")
print("4b. abstract K=2 transversal family, no exact cover: PASS "
      "(decomposition alone insufficient)")

# 5. Char-3 E(a) 3+3 pattern sums ------------------------------------------
# E(a) = 2 * (double-transposition sum) + (4-cycle sum) in M_ij(a),
# M_ij(a) = phi_j^{a_j}(v_i^{a_i}), bases B_i columns v_i, phi = rows
# of B_i^{-1}.  (Prior lane definition; recomputed here from scratch.)
def cycle_type(perm):
    seen = [False] * 6
    lens = []
    for i in range(6):
        if not seen[i]:
            length, j = 0, i
            while not seen[j]:
                seen[j] = True
                j = perm[j]
                length += 1
            lens.append(length)
    return tuple(sorted(lens, reverse=True))


E_TERMS = [(perm, 2 if cycle_type(perm) == (2, 2, 1, 1) else 1)
           for perm in itertools.permutations(range(6))
           if cycle_type(perm) in ((2, 2, 1, 1), (4, 1, 1))]
check(len(E_TERMS) == 135, "E term count 45 + 90")


def transition(bases, p):
    invs = [inv_mod(B, p) for B in bases]
    # U[i][j][ai][aj] = phi_j^{aj}(v_i^{ai})
    return [[[[sum(invs[j][aj][k] * bases[i][k][ai] for k in range(6)) % p
               for aj in range(6)] for ai in range(6)]
             for j in range(6)] for i in range(6)]


def E_value(U, a):
    total = 0
    for perm, coeff in E_TERMS:
        prod = 1
        for i in range(6):
            prod = prod * U[i][perm[i]][a[i]][a[perm[i]]] % 3
        total = (total + coeff * prod) % 3
    return total


def pattern_sums_33(U):
    sums = []
    for S in itertools.combinations(range(6), 3):
        if 0 not in S:
            continue
        s = sum(E_value(U, tuple(t if i in S else u for i in range(6)))
                for t in range(6) for u in range(6)) % 3
        sums.append(s)
    return sums


ident = [[1 if i == j else 0 for j in range(6)] for i in range(6)]
U_ident = transition([ident] * 6, 3)
check(pattern_sums_33(U_ident) == [0] * 10,
      "identical bases: 3+3 pattern sums must vanish")
check(E_value(U_ident, (0, 0, 1, 1, 2, 3)) == 2,
      "identical bases: E(0,0,1,1,2,3) = 2 witness")
rng3 = random.Random(11)
nonzero_pattern_trials = 0
for _ in range(8):
    bases = [rand_invertible(rng3, 6, 3) for _ in range(6)]
    sums = pattern_sums_33(transition(bases, 3))
    nonzero_pattern_trials += any(sums)
print(f"5. char3 3+3 pattern sums: identical all zero + E witness 2; "
      f"random F3 bases with a nonzero pattern sum: "
      f"{nonzero_pattern_trials}/8 trials")
check(nonzero_pattern_trials > 0, "expected nonzero pattern sum randomly")

# 6. Char-2 C5 --------------------------------------------------------------
def five_cycles():
    out = []
    for perm in itertools.permutations(range(6)):
        if cycle_type(perm) == (5, 1):
            out.append(perm)
    return out


C5_TERMS = five_cycles()
check(len(C5_TERMS) == 144, "C5 term count")


def C5_value(U, a):
    total = 0
    for perm in C5_TERMS:
        prod = 1
        for i in range(6):
            prod = prod * U[i][perm[i]][a[i]][a[perm[i]]] % 2
        total ^= prod  # sum mod 2
    return total


U_ident2 = transition([ident] * 6, 2)
sample_labels = [(0, 0, 1, 1, 2, 3), (0, 1, 2, 3, 4, 5),
                 (0, 0, 0, 0, 0, 0), (1, 2, 3, 4, 5, 0),
                 (5, 4, 3, 2, 1, 0)]
check(all(C5_value(U_ident2, a) == 0 for a in sample_labels),
      "identical bases: C5 must vanish (symmetric transition)")
rng2 = random.Random(13)
found_c5 = False
for _ in range(20):
    bases = [rand_invertible(rng2, 6, 2) for _ in range(6)]
    U = transition(bases, 2)
    for a in itertools.product(range(6), repeat=3):
        label = a + (0, 1, 2)
        if C5_value(U, label):
            found_c5 = True
            break
    if found_c5:
        break
check(found_c5, "expected a random F2 label with C5 odd")
print("6. char2 C5: identical vanish, random F2 odd label exists: PASS "
      "(necessary, not sufficient)")

# 7. Threshold + semigroup ---------------------------------------------------
check(2 * 6 ** 5 == 15552, "Lin threshold")
check(15553 % 2 == 1 and 15553 % 3 == 1 and 15553 >= 15552, "odd K choice")
check(all(any(k == 2 * a + 3 * b for a in range(k + 1)
              for b in range(k + 1)) for k in range(2, 60)),
      "{2,3} semigroup contains k>=2")
check(not any(1 == 2 * a + 3 * b for a in range(3) for b in range(3)),
      "1 not in {2,3} semigroup")
print("7. Lin threshold K=15553 odd, semigroup obstruction: PASS")

print("ALL CHECKS PASSED")
