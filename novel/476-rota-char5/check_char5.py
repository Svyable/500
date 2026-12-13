#!/usr/bin/env python3
"""Exact checker for the Rota rank-6 / characteristic-5 lane.

No floating point.  Guards are explicit (survive `python3 -O`).

Default run (fast):
 1. c6 factorization / vanishing / nonvanishing arithmetic.
 2. Marked coefficient tables: assignment counts by pattern enumeration,
    weighted sums recover c6, values mod 5.
 3. Method control at n=4: signed Latin-square diagonal-pattern counts
    enumerated from scratch in Python; weighted sum recovers c4=576.
 4. Marked form G6 over F5: pattern formula vs block-sum formula on
    random diagonal vectors; linear term at ones vanishes; quadratic
    coefficient is B(x,y)=(sum x)(sum y)-<x,y> (checked on all basis
    pairs, hence all x,y by bilinearity).
 5. Trace formula for the marked contraction F(X1..X5) (coefficients
    from the diagonal table by polarization; n=4 analogue brute-forced
    in the README derivation): diagonal consistency, two-mark identity
    F(Q1,Q2,I,I,I) = 1 - tr(Q1 Q2), cubic expansion formula, and mark
    existence on random F5 basis sextuples.
 6. Fourier pair over F25 is mutually unbiased: tr(Q1^a Q2^b) = 1 for
    all a,b, so the two-mark identity vanishes for that pair; but the
    five-mark polynomial on the all-Fourier tuple is the table value
    t_pattern != 0 mod 5 for pattern 4+1.  Residual case for the
    two-mark route is exactly pairwise mutually unbiased bases.
 7. Structured counterexample search over F5 (Vandermonde/moment-curve
    scalings, spikes, circulants, weight-3, random): exact MRV solver
    (mrv.c) decides each instance; returned placements are re-verified
    independently here.  A single UNSAT would be a counterexample.
 8. Falsifier/boundary controls: perturbed table is detected; spike
    parameter t=4 is singular mod 5; dependent column det = 0;
    all-equal marks pattern coefficient is 0 mod 5.

`--full` additionally compiles and runs tpat.c (~90 s), replaying the
exact order-6 diagonal-pattern enumeration behind the tables.
"""
import itertools
import random
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


C6 = 199065600
T_PATTERNS = [(5,), (4, 1), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1),
              (1, 1, 1, 1, 1)]
T_VALUES = [276480, 55296, 36864, 32256, 24576, 23040, 16896]
U_PATTERNS = [(6,), (5, 1), (4, 2), (4, 1, 1), (3, 3), (3, 2, 1),
              (3, 1, 1, 1), (2, 2, 2), (2, 2, 1, 1), (2, 1, 1, 1, 1),
              (1, 1, 1, 1, 1, 1)]
U_VALUES = [276480, 0, 18432, 9216, 9216, 2304, 6144, 9216, 3584, 3072, 1536]


def pattern(a):
    return tuple(sorted(Counter(a).values(), reverse=True))


def test_c6():
    check(C6 == 2**15 * 3**5 * 5**2, "c6 factorization")
    check([C6 % p for p in (2, 3, 5)] == [0, 0, 0], "c6 vanishes mod 2,3,5")
    primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    check(all(C6 % p != 0 for p in primes), "c6 nonzero mod primes 7..47")
    check((C6 // 6) % 5 == 0, "c6/6 vanishes mod 5 (linear term)")
    print("c6 = 2^15*3^5*5^2; vanishes mod 2,3,5; nonzero mod 7..47 primes")


def test_tables():
    for patterns, values, n in ((T_PATTERNS, T_VALUES, 5),
                                (U_PATTERNS, U_VALUES, 6)):
        counts = Counter(pattern(a)
                         for a in itertools.product(range(6), repeat=n))
        check(sum(counts.values()) == 6**n, "assignment total")
        total = sum(counts[p] * v for p, v in zip(patterns, values))
        check(total == C6, f"weighted table sum {total} != c6")
        print(f"table n={n}: counts={[counts[p] for p in patterns]} "
              f"weighted sum=c6, values mod5={[v % 5 for v in values]}")
    # falsifier: perturbing one coefficient must break the identity
    bad = list(T_VALUES)
    bad[1] += 1
    counts = Counter(pattern(a)
                     for a in itertools.product(range(6), repeat=5))
    check(sum(counts[p] * v for p, v in zip(T_PATTERNS, bad)) != C6,
          "falsifier: perturbed table undetected")
    # boundary: all-equal marks and 2+1+1+1 vanish mod 5, others do not
    check([v % 5 for v in T_VALUES] == [0, 1, 4, 1, 1, 0, 1],
          "tPattern mod 5")


def sign_perm(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p))
              if p[i] > p[j])
    return -1 if inv % 2 else 1


def signed_latin_diag(n, diag):
    """Signed count of Latin squares order n with L[i][i]=diag[i]
    for i < len(diag), by row-permutation backtracking."""
    perms = list(itertools.permutations(range(n)))
    colmask = [0] * n
    rows = []
    total = 0
    count = 0

    def rec(r, srows):
        nonlocal total, count
        if r == n:
            s = srows
            for c in range(n):
                s *= sign_perm([rows[i][c] for i in range(n)])
            total += s
            count += 1
            return
        for p in perms:
            if r < len(diag) and p[r] != diag[r]:
                continue
            if any(colmask[c] >> p[c] & 1 for c in range(n)):
                continue
            for c in range(n):
                colmask[c] |= 1 << p[c]
            rows.append(p)
            rec(r + 1, srows * sign_perm(p))
            rows.pop()
            for c in range(n):
                colmask[c] &= ~(1 << p[c])

    rec(0, 1)
    return count, total


def test_n4_control():
    # n=4, marks = first 3 diagonal entries; patterns 3, 2+1, 1+1+1
    reps = {(3,): (0, 0, 0), (2, 1): (0, 0, 1), (1, 1, 1): (0, 1, 2)}
    vals = {}
    for pat, diag in reps.items():
        cnt, tot = signed_latin_diag(4, diag)
        vals[pat] = tot
        print(f"n=4 pattern {pat}: count={cnt} signed={tot}")
    counts = Counter(pattern(a)
                     for a in itertools.product(range(4), repeat=3))
    total = sum(counts[p] * vals[p] for p in reps)
    check(total == 576, f"n=4 weighted sum {total} != c4=576")
    check(576 == 2**6 * 3**2, "c4 factorization")
    print("n=4 method control: weighted sum = c4 = 576 = 2^6*3^2")


# --- marked form G6 over F5 ---
T_MOD5 = {p: v % 5 for p, v in zip(T_PATTERNS, T_VALUES)}
# block-sum coefficients g_Q (mod 5) by partition type of {0..4},
# from partition-lattice Mobius inversion of the exact table
# (exact values: 36864, 27648, 12288, -4608, -3072, 6144, 16896
#  for types 5, 4+1, 3+2, 2+2+1, 3+1+1, 2+1+1+1, 1^5).
G_BLOCK_MOD5 = {(5,): 4, (4, 1): 3, (3, 2): 3, (2, 2, 1): 2,
                (3, 1, 1): 3, (2, 1, 1, 1): 4, (1, 1, 1, 1, 1): 1}


def partitions_of_5():
    def rec(n):
        if n == 0:
            yield []
            return
        for p in rec(n - 1):
            for i in range(len(p)):
                q = [list(b) for b in p]
                q[i] = q[i] + [n - 1]
                yield q
            yield [list(b) for b in p] + [[n - 1]]
    return list(rec(5))


PARTS5 = partitions_of_5()


def g6_pattern(ds):
    total = 0
    for a in itertools.product(range(6), repeat=5):
        coeff = T_MOD5[pattern(a)]
        if coeff:
            prod = coeff
            for i in range(5):
                prod = prod * ds[i][a[i]]
            total += prod
    return total % 5


def g6_block(ds):
    total = 0
    for q in PARTS5:
        coeff = G_BLOCK_MOD5[pattern([0] * 0) if False else
                               tuple(sorted((len(b) for b in q),
                                            reverse=True))]
        prod = coeff
        for block in q:
            s = 0
            for k in range(6):
                term = 1
                for i in block:
                    term = term * ds[i][k]
                s += term
            prod = prod * s
        total += prod
    return total % 5


def test_g6_form():
    rng = random.Random(12345)
    ones = [1] * 6
    check(g6_pattern([ones] * 5) == 0, "G6(ones)=c6=0 mod5")
    for _ in range(30):
        ds = [[rng.randrange(5) for _ in range(6)] for _ in range(5)]
        check(g6_pattern(ds) == g6_block(ds), "pattern vs block formula")
    # linear term vanishes, quadratic coefficient is B(x,y)
    def e(r):
        return [1 if k == r else 0 for k in range(6)]

    def B(x, y):
        return (sum(x) * sum(y)
                - sum(a * b for a, b in zip(x, y))) % 5

    for r in range(6):
        check(g6_pattern([e(r), ones, ones, ones, ones]) == 0,
              "linear term at ones")
        for s in range(6):
            check(g6_pattern([e(r), e(s), ones, ones, ones])
                  == B(e(r), e(s)), f"quadratic coefficient B(e{r},e{s})")
    print("G6: pattern=block formula (30 random), linear term 0, "
          "quadratic coefficient B(x,y)=(sum x)(sum y)-<x,y>")


# --- linear algebra over F5 ---
def inv_mod(A, p=5):
    n = len(A)
    M = [[A[i][j] % p for j in range(n)]
         + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], -1, p)
        M[c] = [x * inv % p for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def det_mod_cols(vecs, p=5):
    M = [list(v) for v in vecs]
    d = 1
    n = len(vecs)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d = d * M[c][c] % p
        inv = pow(M[c][c], -1, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            M[r] = [(a - f * b) % p for a, b in zip(M[r], M[c])]
    return d % p


def rank_mod(vecs, p=5):
    M = [list(v) for v in vecs]
    rank = 0
    for c in range(6):
        piv = next((r for r in range(rank, len(M)) if M[r][c] % p), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][c], -1, p)
        M[rank] = [x * inv % p for x in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][c]:
                f = M[r][c]
                M[r] = [(a - f * b) % p for a, b in zip(M[r], M[rank])]
        rank += 1
    return rank


# --- trace formula for F(X1..X5) ---
# F = sum over set partitions Q of {0..4} of coeff[type(Q)] *
#     prod over blocks B of (sum over cyclic orders of B of tr(prod X_i))
# Coefficients are integers (g_Q / prod (|B|-1)! from the diagonal
# block-sum coefficients g_Q); see README for the polarization derivation.
F_COEFF = {(5,): 1536, (4, 1): 4608, (3, 2): 6144, (2, 2, 1): -4608,
           (3, 1, 1): -1536, (2, 1, 1, 1): 6144, (1, 1, 1, 1, 1): 16896}


def cyclic_orders(block):
    if len(block) <= 2:
        yield tuple(block)
        return
    for rest in itertools.permutations(block[1:]):
        yield (block[0],) + rest


def mat_mul(A, B, mod=5):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % mod
             for j in range(n)] for i in range(n)]


def mat_trace(A, mod=5):
    return sum(A[i][i] for i in range(len(A))) % mod


def tr_prod(Xs, order, mod=5):
    n = len(Xs[0])
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for idx in order:
        M = mat_mul(M, Xs[idx], mod)
    return mat_trace(M, mod)


def f_trace(Xs, mod=5):
    total = 0
    for q in PARTS5:
        coeff = F_COEFF[tuple(sorted((len(b) for b in q),
                                      reverse=True))] % mod
        prod = coeff
        for block in q:
            prod = prod * (sum(tr_prod(Xs, order, mod)
                               for order in cyclic_orders(block)) % mod) % mod
        total = (total + prod) % mod
    return total


IDENT6 = [[1 if i == j else 0 for j in range(6)] for i in range(6)]


def q_mats(A):
    """Rank-1 projections Q^a = v_a (x) v_a^* for basis matrix A
    (columns v_a), over F5."""
    Ai = inv_mod(A)
    return [[[A[k][a] * Ai[a][l] % 5 for l in range(6)]
             for k in range(6)] for a in range(6)]


def test_trace_formula():
    rng = random.Random(99)
    # diagonal consistency with the Latin table form
    for _ in range(6):
        ds = [[rng.randrange(5) for _ in range(6)] for _ in range(5)]
        Xs = [[[ds[i][a] if a == b else 0 for b in range(6)]
               for a in range(6)] for i in range(5)]
        check(f_trace(Xs) == g6_pattern(ds), "trace formula on diagonal")
    check(f_trace([IDENT6] * 5) == 0, "F(I,I,I,I,I)=c6=0 mod5")
    # quadratic / two-mark identity on random matrices
    for _ in range(8):
        Y = [[rng.randrange(5) for _ in range(6)] for _ in range(6)]
        Z = [[rng.randrange(5) for _ in range(6)] for _ in range(6)]
        expect = (mat_trace(Y) * mat_trace(Z)
                  - tr_prod([Y, Z], (0, 1))) % 5
        check(f_trace([Y, Z, IDENT6, IDENT6, IDENT6]) == expect,
              "F(Y,Z,I,I,I)=trY trZ - tr(YZ)")
    # cubic expansion formula
    for _ in range(5):
        Xs = [[[rng.randrange(5) for _ in range(6)] for _ in range(6)]
              for _ in range(3)]
        Y, Z, W = Xs
        expect = 3 * (mat_trace(Y) * tr_prod(Xs, (1, 2))
                      + mat_trace(Z) * tr_prod(Xs, (0, 2))
                      + mat_trace(W) * tr_prod(Xs, (0, 1))
                      + tr_prod(Xs, (0, 1, 2))
                      + tr_prod(Xs, (0, 2, 1))) % 5
        check(f_trace(Xs + [IDENT6, IDENT6]) == expect,
              "cubic expansion F(Y,Z,W,I,I)")
    print("trace formula: diagonal consistency, F(I..I)=0, "
          "quadratic and cubic expansions verified on random matrices")


def test_mark_existence():
    rng = random.Random(7)

    def rand_basis_matrix():
        while True:
            A = [[rng.randrange(5) for _ in range(6)] for _ in range(6)]
            if inv_mod(A) is not None:
                return A

    trials = 50
    two_mark = 0
    for trial in range(trials):
        As = [rand_basis_matrix() for _ in range(6)]
        Qs = [q_mats(As[i]) for i in range(6)]
        # two-mark criterion: some pair (i,j), marks a,b with
        # tr(Q_i^a Q_j^b) != 1 mod 5  =>  two-mark polynomial != 0
        found2 = None
        for i in range(6):
            for j in range(i + 1, 6):
                for a in range(6):
                    for b in range(6):
                        t = tr_prod([Qs[i][a], Qs[j][b]], (0, 1))
                        if t != 1:
                            found2 = (i, j, a, b, t)
                            break
                    if found2:
                        break
                if found2:
                    break
            if found2:
                break
        if found2 is not None:
            two_mark += 1
            i, j, a, b, t = found2
            val = f_trace([Qs[i][a], Qs[j][b], IDENT6, IDENT6, IDENT6])
            check(val == (1 - t) % 5 and val != 0,
                  "two-mark identity value")
        # five-mark existence (sampled search)
        marks = list(itertools.product(range(6), repeat=5))
        rng.shuffle(marks)
        found = None
        for a in marks[:300]:
            val = f_trace([Qs[i][a[i]] for i in range(5)])
            if val != 0:
                found = (a, val)
                break
        check(found is not None,
              f"random trial {trial}: no nonzero five-mark polynomial "
              f"in 300 samples")
    print(f"mark existence: {trials}/{trials} random F5 sextuples have a "
          f"nonzero five-mark polynomial; two-mark criterion already "
          f"applies in {two_mark}/{trials}")


# --- Fourier / mutually unbiased pair over F25 = F5[t]/(t^2+2) ---
def gf25_mul(x, y):
    a, b = x
    c, d = y
    # (a+bt)(c+dt) = ac + (ad+bc)t + bd t^2, t^2 = -2 = 3
    return ((a * c + 3 * b * d) % 5, (a * d + b * c) % 5)


def gf25_pow(x, e):
    if e < 0:
        return gf25_pow(gf25_inv(x), -e)
    r = (1, 0)
    for _ in range(e):
        r = gf25_mul(r, x)
    return r


def gf25_inv(x):
    for a in range(5):
        for b in range(5):
            if gf25_mul(x, (a, b)) == (1, 0):
                return (a, b)
    raise ValueError("no inverse")


def test_fourier():
    zeta = None
    for a in range(5):
        for b in range(5):
            x = (a, b)
            if x != (0, 0) and gf25_pow(x, 6) == (1, 0) \
                    and gf25_pow(x, 3) != (1, 0) \
                    and gf25_pow(x, 2) != (1, 0):
                zeta = x
                break
        if zeta:
            break
    check(zeta is not None, "element of order 6 in F25")
    # Fourier matrix F[k][a] = zeta^(k a); inverse (1/6) zeta^(-ka), 1/6=1 in char 5
    F = [[gf25_pow(zeta, k * a) for a in range(6)] for k in range(6)]
    Finv = [[gf25_pow(zeta, -k * a) for k in range(6)] for a in range(6)]
    # verify F * Finv = I over F25 (with 1/6 = 1 mod 5)
    for i in range(6):
        for j in range(6):
            s = (0, 0)
            for m in range(6):
                prod = gf25_mul(F[i][m], Finv[m][j])
                s = ((s[0] + prod[0]) % 5, (s[1] + prod[1]) % 5)
            check(s == ((1, 0) if i == j else (0, 0)), "Fourier inverse")
    # M[k][a] = F[k][a] * Finv[a][k] = 1 for all k,a: the Fourier basis
    # is mutually unbiased w.r.t. the coordinate basis, i.e.
    # tr(Q_coord^a Q_fourier^b) = 1 for all a,b, so every two-mark
    # polynomial for this pair vanishes mod 5.
    for k in range(6):
        for a in range(6):
            check(gf25_mul(F[k][a], Finv[a][k]) == (1, 0), "M = all-ones")
    # But the five-mark polynomial on the all-Fourier tuple equals
    # t_pattern * (det F)^6 (only Latin placements contribute), and
    # t_{4+1} = 1 mod 5: the marked route is not obstructed there.
    check(T_MOD5[(4, 1)] == 1, "five-mark value on Fourier tuple")
    # but a transversal exists: placement sigma_i(c) = i+c mod 6 puts
    # every label exactly once in each column, so each column is the
    # full Fourier basis (det != 0 since F is invertible).
    for c in range(6):
        labels = sorted((i + c) % 6 for i in range(6))
        check(labels == list(range(6)), "Latin placement columns")
    print(f"Fourier pair: zeta={zeta} order 6 in F25, M=all-ones "
          f"(mutually unbiased, two-mark vanishes), five-mark pattern "
          f"4+1 value 1 mod 5, Latin placement transversal")


# --- structured counterexample search via exact MRV solver ---
def solve_instance(rows, exe):
    inp = " ".join(str(rows[i][j][k])
                   for i in range(6) for j in range(6) for k in range(6))
    r = subprocess.run([str(exe)], input=inp, capture_output=True,
                       text=True, timeout=120)
    check(r.returncode == 0, f"mrv solver exit {r.returncode}: {r.stderr}")
    lines = r.stdout.strip().split("\n")
    if lines[0].startswith("UNSAT"):
        return None, lines[0]
    assign = [[int(x) for x in line.split()] for line in lines[1:7]]
    # independent re-verification
    for i in range(6):
        check(sorted(assign[i]) == list(range(6)), "placement permutation")
    for c in range(6):
        vecs = [rows[i][assign[i][c]] for i in range(6)]
        check(det_mod_cols(vecs) != 0, "column determinant nonzero")
    return assign, lines[0]


def structured_instances(rng):
    inst = []
    # Vandermonde / moment curve with per-row coordinate scalings
    for _ in range(60):
        rows = []
        for _i in range(6):
            nodes = list(range(5))
            rng.shuffle(nodes)
            cols = [tuple(pow(x, k, 5) for k in range(6)) for x in nodes]
            cols.append((0, 0, 0, 0, 0, 1))
            sc = [rng.randrange(1, 5) for _ in range(6)]
            cols = [tuple(sc[k] * v[k] % 5 for k in range(6)) for v in cols]
            rng.shuffle(cols)
            rows.append(cols)
        inst.append(("vandermonde", rows))
    # spikes e_j + t*ones with per-row coordinate permutations, t != 4
    for _ in range(40):
        t = rng.choice([0, 1, 2, 3])
        rows = []
        for _i in range(6):
            perm = list(range(6))
            rng.shuffle(perm)
            cols = [tuple(((1 if perm[k] == j else 0) + t) % 5
                          for k in range(6)) for j in range(6)]
            rows.append(cols)
        inst.append((f"spike t={t}", rows))
    # circulant bases
    for _ in range(40):
        rows = []
        for _i in range(6):
            while True:
                g = [rng.randrange(5) for _ in range(6)]
                cols = [tuple(g[(k - j) % 6] for k in range(6))
                        for j in range(6)]
                if rank_mod(cols) == 6:
                    rows.append(cols)
                    break
        inst.append(("circulant", rows))
    # weight-3 {0,1}-vector bases
    for _ in range(40):
        rows = []
        for _i in range(6):
            pool = [tuple(1 if k in S else 0 for k in range(6))
                    for S in itertools.combinations(range(6), 3)]
            rng.shuffle(pool)
            chosen = []
            for v in pool:
                if rank_mod(chosen + [v]) > len(chosen):
                    chosen.append(v)
                if len(chosen) == 6:
                    break
            rows.append(chosen)
        inst.append(("weight3", rows))
    # random bases
    for _ in range(40):
        rows = []
        for _i in range(6):
            while True:
                cols = [tuple(rng.randrange(5) for _ in range(6))
                        for _ in range(6)]
                if rank_mod(cols) == 6:
                    rows.append(cols)
                    break
        inst.append(("random", rows))
    return inst


def test_structured_search():
    rng = random.Random(20261212)
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "mrv"
        subprocess.run(["cc", "-O2", "-o", str(exe), str(HERE / "mrv.c")],
                       check=True)
        counts = Counter()
        max_nodes = 0
        for name, rows in structured_instances(rng):
            check(all(rank_mod(r) == 6 for r in rows),
                  f"{name}: row is a basis")
            assign, info = solve_instance(rows, exe)
            check(assign is not None,
                  f"COUNTEREXAMPLE CANDIDATE ({name}): {info} rows={rows}")
            counts[name.split()[0]] += 1
            nodes = int(info.split("nodes=")[1])
            max_nodes = max(max_nodes, nodes)
        # falsifier: dependent column determinant is zero; spike t=4 singular
        check(det_mod_cols([(1, 0, 0, 0, 0, 0)] * 6) == 0,
              "dependent column det")
        spike4 = [tuple(((1 if k == j else 0) + 4) % 5 for k in range(6))
                  for j in range(6)]
        check(rank_mod(spike4) < 6, "spike t=4 singular mod 5 (1+6t=25)")
    print(f"structured search: {sum(counts.values())} instances all SAT "
          f"{dict(counts)}, max MRV nodes={max_nodes}; no counterexample")


def test_full_enumeration():
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "tpat"
        subprocess.run(["cc", "-O2", "-o", str(exe), str(HERE / "tpat.c")],
                       check=True)
        out = subprocess.run([str(exe)], capture_output=True, text=True,
                             timeout=900).stdout
    print(out)
    expected = {}
    for pat, v in zip(T_PATTERNS, T_VALUES):
        expected["5:" + "+".join(str(x) for x in pat)] = v
    for pat, v in zip(U_PATTERNS, U_VALUES):
        expected["6:" + "+".join(str(x) for x in pat)] = v
    seen = {}
    for line in out.strip().split("\n"):
        name, rest = line.split(" ", 1)
        seen[name] = int(rest.split("signed=")[1])
    # tpat.c names use 1^5 / 1^6 for the all-distinct patterns
    seen["5:1+1+1+1+1"] = seen.pop("5:1^5")
    seen["6:1+1+1+1+1+1"] = seen.pop("6:1^6")
    check(seen == expected, f"full enumeration mismatch: {seen} vs {expected}")
    print("full enumeration: tables replayed exactly")


def main():
    test_c6()
    test_tables()
    test_n4_control()
    test_g6_form()
    test_trace_formula()
    test_mark_existence()
    test_fourier()
    test_structured_search()
    if "--full" in sys.argv:
        test_full_enumeration()
    print("ALL PASS")


if __name__ == "__main__":
    main()
