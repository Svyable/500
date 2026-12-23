#!/usr/bin/env python3
"""Checker for Green §6 L4 identity (Erdos 241, classical Green 2001).

Definitions (matching GreenLemma16.lean, ordered counts):
  R(d)        = tripleCount A d = #{a+b-c = d}
  K(h)        = diffCount   A h = #{p-q   = h}
  quadCount(h)=                  #{a+b-c-d = h}

Claim (L4): for EVERY finite A subset Z (no B3 hypothesis needed),
  sum_d R(d)^2 = sum_h K(h) * quadCount(h).

Both sides count equal triples after a variable permutation:
  LHS: a+b-c = a'+b'-c'        i.e. a+b+c' = a'+b'+c
  RHS: p-q = a1+b1-c1-d1       i.e. p+c1+d1 = q+a1+b1
Bijection used in Lean:
  ((a,b,c),(a',b',c')) |-> ((a,a'),(b',c,b,c'))
  ((p,q),(a1,b1,c1,d1)) |-> ((p,c1,b1),(q,a1,d1))

Guards raise explicitly so they survive `python3 -O`.
"""
from collections import Counter
from itertools import combinations, product


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def counts(A):
    R = Counter(a + b - c for a, b, c in product(A, repeat=3))
    K = Counter(p - q for p, q in product(A, repeat=2))
    Q = Counter(a + b - c - d for a, b, c, d in product(A, repeat=4))
    return R, K, Q


def lhs_rhs(A):
    R, K, Q = counts(A)
    return sum(v * v for v in R.values()), sum(K[h] * Q[h] for h in K)


def is_b3(A):
    seen = {}
    for t in product(A, repeat=3):
        s = sum(t)
        m = tuple(sorted(t))
        if s in seen and seen[s] != m:
            return False
        seen[s] = m
    return True


def main():
    # --- boundary controls ---
    check(lhs_rhs([]) == (0, 0), "empty set: 0 = 0")
    check(lhs_rhs([7]) == (1, 1), "singleton: R(7)=1, K(0)=Q(0)=1")
    check(lhs_rhs([-3]) == (1, 1), "negative singleton")
    # two-point set, hand value: A={0,1}
    # R: values a+b-c in {-1,0,1,2} with counts 1,3,3,1 -> LHS=1+9+9+1=20
    l, r = lhs_rhs([0, 1])
    check((l, r) == (20, 20), f"A={{0,1}} hand value 20, got {(l, r)}")

    # --- exhaustive: every subset of {-2,...,4} (128 sets, B3 or not) ---
    universe = list(range(-2, 5))
    n_checked = n_b3 = 0
    for size in range(len(universe) + 1):
        for A in combinations(universe, size):
            l, r = lhs_rhs(list(A))
            check(l == r, f"identity fails for A={A}: {l} != {r}")
            n_checked += 1
            if is_b3(list(A)):
                n_b3 += 1
                # corollary via Lemma 16: Q(h) <= 2|A|(1+K(h))
                R, K, Q = counts(list(A))
                m = len(A)
                bound = 2 * m * sum(K[h] * (1 + K[h]) for h in K)
                check(l <= bound, f"B3 corollary bound fails A={A}")
                # sum K = m^2, sum K^2 = energy <= 2m(1+m)
                check(sum(K.values()) == m * m, f"sum K != m^2 A={A}")
                energy = sum(v * v for v in K.values())
                check(energy <= 2 * m * (1 + m), f"energy bound fails A={A}")
                check(l <= 2 * m * (m * m + 2 * m * (1 + m)),
                      f"closed corollary bound fails A={A}")
    check(n_checked == 128, f"expected 128 subsets, checked {n_checked}")
    check(n_b3 > 0, "no B3 sets found in exhaustive range")

    # --- translation invariance (shape, not location) ---
    for A in ([0, 1, 4], [1, 2, 5, 9], [0, 3, 4, 9, 11]):
        base = lhs_rhs(A)
        for t in (-10, 5, 100):
            check(lhs_rhs([a + t for a in A]) == base,
                  f"translation by {t} changed value for {A}")

    # --- explicit bijection is a bijection on the counted tuples ---
    for A in ([0, 1], [0, 1, 4], [1, 2, 5]):
        left = [((a, b, c), (a2, b2, c2))
                for (a, b, c), (a2, b2, c2) in
                product(product(A, repeat=3), repeat=2)
                if a + b - c == a2 + b2 - c2]
        right = [((p, q), (a1, b1, c1, d1))
                 for (p, q) in product(A, repeat=2)
                 for (a1, b1, c1, d1) in product(A, repeat=4)
                 if p - q == a1 + b1 - c1 - d1]
        fwd = [((a, a2), (b2, c, b, c2)) for (a, b, c), (a2, b2, c2) in left]
        check(sorted(fwd) == sorted(right), f"bijection image mismatch A={A}")
        inv = [((p, c1, b1), (q, a1, d1)) for (p, q), (a1, b1, c1, d1) in right]
        check(sorted(inv) == sorted(left), f"bijection inverse mismatch A={A}")

    # --- falsifiers: nearby wrong identities must FAIL somewhere ---
    A = [0, 1, 4, 6]
    R, K, Q = counts(A)
    L = sum(v * v for v in R.values())
    wrong = {
        "sum_h Q(h) alone": sum(Q.values()),
        "sum_h K(h)^2 * Q(h)": sum(K[h] ** 2 * Q[h] for h in K),
        "sum_h K(h) * R(h)": sum(K[h] * R[h] for h in K),
        "sum_h K(h) * Q(h+1) (shifted)": sum(K[h] * Q[h + 1] for h in K),
        "sum over d in A only of R(d)^2 (truncated)":
            sum(R[d] ** 2 for d in A),
        "sum_d R(d) (unsquared)": sum(R.values()),
    }
    # coefficient-2 variant fails (note: a+b+c would NOT be a falsifier --
    # sum_s #{a+b+c=s}^2 also counts equal triples, hence equals LHS)
    Rp = Counter(a + b - 2 * c for a, b, c in product(A, repeat=3))
    wrong["sum_d #{a+b-2c=d}^2"] = sum(v * v for v in Rp.values())
    Rp2 = Counter(a + b + c for a, b, c in product(A, repeat=3))
    check(sum(v * v for v in Rp2.values()) == L,
          "equal-triples sanity: sum_s #{a+b+c=s}^2 should equal LHS")
    for name, val in wrong.items():
        check(val != L, f"falsifier unexpectedly equals LHS: {name} = {L}")

    # B3 hypothesis is NOT needed for identity but IS needed for corollary:
    # interval [1..6] is not B3 and the closed bound must be violated or
    # at least Lemma 16 pointwise must fail somewhere.
    A = list(range(1, 7))
    check(not is_b3(A), "[1..6] should not be B3")
    l, r = lhs_rhs(A)
    check(l == r, "identity should still hold for non-B3 [1..6]")
    R, K, Q = counts(A)
    check(any(Q[h] > 2 * len(A) * (1 + K[h]) for h in K),
          "Lemma 16 pointwise should fail for non-B3 [1..6]")

    print(f"OK green-section6-l4: 128 subsets exhaustive ({n_b3} B3), "
          f"boundary empty/singleton/{{0,1}}=20, bijection verified, "
          f"{len(wrong)} falsifiers rejected, translation invariant")


if __name__ == "__main__":
    main()
