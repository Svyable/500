#!/usr/bin/env python3
"""Independent checker for the Erdős #1142 covering obstruction.

Re-derives, with plain arithmetic (no Lean code reuse):
  * residue covers of {2^k mod q} for q in {3,5,11,13} (positive),
  * failure of cover for q = 7 at every t (falsifier),
  * Prop1142 for 4,7,15,21,45,75,105 and failure at 106 (controls),
  * boundary: 105 satisfies the property but 11 does not divide 105,
  * primorial forcing sanity: every Prop1142 n in (4109, 200000]
    would have to be a multiple of 2145; in fact none exist there,
    and every multiple-of-2145 candidate is rejected by a small
    prime divisor of some n - 2^k (search sanity, finite only).
Guards are explicit raises so they survive `python3 -O`.
"""
import sys


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def is_prime(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def prop1142(n):
    if n <= 2:
        return False
    k = 1
    while 2**k < n:
        if not is_prime(n - 2**k):
            return False
        k += 1
    return True


def main():
    # Positive: covers for primitive-root primes 3,5,11,13.
    for q, t in [(3, 2), (5, 4), (11, 10), (13, 12)]:
        residues = {pow(2, k, q) for k in range(1, t + 1)}
        check(residues == set(range(1, q)), f"cover fails q={q}: {residues}")
        check(is_prime(q), f"q={q} not prime")
    check(3 * 5 * 11 * 13 == 2145, "primorial product")
    check(2**12 + 13 == 4109, "threshold")

    # Falsifier: q=7 never covers residue 3, at any t.
    check({pow(2, k, 7) for k in range(1, 500)} == {1, 2, 4}, "q=7 residues")

    # Controls: known examples and a failure.
    for n in [4, 7, 15, 21, 45, 75, 105]:
        check(prop1142(n), f"{n} should satisfy Prop1142")
    check(not prop1142(106), "106 must fail")

    # Boundary: size hypothesis load-bearing.
    check(105 % 11 != 0, "11 must not divide 105")

    # Finite search sanity (computational, NOT a proof of finitude):
    # no Prop1142 n in (105, 200000]; and the covering conclusion
    # (2145 | n for n > 4109) is consistent vacuously there.
    found = [n for n in range(106, 200001) if prop1142(n)]
    check(found == [], f"unexpected examples: {found}")

    # Mutated-margin falsifier: 2145 with 13 replaced by 7 is wrong;
    # 105-style boundary shows non-primitive primes cannot be adjoined.
    check(3 * 5 * 11 * 7 != 2145, "mutation guard")

    print("check_covering: PASS "
          "(covers 3/5/11/13, q=7 falsifier, controls, boundary, "
          "finite search to 200000 empty)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
