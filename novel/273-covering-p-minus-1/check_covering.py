#!/usr/bin/env python3
"""Checker for the Erdős #273 (p >= 3 variant) explicit covering system.

Classes (residue, modulus); modulus + 1 must be prime >= 3.
Positive control: the 12 classes cover every residue mod 360 (lcm of moduli).
Falsifier controls: dropping any single class breaks the cover (each class has
a private point), and the p >= 5 pool (modulus 2 removed) does not cover.
Boundary controls: residue < modulus for every class; moduli pairwise distinct
(strictness); smallest prime is exactly 3 (the variant boundary).
"""
import sys

CLASSES = [
    (0, 2), (1, 4), (1, 6), (3, 10), (3, 12), (5, 18),
    (29, 30), (11, 36), (35, 40), (11, 60), (71, 72), (107, 180),
]
PERIOD = 360


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def uncovered(classes):
    return [x for x in range(PERIOD)
            if not any(x % m == r for r, m in classes)]


def main():
    failures = []

    def check(name, cond):
        print(f"{'PASS' if cond else 'FAIL'}: {name}")
        if not cond:
            failures.append(name)

    # boundary: residues in range, moduli distinct, p = m + 1 prime >= 3
    check("residue < modulus for all classes",
          all(0 <= r < m for r, m in CLASSES))
    check("moduli pairwise distinct (strict)",
          len({m for _, m in CLASSES}) == len(CLASSES))
    check("every modulus is p - 1 for a prime p >= 3",
          all(is_prime(m + 1) and m + 1 >= 3 for _, m in CLASSES))
    check("boundary prime 3 is used (modulus 2 present)",
          min(m + 1 for _, m in CLASSES) == 3)
    check("period is a common multiple of all moduli",
          all(PERIOD % m == 0 for _, m in CLASSES))

    # positive control
    check("12 classes cover all residues mod 360", uncovered(CLASSES) == [])

    # falsifier: each class is essential
    for i, c in enumerate(CLASSES):
        rest = CLASSES[:i] + CLASSES[i + 1:]
        check(f"dropping class {c} breaks the cover",
              len(uncovered(rest)) > 0)

    # falsifier: p >= 5 pool from this system (drop modulus 2) fails;
    # this is the open Erdős #273 main question, not claimed here.
    check("without modulus 2 the system does not cover (p>=5 not claimed)",
          len(uncovered([c for c in CLASSES if c[1] != 2])) > 0)

    # falsifier: a wrong residue breaks it
    mutated = [(1, 2)] + CLASSES[1:]
    check("mutating residue of modulus-2 class breaks the cover",
          len(uncovered(mutated)) > 0)

    if failures:
        print(f"{len(failures)} FAILURES")
        return 1
    print("ALL CHECKS PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
