"""Independent finite checks of the simultaneous least-period formula.

Only Lean proves the unrestricted assertions. This program enumerates every
possible complement modulo each tested period, including its proper divisors.
"""
from itertools import combinations, combinations_with_replacement
from math import gcd


def valuation(x, p):
    if not x:
        raise ValueError("a difference must be nonzero")
    n = 0
    while x % p == 0:
        n += 1
        x //= p
    return n


def predict(family, p, period):
    levels = [{valuation(a - b, p) for a, b in combinations(A, 2)} for A in family]
    if any(S != levels[0] or len(A) != p ** len(S) for A, S in zip(family, levels)):
        return False
    j = max(levels[0])
    d, r = divmod(period, p ** (j + 1))
    return r == 0 and gcd(d, p) == 1 and all(
        (x - y) % d == 0 for A in family for x, y in combinations(A, 2)
        if valuation(x - y, p) == j
    )


def complements(A, period):
    if period % len(A):
        return set()
    result = set()
    for C in combinations(range(period), period // len(A)):
        if len({(a + c) % period for a in A for c in C}) != period:
            continue
        s = set(C)
        if any(all((x + t) % period in s for x in C)
               for t in range(1, period) if period % t == 0):
            continue
        result.add(C)
    return result


def main():
    checked = 0
    for p, k, width, cap in [(2, 1, 9, 12), (2, 2, 9, 16), (3, 1, 9, 15), (3, 2, 11, 18)]:
        tiles = [(-2, *tail) for tail in combinations(range(-1, width - 2), p**k - 1)]
        for period in range(1, cap + 1):
            masks = {A: complements(A, period) for A in tiles}
            for A, B in combinations_with_replacement(tiles, 2):
                if bool(masks[A] & masks[B]) != predict((A, B), p, period):
                    raise ValueError((A, B, period))
                checked += 1
    # A and B have the same compulsory 2-part but different odd factors.
    A, B = (0, 3), (0, 5)
    if not complements(A, 6) or not complements(B, 10):
        raise ValueError("a nontrivial single-tile period is missing")
    if complements(A, 6) & complements(B, 6) or not complements(A, 2) & complements(B, 2):
        raise ValueError("confusing periodicity with least period")
    print(f"Passed {checked} pair and period comparisons")


if __name__ == "__main__":
    main()
