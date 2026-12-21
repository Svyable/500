"""Compare every coefficient with independent enumeration on small periods."""
from collections import Counter
from itertools import combinations, product
from math import comb, lcm, prod


def check(moduli):
    L = lcm(*moduli)
    histogram = Counter()
    for a in product(*(range(m) for m in moduli)):
        k = sum(any(x % m == r for m, r in zip(moduli, a)) for x in range(L))
        histogram[k] += 1
    coefficients = [0] * (L + 1)
    for j in range(L + 1):
        weight = sum(prod(m - len({x % m for x in S}) for m in moduli)
                     for S in combinations(range(L), j))
        for i in range(j + 1):
            coefficients[L - j + i] += weight * (-1)**i * comb(j, i)
    assert coefficients == [histogram[k] for k in range(L + 1)], moduli
    return dict(sorted(histogram.items()))


if __name__ == "__main__":
    cases = [A for r in range(13) for A in combinations(range(1, 13), r)
             if lcm(*A) <= 12]
    for A in cases + [(2, 2), (4, 4, 6), (3, 3, 3)]:
        check(A)
    print(len(cases), "distinct sets and 3 repeated families passed")
    for A in [(2, 3, 4), (2, 3, 6), (2, 4, 6, 12)]:
        print(A, check(A))
