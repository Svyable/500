"""Independent small-code checks for empty boxes and the signed identity."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def check(test, description):
    if not test:
        raise ValueError(description)


def trifferent(words):
    return all(any(len(set(col)) == 3 for col in zip(*triple))
               for triple in combinations(words, 3))


def verify(n, words):
    check(trifferent(words), "bad triple")
    holes = total = deviation = 0
    for mask in product(range(3), repeat=n):
        hits = [tuple(i for i in range(n) if mask[i] == x[i]) for x in words]
        if () in hits:
            continue
        d = sum(count == 2 for key, count in Counter(hits).items() if len(key) == 1)
        holes += 1
        total += d
        deviation += abs(d - 4)**3
    check(16 * total + deviation <= 64 * holes, "cubic stability")
    moment = 0
    for k in range(n + 1):
        for cols in combinations(range(n), k):
            buckets = Counter(tuple(x[i] for i in cols) for x in words)
            moment += (k - 4) * sum(m * (m - 1) for m in buckets.values())
    check(moment == 2 * total - 8 * (holes - 3**n + len(words) * 2**n),
          "signed collision identity")
    return holes, total, deviation


def main():
    nine = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
    check(verify(4, nine) == (9, 36, 0), "tetracode equality")
    check(verify(4, []) == (81, 0, 5184), "empty-code equality")
    check(not trifferent(nine + [(0, 0, 0, 1)]), "mutant rejection")
    for k in range(10):
        for words in combinations(nine, k):
            verify(4, words)
    # A skew sign table gives five contact pairs at the zero mask.
    ten = [tuple(0 if j == i else s if j > i else 3-s for j in range(5))
           for i in range(5) for s in (1, 2)]
    verify(5, ten)
    check(all(sum(x[i] == 0 for x in ten) == 2 for i in range(5)), "degree five")
    check(200*F(28, 29)**100 + 256*F(15, 16)**100 <= F(32, 5), "quadratic tail")
    check(200*F(29, 30)**100 <= F(27, 4), "linear tail")
    check(16*768**3*F(29, 30)**768 <= 1, "large-n tail")
    print("Passed all 512 tetracode subsets, mutant, degree-five example and tail checks")


if __name__ == "__main__":
    main()
