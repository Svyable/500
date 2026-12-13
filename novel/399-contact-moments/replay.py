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


def verify_two_ends(nine):
    masks = list(product(range(3), repeat=4))
    # Every basis vector, including all patterns absent in the tetracode.
    for x in masks:
        boxes = [q for q in masks if all(a != b for a, b in zip(x, q))]
        check(len(boxes) == 16, "box multiplicity")
        for z in masks:
            signed = sum((-1)**sum(a == b for a, b in zip(q, z)) for q in boxes)
            check(signed == 16 * (x == z), "signed inversion")
    cap = F(19755, 100000)
    check(F(100000, 99996) * F(200000, 299997)**4 <= cap, "shortening price")
    check(1 - 5 * cap >= F(1, 82) and 41 * cap / 8 - 1 <= F(1, 80), "balance")

    rho = F(99999, 100000)
    for scale, tilt, cutoff in [(F(99512, 100000), F(51, 50), 49),
                                (F(100512, 100000), F(49, 50), 51)]:
        check((1 + 1 / (3 * tilt)) / scale <= rho * F(4, 3), "window mass")
        check(scale**100 * ((1 + tilt) / 2)**cutoff <= rho**100, "tails")

    check(all(sum(a != b for a, b in zip(x, y)) == 3
              for x, y in combinations(nine, 2)), "inner distance")
    check(sum(not trifferent(t) for t in product(nine, repeat=3)) == 225,
          "bad ordered columns including repeats")
    check(162**2500 <= 45**2500 * 10**1391, "weighted pair test")
    # Raising relative distance from 0.3327 to 0.3328 fails
    # this particular tilt. This says nothing about other constructions.
    check(162**7500 > 45**7500 * 10**4172, "pair test negative control")

    g = F(1162579, 10**6)
    target = F(11625790039, 10**10)
    slack = 1 + F(1, 200000000)
    check(g < target and target**124 <= F(43589145600**6, 9**53), "pool size")
    check((target / g)**124 * slack <= 1 + F(84, 10**5), "pair reserve")
    check((target / g)**248 * slack <= 1 + F(84, 10**8), "triple reserve")
    check(((target + F(1, 10**10)) / g)**248 > 1 + F(84, 10**8),
          "triple reserve negative control")
    check(4 * (84 * 10**11 + 1)**6 <= 2**500, "polynomial loss")
    print("Passed inversion, window, tetracode and rational margin checks")


def trace(q, x):
    return frozenset(i for i, (a, b) in enumerate(zip(q, x)) if a == b)


def mask_tests(words):
    check(trifferent(words), "trifference required for the mask tests")
    n = len(words[0])
    erased = [frozenset(I) for k in range(n + 1) for I in combinations(range(n), k)]
    same = Counter()
    faces = Counter()
    for q in product(range(3), repeat=n):
        hits = {x: trace(q, x) for x in words}
        groups = {}
        for x, H in hits.items():
            groups.setdefault(H, []).append(x)
        used = set()
        for H, fiber in groups.items():
            check(len(fiber) <= 2, "third word in a matching fiber")
            if len(fiber) == 1:
                continue
            x, y = fiber
            A = trace(x, y)
            same[x, y] += 1
            check({w for w in words if hits[w] <= A} == {x, y}, "private pair")
            interval = {I for I in erased if H <= I <= A}
            check(len(interval) == 2**(len(A) - len(H)), "interval volume")
            check(not used.intersection(interval), "overlapping pair intervals")
            used.update(interval)
        for I in erased:
            kept = [x for x in words if hits[x] <= I]
            if len(kept) == 2 and I <= trace(*kept):
                faces[tuple(kept)] += 1
                check(I in used, "unaccounted isolated face")
            else:
                check(I not in used, "spurious isolated face")
    for x, y in combinations(words, 2):
        a = len(trace(x, y))
        check(same[x, y] == 3**a, "compatible masks")
        check(faces[x, y] == 5**a, "erased-coordinate multiplicity")


def check_matching(nine):
    pentagon = [tuple(map(int, x)) for x in
                ("00111", "00212", "10021", "20011", "11001",
                 "12002", "12100", "22200", "01210", "02220")]
    check(Counter(trace((0,)*5, x) for x in pentagon) ==
          Counter({frozenset((i, (i+1) % 5)): 2 for i in range(5)}), "five-cycle")
    square = [tuple(0 if j in (i, (i+1) % 4) else bit for j in range(4))
              for i in range(4) for bit in (1, 2)]
    check(not trifferent(square), "doubled square negative control")
    for words in (nine, pentagon, [x + (0, 1, 2) for x in nine[:4]]):
        mask_tests(words)
    rho = F(99999, 100000)
    check(F(1404, 1000)**100 * 2**51 <= (2*rho)**100, "word threshold")
    check(F(1219, 1000)**100 * F(2, 3)**49 <= (F(9999, 10000)*rho**2)**100,
          "matched endpoints")
    check(3 * F(9999, 10000)**12000 < 1, "pinning")
    check(F(15666, 10000) < F(15667, 10000)*rho**2 and
          F(15667, 10000)**100 <= F(5, 2)**49, "partial masks")
    print("Passed isolation, erased faces, five-cycle and exact exponential tests")


def verify_extensions(nine):
    rho = F(99999, 100000)
    check((F(10109, 10000) * F(41, 36))**100 <= F(4, 3)**49, "mask tail")
    check((F(10110, 10000) * F(41, 36))**100 > F(4, 3)**49, "mask negative control")
    check(F(10107, 10000) <= F(10109, 10000) * F(9999, 10000) * rho, "mask list")
    check(F(7, 6) * F(1001, 1000)**50 <= F(103, 100)**7, "rival tilt")
    check(F(10009, 10000) <= F(1001, 1000) * rho, "rival list")
    check(F(94, 100)**96 * F(89, 100) >= F(294, 300)**300, "low tail")
    check(F(106, 100)**104 * F(89, 100) >= F(306, 300)**300, "high tail")
    check(3*F(89, 100)**21 <= F(1, 2) and 9*F(89, 100)**28 <= F(1, 2),
          "coset exclusions")
    check(F(161, 162)**200 <= F(1, 2) and 81*(8400*40000)**4 < 2**200,
          "pattern deficit")
    # Directly enumerate the mask moment, including the diagonal.
    masks = list(product(range(3), repeat=4))
    for x in nine:
        inc = [(q, F(2, 3)**len(trace(x, y))) for y in nine for q in masks
               if trace(q, x) == trace(q, y)]
        for r in masks:
            check(sum(w * F(4, 3)**len(trace(r, q)) for q, w in inc) <= 2*F(41, 18)**4,
                  "mask moment")
    # At codeword masks of a linear trifferent code, the reflected pairs
    # partition *all* unordered edges when the full space is used.
    edges = Counter()
    for c in nine:
        for x in nine:
            if c == x:
                continue
            y = tuple((-a-b) % 3 for a, b in zip(c, x))
            check(y in nine and y != x and trace(c, x) == trace(c, y), "reflection")
            edges[frozenset((x, y))] += 1
    check(len(edges) == 36 and set(edges.values()) == {2}, "unique center")
    print("Passed both list estimates, generator costs, mask moments and reflected pairs")


def main():
    nine = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
    verify_two_ends(nine)
    verify_extensions(nine)
    check_matching(nine)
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
