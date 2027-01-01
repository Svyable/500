"""Independent audit of the four-symbol construction, including every 11-site outage."""
from collections import Counter
from itertools import combinations, product

A = "1100 0033 1030 0103 0310 2001 0220 3002 1313 2131 0011 2300".split()
B = "0103 1030 0130 1003 2300 0011 2333 1111 3200 0022 2010 0301".split()
ALPHABET = "0123"
BACKGROUND = (0, 1, 2, 3, 4, 5, 10, 11)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def hits(x, y):
    return sum(a == b for a, b in zip(x, y, strict=True))


def counts(rows):
    return [Counter(column) for column in zip(*rows, strict=True)]


def same_distances(a, b):
    return all(hits(x, y) == hits(u, v)
               for (x, u), (y, v) in combinations(zip(a, b, strict=True), 2))


def blocks():
    check(len(set(A)) == len(set(B)) == len(A) == len(B) == 12, "block collision")
    check(all(len(w) == 4 and set(w) <= set(ALPHABET) for w in A + B), "alphabet")
    check(same_distances(A, B), "block distances")
    for labels in (range(10), BACKGROUND):
        check(counts([A[i] for i in labels]) == counts([B[i] for i in labels]),
              "unbalanced block")
    check([w.count("0") for w in A] == [2] * 8 + [0, 0, 2, 2], "zero witness")
    for attack in product(ALPHABET, repeat=4):
        check(min(hits(attack, w) for w in A[:8]) <= 2, "A reply")
        check(min(hits(attack, w) for w in B[:8]) == 0, "B reply")
    for attack in product(ALPHABET, repeat=3):
        check(any(t not in attack for t in ALPHABET), "tag reply")


def two_blocks(table):
    for i, j in product(range(12), repeat=2):
        ordinary = i < 8 and j < 8
        if ordinary or (i in (8, 9) and j in BACKGROUND) or (j in (8, 9) and i in BACKGROUND):
            for t in ALPHABET:
                yield table[i] + table[j] + (3 * t if ordinary else "00" + t)


def all_outages(rows, bound):
    # Bit p marks a response by actual plan p. Intersecting all three masks
    # requires a single plan to satisfy both block caps and miss the tag.
    def masks(start, width, cap):
        for attack in product(ALPHABET, repeat=width):
            yield sum(1 << p for p, row in enumerate(rows)
                      if hits(attack, row[start:start + width]) <= cap)

    for left, right, tag in product(masks(0, 4, bound), masks(4, 4, bound), masks(8, 3, 0)):
        if not left & right & tag:
            raise ValueError("uncovered outage")


def main():
    blocks()
    a, b = list(two_blocks(A)), list(two_blocks(B))
    check(len(a) == len(b) == len(set(a)) == len(set(b)) == 384, "plan collision")
    check(counts(a) == counts(b), "site counts")
    check(same_distances(a, b), "labelled distances")
    check(min(row.count("0") for row in a) == 4, "A lower bound")
    all_outages(a, 2)
    all_outages(b, 0)
    # Swapping two labels preserves every site histogram and both costs.
    mutant = [b[1], b[0], *b[2:]]
    check(counts(a) == counts(mutant) and not same_distances(a, mutant), "label swap missed")
    print("384 plans, 73,536 pairs, 4,194,304 outages per menu, costs 4 and 0. Label swap detected.")


if __name__ == "__main__":
    main()
