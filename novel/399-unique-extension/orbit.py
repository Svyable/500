"""Check the normal form and the full orbit of the census output."""
from itertools import combinations, permutations, product
from pathlib import Path
import sys

CLASSES = (0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 3)
OFFSETS = ("00000000000", "02200211000", "02120001010", "00220212221")


def normalized_index(w):
    x, y = w[0], w[4]
    delta = (x, y, x+y, x-y)
    value = 0
    for j in range(10, -1, -1):
        if j not in (0, 4):
            value = value*3 + (w[j] - delta[CLASSES[j]]) % 3
    return value


def normal_form():
    offsets = [tuple(map(int, row)) for row in OFFSETS]
    if [normalized_index(row) for row in offsets] != [0, 386, 2453, 13038]:
        raise ValueError("offset mismatch")
    words = set()
    for row, x, y in product(offsets, range(3), range(3)):
        delta = (x, y, x+y, x-y)
        words.add(tuple((a + delta[i]) % 3 for a, i in zip(row, CLASSES)))
    if len(words) != 36:
        raise ValueError("word count")
    for triple in combinations(words, 3):
        if not any(len(set(t)) == 3 for t in zip(*triple)):
            raise ValueError(triple)
    print("36 distinct words. All 7,140 triples separated.")
    return offsets


def check(path):
    offsets = normal_form()
    rows = [tuple(map(int, line.split()[1:]))
            for line in Path(path).read_text().splitlines() if line.startswith("four ")]
    orbit = set()
    groups = [tuple(i for i, c in enumerate(CLASSES) if c == j) for j in range(4)]
    for parts in product(*(permutations(group) for group in groups)):
        order = sum(parts, ())
        orbit.add(tuple(sorted(normalized_index([w[i] for i in order]) for w in offsets[1:])))
    if len(rows) != 576 or len(orbit) != 576 or orbit != set(rows):
        raise ValueError("census and orbit differ")
    print("All 576 normalized four-plane sets are in one orbit.")


if __name__ == "__main__":
    check(sys.argv[1])
