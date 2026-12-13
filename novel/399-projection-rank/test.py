"""Independent finite regression controls. No input to Lean."""
from itertools import combinations, product
from math import comb
from collections import Counter


def require(ok):
    if not ok:
        raise ValueError("failed finite regression control")


def valid(words):
    return all(any(len(set(c)) == 3 for c in zip(*t)) for t in combinations(words, 3))


def support(x, y):
    return sum(1 << i for i, (a, b) in enumerate(zip(x, y)) if a != b)


def audit(words, n):
    counts = Counter(support(x, y) for x, y in combinations(words, 2))
    for s in range(1 << n):
        w = s.bit_count()
        seen = {tuple(x[i] for i in range(n) if not s >> i & 1) for x in words}
        loss = len(words) - len(seen)
        require(2 * counts[s] <= 3 * loss <= 3 * (1 << w))
        for x in words:
            require(sum(x != y and support(x, y) == s for y in words) <= 2)
    for r in range(n + 1):
        kept = []
        for x in words:
            if all(support(x, y).bit_count() > r for y in kept):
                kept.append(x)
        require(len(words) - len(kept) <= sum(comb(n, i) for i in range(r + 1)))


total = 0
for n in range(3):
    ambient = list(product(range(3), repeat=n))
    for size in range(len(ambient) + 1):
        for words in combinations(ambient, size):
            if valid(words):
                audit(words, n)
                total += 1
tetra = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
require(valid(tetra))
audit(tetra, 4)
require(sum(len(set(t)) < 3 for t in product(range(9), repeat=3)) == 225)
require(not valid([(0, 0), (0, 1), (1, 0)]))
require((50*4000)**50 <= 5997**50 * 7**7 * 43**43)
require((50*4000)**50 > 5996**50 * 7**7 * 43**43)
require(4*(81**4*25**15)**25 <= (81**15)**25)
require(4*(81**4*25**15)**24 > (81**15)**24)
print(f"PASS: {total} trifferent sets of lengths 0–2, tetracode, negative and boundary controls")
