"""Independent small cyclic checks for the multiplier theorem and its boundary."""
from itertools import combinations, permutations
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def perfect(d, v):
    return sorted((a - b) % v for a, b in permutations(d, 2)) == list(range(1, v))


def multipliers(d, v):
    return [t for t in range(1, v) if gcd(t, v) == 1 and {(t*x) % v for x in d} == d]


def sidon(d, v):
    return len({(a - b) % v for a, b in permutations(d, 2)}) == len(d)*(len(d)-1)


for n in [2, 3, 4, 5]:
    v = n*n+n+1
    count = bad = 0
    for tail in combinations(range(1, v), n):
        d = {0, *tail}
        if not perfect(d, v):
            continue
        center = (sum(d)*pow(n+1, -1, v)) % v
        normal = {(x - center) % v for x in d}
        m = multipliers(normal, v)
        count += 1
        bad += not sidon(m, v)
        assert all(t in m for t in range(1, n+1) if n % t == 0)
    assert count > 0
    assert n != 5 or not bad
    assert n != 4 or bad
    print(n, count, bad)

d = {3, 6, 12, 7, 14}
assert perfect(d, 21)
assert {1, 2, 8, 16} <= set(multipliers(d, 21))
assert (8-1) % 21 == (2-16) % 21 != 0

for q, a, b, i, j in [(1031, 7, 31, 103, 103), (191, 127, 7, 95, 5)]:
    assert pow(a, i, q) == pow(b, j, q) == q-1
    assert pow(3, 2*j, q) != 1
    assert pow(b, 2*j, q) == 1
    print(q, a, b, pow(3, 2*j, q))
