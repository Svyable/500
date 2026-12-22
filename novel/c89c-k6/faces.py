"""Independent square completion count. Run with Python 3.11+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

def check(cond):
    if not cond:
        raise ValueError("square completion check failed")

def Q(x):
    return int(bool(x & 3)) ^ int(x & 12 == 8)

def phase(x, i):
    return (x & [2, 0, 14, 6][i]).bit_count() % 2

dirs = (1, 3, 6, 14)
vertices = [0]
for d in dirs:
    vertices += [x ^ d for x in vertices]
check(len(set(vertices)) == 16)
for mask, x in enumerate(vertices):
    check(Q(x) == int(mask.bit_count() in (1, 2)))

faces = set()
for x in vertices:
    for i, j in combinations(range(4), 2):
        a, b = dirs[i], dirs[j]
        square = (x, x ^ a, x ^ b, x ^ a ^ b)
        faces.add(frozenset(square))
        check(phase(x, i) == phase(x ^ a, i))
        check(phase(x, j) == phase(x ^ b, j))
        check(phase(x, i) ^ phase(x ^ a, j) ^ phase(x, j) ^ phase(x ^ b, i))
        check(not any(all(Q(z ^ y) for y in square) for z in vertices))
        good = []
        for z, t in product(vertices, repeat=2):
            if Q(z ^ t) and len({Q(z ^ y) ^ Q(t ^ y) for y in square}) == 1:
                good.append((z, t))
                check(z ^ t not in dirs)
        check(len(good) == 16)
check(len(faces) == 24)

def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)

completion = F(0)
for a, b in product(range(1,8), repeat=2):
    w = [0]*4 + [a,b]
    rows = [((w[i]^w[j]) << (3*i)) ^ ((w[i]^w[j]) << (3*j))
            for i,j in combinations(range(6),2) if w[i] != w[j]]
    r = rank(rows)
    check(r == (5 if a == b else 9))
    completion += F(1,64 * 2**r * (16 if a == b else 1))
check(completion == F(49,32768))
unit = 2**55 * comb(6,4) * factorial(4) * F(1,128**4) * completion / 8
check(unit == 9031680)

# Four independent split bits induce each parity-compatible pattern twice.
for parity in (0,1):
    hist = [0]*16
    for bits in range(16):
        mask = bits ^ ((bits >> 1) | ((bits & 1) << 3)) ^ parity
        hist[mask] += 1
    check(all(n == 2*(i.bit_count()%2 == parity) for i,n in enumerate(hist)))
print("24 faces per cube, completion", completion, "coefficient per face", unit)
