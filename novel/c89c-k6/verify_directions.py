"""Check each direction monomial and recover the original scalar histogram."""
from collections import Counter
from itertools import product
import sys

actual = Counter()
for line in sys.stdin:
    color, key, count = map(int, line.split())
    actual[color, key] += count

expected = Counter({(0, 0): 568560975872, (1, 0): 704202670080})
dirs = (1, 16, 256, 4096)
for d in dirs:
    for k, value in enumerate((0, 80334028800, 14537195520, 1102970880,
                               365690880, 16416768, 21626880, 0, 491520, 327680)):
        expected[0, d*k] += value
    expected[1, 2*d] -= 1692794880
    expected[1, 3*d] -= 151388160
for k, coeff in enumerate((0, 80469688320, 5037096960, 192675840)):
    for terms in product(dirs, repeat=k):
        expected[1, sum(terms)] += coeff
expected[1, sum(dirs)] += 165150720
if expected != actual:
    raise ValueError((expected-actual, actual-expected))
for c in (0, 1):
    row = [0]*16
    for (color, key), count in actual.items():
        if color == c:
            row[sum((key >> i) & 15 for i in range(0,16,4))] += count
    print(*row)
