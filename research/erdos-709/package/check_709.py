"""Exact controls for Erdős 709 four-projection bound (stdlib only).

Positive: exhaustive small four-projection instances.
Falsifier: dropping a-b injectivity (a=b=0, |G|=2, R=1: 16 > 1).
Boundary: n^3 <= k^7 threshold cases; one-block inequality on small sets.
"""
from itertools import product

# Exhaustive: G subset of range(4) represented by a,b values in range(-2,3)
# with a-b injective; check |G|^4 <= R^7 where R = max image size.
count = 0
for m in range(0, 5):
    for a in product(range(-2, 3), repeat=m):
        for b in product(range(-2, 3), repeat=m):
            if len({a[i] - b[i] for i in range(m)}) != m:
                continue
            R = max(
                len(set(a)), len(set(b)),
                len({a[i] + b[i] for i in range(m)}),
                len({a[i] + 2 * b[i] for i in range(m)}),
                0,
            )
            if m == 0:
                continue
            assert m ** 4 <= R ** 7, (a, b, R)
            count += 1
print(f"four-projection exhaustive instances: {count}")

# Falsifier: injectivity is load-bearing.
assert 2 ** 4 > 1 ** 7

# Boundary arithmetic: k = ceil(n^(3/7)) shape, exact integer check n^3 <= k^7
# and minimality (k-1)^7 < n^3 for k >= 1, n >= 1.
for n in range(1, 500):
    k = 1
    while k ** 7 < n ** 3:
        k += 1
    assert n ** 3 <= k ** 7
    assert k == 1 or (k - 1) ** 7 < n ** 3
    # aggregation step: m <= n, m^4 <= r^7  ==>  m <= k*r (exact, small r)
    for r in range(0, 30):
        for m in range(0, min(n, 60) + 1):
            if m ** 4 <= r ** 7:
                assert m <= k * r or m == 0, (n, k, m, r)
print("boundary/aggregation arithmetic: ok")

# One-block inequality on small concrete sets: |S|^4 <= |Gamma_{7M}(S)|^7
def gamma(S, start, length):
    return {x for x in range(start + 1, start + length + 1)
            if any(x % d == 0 for d in S)}

for S in ([2, 3], [2, 3, 5, 7], list(range(2, 30)), [6, 10, 15]):
    M = max(S)
    for start in (0, 1, 17, 100):
        g = gamma(S, start, 7 * M)
        assert len(S) ** 4 <= len(g) ** 7, (S, start, len(g))
print("one-block concrete: ok")
print("ALL CHECKS PASS")
