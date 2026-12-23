"""Independent exact checks (also active under python -O)."""
from itertools import combinations_with_replacement, product
from math import prod

def check(condition, case):
    if not condition:
        raise AssertionError(case)

checked = 0
assignments = 0
for L in range(1, 25):
    ds = [d for d in range(1, L + 1) if L % d == 0]
    masks = {d: [sum(1 << x for x in range(r, L, d)) for r in range(d)] for d in ds}
    for n in range(5):
        for a in combinations_with_replacement(ds, n):
            if any(y % x for x, y in zip(a, a[1:])) or prod(a) > 20_000:
                continue
            best = 0
            for cs in product(*(masks[d] for d in a)):
                covered = 0
                for c in cs:
                    covered |= c
                best = max(best, covered.bit_count())
                assignments += 1
            w = sum(L // d for d in a)
            check(best == min(w, L), (L, a, best, w))
            check((w <= L) == (best == w), (L, a, "packing"))
            checked += 1
check(max(sum(x % 2 == a or x % 3 == b for x in range(6))
          for a, b in product(range(2), range(3))) == 4, "nonchain control")
print(f"{checked} chains; {assignments} assignments; nonchain control passed")
