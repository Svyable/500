"""Validate each record emitted by exchange.cpp by direct triple enumeration."""
from itertools import combinations, product
import sys

def check(ok):
    if not ok:
        raise ValueError("invalid exchange certificate")

base = [tuple((int(t) + i) % 3 for t, i in zip(offset,
        [x]*4 + [y]*3 + [x+y]*2 + [x-y]*2))
        for offset in ("00000000000", "02200211000", "02120001010", "00220212221")
        for x, y in product(range(3), repeat=2)]

def verify(code):
    check(len(set(code)) == len(code))
    for triple in combinations(code, 3):
        check(any(len(set(col)) == 3 for col in zip(*triple)))

verify(base)
best = [0]*11
summary = []
for line in sys.stdin:
    if line.startswith("d="):
        d, size, mask, tag, *ids = line.split()
        d = int(d[2:])
        deleted = int(mask[5:], 16)
        check(0 <= deleted < 2**36 and deleted.bit_count() == d)
        check(tag == "additions" and len(ids) == int(size[4:]) > best[d])
        added = [tuple(int(v)//3**i % 3 for i in range(11)) for v in ids]
        check(all(0 <= int(v) < 3**11 for v in ids))
        check(set(base).isdisjoint(added))
        verify([w for i, w in enumerate(base) if not deleted >> i & 1] + added)
        best[d] = len(ids)
    else:
        summary.append(list(map(int, line.split())))
check(summary == [[0,0,0],[1,0,0],[2,0,0],[3,72,1],[4,2268,2],[5,34704,3],[6,342558,4],[7,2440584,5],[8,13275963,6],[9,56828976,7],[10,194463036,8]])
check(best == [a for d, count, a in summary])
print("Verified all record witnesses and census totals against the reference run.")

# A second 36-word code and one family attaining the exchange profile.
cycle = [0, 9, 18, 33, 3, 12, 21, 27, 6, 15, 24, 30]
fixed = [w for i,w in enumerate(base) if i not in cycle]
old = [base[i] for i in cycle]
new = [w[:5] + ((2,1) if w[5] == 0 else (0,0)) + w[7:] for w in old]
check(set(new).isdisjoint(base))
verify(fixed + new)
for i, u in enumerate(new):
    for j, v in enumerate(old):
        blocked = any(all(len(set(col)) < 3 for col in zip(u,v,w)) for w in fixed)
        check(blocked == ((i-j) % 12 in (1,11)))
for d in range(3,12):
    verify(fixed + old[d:] + new[1:d-1])
