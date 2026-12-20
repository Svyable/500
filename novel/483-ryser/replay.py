"""Independent permutation and transposition graph replay."""
from itertools import combinations, permutations
from pathlib import Path
import re

source = Path('Exchange.lean').read_text()


def square(name, n):
    block = source.split('def ' + name + ' : Square')[1].split('(rows.get i)')[0]
    rows = [tuple(map(int, row.split(','))) for row in re.findall(r'#v\[([0-9,]+)\]', block)]
    assert len(rows) == n
    assert all(sorted(row) == list(range(n)) for row in [*rows, *zip(*rows)])
    return rows


def missing(L, p):
    return set(range(len(L))) - {row[j] for row, j in zip(L, p)}


def swaps(p):
    for i, j in combinations(range(len(p)), 2):
        q = list(p)
        q[i], q[j] = q[j], q[i]
        yield tuple(q)


L = square('five', 5)
start = tuple(range(5))
H = {p: missing(L, p) for p in permutations(start)}
assert H[start] == {1}
seen = {start}
queue = [start]
for p in queue:
    assert len(H[p]) == 1
    assert any(len(H[q]) == 1 and H[p] != H[q] for q in swaps(p))
    for q in swaps(p):
        if len(H[q]) <= len(H[p]) and q not in seen:
            seen.add(q)
            queue.append(q)
assert min(sum(i != j for i, j in enumerate(p)) for p in H
           if p != start and H[p] <= H[start]) == 4
path = [start, (1,0,2,3,4), (2,0,1,3,4), (4,0,1,3,2)]
assert all(q in swaps(p) for p, q in zip(path, path[1:]))
assert [H[p] for p in path] == [{1}, {0}, {0,4}, set()]
print(len(seen), 'states in the neutral component. Three swaps escape with one extra hole.')

L = square('hard', 7)
ts = [p for p in permutations(range(7)) if not missing(L, p)]
assert len(ts) == 14
for p in ts:
    assert any(L[i][p[j]] == L[j][p[k]] == L[k][p[i]]
               for i, j, k in permutations(range(7), 3))
print('Every one of the 14 transversals has a monochromatic triangle.')

# Test every legal swap, including the ones that change the hole set.
stall = (2,0,5,1,4,3,6)
target = (4,0,6,3,5,1,2)
assert target in ts


def distance(q):
    return sum(x != y for x, y in zip(q, target))


assert all(distance(q) >= 6 and missing(L, q)
           for q in swaps(stall) if len(missing(L, q)) <= 2)
p = [2,3,5,1,4,0,6]
trace = []
for i, j in [(1,5), (4,6), (0,6), (2,4), (3,5)]:
    trace.append((distance(p), len(missing(L, p))))
    p[i], p[j] = p[j], p[i]
    if len(trace) == 1:
        assert tuple(p) == stall
assert tuple(p) == target
assert trace == [(7,1), (6,2), (6,2), (4,1), (2,2)]
print('Verified the blocked state and the four-swap escape to the fixed target.')
