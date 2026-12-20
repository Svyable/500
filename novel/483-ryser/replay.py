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

# Order nine. Independent graph search with and without a distance restriction.
source = Path('Nine.lean').read_text()
L = square('nine', 9)
start = tuple(range(9))
goal = (2, 3, 4, 5, 0, 1, 6, 7, 8)
assert not missing(L, goal)


def gap(p):
    return sum(x != y for x, y in zip(p, goal))


def explore(monotone):
    levels = {start: 0}
    queue = [start]
    for p in queue:
        if not missing(L, p):
            return levels[p], levels
        for q in swaps(p):
            if q in levels or (monotone and gap(q) > gap(p)):
                continue
            if len(missing(L, q)) <= 2:
                levels[q] = levels[p] + 1
                queue.append(q)
    return None, levels


end, component = explore(True)
assert end is None and set(component) == {start, (1,0,2,3,4,5,6,7,8)}
assert all(gap(p) == 6 and len(missing(L, p)) == 2 for p in component)
assert explore(False)[0] == 3
print('Order nine: two states with nonincreasing distance. Minimum escape length three.')

# Check the radius-six hypothesis for all one-hole starts on this square.
indices = tuple(combinations(range(9), 3))
targets = [p for p in permutations(range(9)) if not missing(L, p)]
covered = {(i, j, k, t[i], t[j], t[k]) for t in targets for i, j, k in indices}
starts = 0
for p in permutations(range(9)):
    if len(missing(L, p)) == 1:
        starts += 1
        assert any((i, j, k, p[i], p[j], p[k]) in covered for i, j, k in indices)
assert len(targets) == 226 and starts > 0
print(f'Order nine: {len(targets)} transversals cover all {starts} one-hole starts within six rows.')

# The same three moves descend strictly toward a different transversal.
p = list(start)
path = [start]
for i, j in [(0, 6), (0, 2), (0, 3)]:
    p[i], p[j] = p[j], p[i]
    path.append(tuple(p))
assert path[-1] in targets
assert [len(missing(L, q)) for q in path] == [2, 1, 2, 0]
assert [sum(x != y for x, y in zip(q, path[-1])) for q in path] == [4, 3, 2, 0]
assert gap(path[1]) > gap(start)

# A non-Latin control. Compare the entire reachable set to the Lean pool.
seed = (1, 2, 0, 4, 5, 6, 3, 7, 8)
symbols = (7, 3, 5, 0, 1, 2, 4, 7, 8)
control = [[i if i == j else symbols[i] if j == seed[i] else 7
            for j in range(9)] for i in range(9)]
assert not missing(control, start) and missing(control, seed) == {6}
assert len(set(control[0])) < 9
queue = [seed]
seen = {seed}
for p in queue:
    assert missing(control, p)
    for q in swaps(p):
        if q not in seen and len(missing(control, q)) <= 2:
            seen.add(q)
            queue.append(q)
block = Path('Boundary.lean').read_text().split('private def pool')[1].split('private def sealedRow')[0]
pool = [tuple(map(int, row.split(','))) for row in re.findall(r'#v\[([0-9,]+)\]', block)]
assert len(pool) == len(seen) == 44 and set(pool) == seen
print('Non-Latin control verified. All 44 reachable states have holes.')

source = Path('Completion.lean').read_text()
filled = square('filled9', 9)
assert all(filled[i][j] == control[i][j] for i in range(9) for j in (i, seed[i]))
p = list(seed)
for i, j, holes in [(0, 3, 2), (1, 8, 2), (2, 6, 0)]:
    p[i], p[j] = p[j], p[i]
    assert len(missing(filled, p)) == holes

# Independent finite test of the stronger Slide conjecture. Join capped
# orders whenever they share n-3 cells with distinct symbols.
def shared_components(board):
    n = len(board)
    cores = {}
    parent = []
    terminal = []
    keep = list(combinations(range(n), n-3))

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for order in permutations(range(n)):
        symbols = [row[j] for row, j in zip(board, order)]
        count = len(set(symbols))
        if count < n-2:
            continue
        index = len(parent)
        parent.append(index)
        if count == n:
            terminal.append(index)
        for rows in keep:
            if len({symbols[i] for i in rows}) == n-3:
                cells = bytes(n*i + order[i] for i in rows)
                previous = cores.setdefault(cells, index)
                parent[root(previous)] = root(index)
    assert terminal and {root(i) for i in range(len(parent))} == {root(i) for i in terminal}
    print(f'Order {n} shared cores cover all {len(parent)} capped orders.')


source = Path('Exchange.lean').read_text()
shared_components(square('five', 5))
board7 = square('hard', 7)
shared_components(board7)
source = Path('Nine.lean').read_text()
shared_components(square('nine', 9))

initial = (0, 1, 5, 6, 3, 4, 2)
destination = (1, 6, 5, 0, 3, 4, 2)
assert missing(board7, initial) == missing(board7, destination) == {5}
queue = [initial]
levels = {initial: 0}
for p in queue:
    if p == destination:
        break
    for q in swaps(p):
        if len(missing(board7, q)) > 2 or q in levels:
            continue
        if p == initial:
            assert sum(x != y for x, y in zip(q, destination)) >= 4
        levels[q] = levels[p] + 1
        queue.append(q)
assert levels[destination] == 4

# A meet-in-the-middle check independent of the kernel's color test.
source = Path('Seventeen.lean').read_text()
board17 = square('distant', 17)
identity = tuple(range(17))
destination = (1, 2, 0) + identity[3:]
assert missing(board17, identity) == missing(board17, destination) == {4}


def expand(states):
    return states | {q for p in states for q in swaps(p) if len(missing(board17, q)) <= 2}


left = expand(expand({identity}))
right = expand(expand({destination}))
assert (len(left), len(right)) == (538, 541)
assert all(all(q[i] != destination[i] for i in range(3)) for q in left)
assert all(any(q[i] == destination[i] for i in range(3)) for q in right)
assert expand(left).isdisjoint(right)
assert not expand(left).isdisjoint(expand(right))
print('Order 17 prescribed rotation needs exactly six swaps.')
