"""Independent finite checks for the board and directed-cycle arguments."""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

def require(condition, message):
    if not condition:
        raise ValueError(message)


def boards():
    # Enumerate every binary 3 by 4 board having no transversal.
    choices = list(permutations(range(4), 3))
    counts = [0]*13
    for a, b, c in product(range(16), repeat=3):
        if any((a >> x) & (b >> y) & (c >> z) & 1 for x, y, z in choices):
            continue
        deg = sorted(i.bit_count() for i in (a,b,c))
        counts[sum(deg)] += 1
        if sum(deg) >= 7:
            require(deg[0] == 0 and deg[1] >= 3 and deg[2] == 4, 'rectangle')
    require(counts[7] == 24 and counts[8] == 3 and not sum(counts[9:]), 'census')
    print('Boards with no transversal, by number of entries', counts)
    for r in range(1, 100):
        require(comb(3*r-1, r) == 2*comb(3*r-1, r-1), 'layer normalization')


def cycles():
    ids = range(5)
    arcs = list(permutations(ids, 2))
    sets = {}
    for i, j in arcs:
        edge = []
        for t in range(1,7):
            target = 2*t + (t == i+1) - (t == j+1)
            edge.extend(range(6*t-(target-len(edge)), 6*t))
        require(len(set(edge)) == len(edge) == 12 and min(edge) >= 0 and max(edge) < 37, 'layer')
        dev = [3*sum(v < t for v in edge)-t for t in range(6,31,6)]
        require(sorted(dev) == [-3,0,0,0,3], 'mass')
        sets[i,j] = tuple(edge)
    require(len(set(sets.values())) == 20, 'distinctness')
    triangles = set()
    for i, j, k in permutations(ids, 3):
        keys = [(i,j), (j,k), (k,i)]
        deadlines = sorted(x for e in keys for x in sets[e])
        require(all(t <= z for t, z in enumerate(deadlines)), 'packing')
        triangles.add(sum(1 << arcs.index(e) for e in keys))
    require(len(triangles) == 20, 'triangle count')
    # Verify the exact digraph cap by descending through 20-bit masks.
    def independent(m):
        return all((m & t) != t for t in triangles)
    for size in range(20, -1, -1):
        if any(independent(sum(1 << i for i in s)) for s in combinations(range(20), size)):
            break
    require(size == 12 and Fraction(40,3) > size, 'digraph cap')
    print('20 distinct rank-12 edges, 20 triangle constraints, cap 12, point 40/3')


if __name__ == '__main__':
    boards()
    cycles()
