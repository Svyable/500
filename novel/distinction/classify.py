"""Exact inverse for the unit-weight past/future distance. Python 3.10+.

python3 classify.py --audit 6
python3 classify.py '[[0,2,4],[2,0,2],[4,2,0]]'

The Lean search in Search.lean is the specification. This implementation
uses signed clock differences and adds pair pruning and a centering check.
"""
import json
import sys
from functools import lru_cache
from itertools import combinations
from math import prod


@lru_cache(None)
def shifts(r):
    # T(x)-T(o)=r-2a for a in {0,r} union [2,r-2].
    return (0,) if r == 0 else (r, -r, *range(r-4, 3-r, -2))


def check_metric(d):
    n = len(d)
    if any(len(row) != n for row in d):
        raise ValueError('table must be square')
    for x in range(n):
        for y in range(n):
            w = d[x][y]
            if type(w) is not int or w < 0 or (w == 0) != (x == y) or w != d[y][x]:
                raise ValueError('expected a symmetric integer metric')
            if any(w > d[x][z] + d[z][y] for z in range(n)):
                raise ValueError('triangle inequality fails')


def inverse(d):
    """Yield (inclusive past bitmasks, inclusive future bitmasks) exactly once."""
    check_metric(d)
    n = len(d)
    if not n:
        yield (), ()
        return
    if max(map(max, d)) > 2*n or any(1 in r for r in d):
        return
    U = range(n)
    pairs = list(combinations(U, 2))
    o = min(U, key=lambda i: prod(len(shifts(x)) for x in d[i]))
    # Sort small domains first. Reversal is not factored out.
    order = sorted(U, key=lambda i: (i != o, len(shifts(d[o][i])), sum(d[i])))
    t = [0]*n
    masks = [1 << i for i in U]
    legal = [[frozenset(shifts(x)) for x in row] for row in d]
    def visit(j, acc):
        if j == n:
            # Every comparable pair contributes +1 at one end and -1 at the other.
            if acc % n:
                return
            mean = acc // n
            P, F = masks.copy(), masks.copy()
            for x, y in pairs:
                delta = t[y]-t[x]
                if delta == d[x][y]:
                    P[y] |= masks[x]
                    F[x] |= masks[y]
                elif -delta == d[x][y]:
                    P[x] |= masks[y]
                    F[y] |= masks[x]
            if any(P[i].bit_count()-F[i].bit_count() != t[i]-mean for i in U):
                return
            if all((P[i]^P[k]).bit_count()+(F[i]^F[k]).bit_count()==d[i][k]
                   for i,k in pairs):
                yield tuple(P),tuple(F)
            return
        x = order[j]
        for u in shifts(d[o][x]):
            if all(u-t[y] in legal[x][y] for y in order[1:j]):
                t[x] = u
                yield from visit(j+1,acc+u)
    yield from visit(1,0)


def audit(n):
    from enumerate import orders
    U = range(n)
    pairs = list(combinations(U,2))
    fibers = {}
    for P,F in orders(n):
        key = bytes((P[i]^P[j]).bit_count()+(F[i]^F[j]).bit_count() for i,j in pairs)
        fibers.setdefault(key,set()).add((P,F))
    count = sum(map(len, fibers.values()))
    assert count == [1,1,3,19,219,4231,130023][n]
    # Relabel by row signatures to cache exact copies of the same table.
    cache = {}
    hist = {}
    for key, wanted in fibers.items():
        d = [[0]*n for _ in U]
        for (i,j),v in zip(pairs,key):
            d[i][j] = d[j][i] = v
        sig = [tuple(sorted(r)) for r in d]
        perm = sorted(U,key=lambda i: (sig[i],sorted(zip(d[i],sig))))
        c = tuple(tuple(d[i][j] for j in perm) for i in perm)
        if c not in cache:
            cache[c] = list(inverse(c))
        got = cache[c]
        assert len(got) == len(wanted) and len(set(got)) == len(got)
        def rename(A):
            return tuple(sum(((A[i]>>j)&1)<<q for q,j in enumerate(perm)) for i in perm)
        assert set(got) == {(rename(P),rename(F)) for P,F in wanted}
        hist[len(got)] = hist.get(len(got),0)+1
    print(n,'points,',count,'orders,',len(fibers),'tables,',len(cache),'searches,',
          'multiplicities',dict(sorted(hist.items())),flush=True)


if __name__ == '__main__':
    if sys.argv[1:2] == ['--audit']:
        for n in range(1,1+int(sys.argv[2])):
            audit(n)
    else:
        table = json.loads(sys.argv[1])
        for P,F in inverse(table):
            print(json.dumps([[j for j in range(len(F)) if f>>j & 1] for f in F]))
