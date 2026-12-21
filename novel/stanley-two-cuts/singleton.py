"""Independent direct enumeration. Run from the directory containing check.py."""
from collections import Counter
from itertools import combinations
from check import forests, edges

def test_full(n):
    known = {}
    count = 0
    for tree in forests(n-1, (n-1)//2):
        count += 1
        es = edges(tree)
        hist = Counter(j for j, _ in es)
        inside = Counter()
        cuts = Counter()
        for p, (b, stop) in enumerate(es):
            for q in range(p+1, len(es)):
                a = es[q][0]
                if q < stop:
                    parts = a,b-a,n-b
                    inside[a,b] += 1
                else:
                    parts = a,b,n-a-b
                cuts[tuple(sorted(parts))] += 1
        if n == 15:
            assert inside[6,7] <= hist[7]
            assert 5*(hist[5]-inside[5,7])+7*hist[7] <= 14
            assert inside[5,6]+inside[5,7]-inside[6,7] <= hist[5]
        if n in (17,18):
            a,b,c,r = (hist[j] for j in (4,6,7,8))
            assert inside[7,8] <= min(c,r) and inside[6,7] <= min(b,c)
            assert 7*(c-inside[7,8])+8*r <= n-1
            assert inside[6,8]+inside[7,8] <= r+inside[6,7]
            assert inside[4,6]+inside[4,8]-inside[6,8] <= a
            assert 4*(a-inside[4,6]-inside[4,8])+6*(b-inside[6,8])+8*r <= n-1
        key = (tuple(sorted(hist.items())),tuple(sorted(cuts.items())))
        value = tuple(sorted(inside.items()))
        assert known.setdefault(key,value) == value, (n,tree)
    print(n,count,len(known),flush=True)
    return count

def check_null_vector():
    # A signed difference obeying all the linear equalities, before packing.
    v = Counter({(1,6):1,(2,5):-1,(2,6):-1,(3,5):1,(4,6):1,
                 (5,6):-1,(5,7):-1,(6,7):1})
    effect = Counter()
    for (i,j),delta in v.items():
        effect[tuple(sorted((i,j-i,15-j)))] += delta
        effect[tuple(sorted((i,j,15-i-j)))] -= delta
    assert not any(effect.values())
    assert all(sum(v[i,j] for i in range(1,j))==0 for j in range(2,8))

check_null_vector()
assert sum(test_full(n) for n in range(3,19)) == 155846
