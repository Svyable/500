"""Independent unordered-tree and truncated cut-polynomial checks."""
from functools import cache
from itertools import combinations
from collections import Counter

def fork(a, b):
    return tuple(sorted((a, b)))

L = ()
C = fork(L, L)
A, B = fork(C, C), fork(L, fork(L, C))
P = 1000000007
K = 66

@cache
def size(t):
    return 1 + sum(map(size, t))

def direct(t, k):
    edges = []
    def walk(s, parent):
        i = len(edges) + 1
        edges.append((parent, i))
        for child in s:
            walk(child, i)
    for child in t:
        walk(child, 0)
    counts = Counter()
    for cut in combinations(range(len(edges)), k):
        weights = [1] * (1 + len(edges))
        for i in reversed(range(len(edges))):
            u, v = edges[i]
            if i not in cut:
                weights[u] += weights[v]
                weights[v] = 0
        counts[tuple(sorted(x for x in weights if x))] += 1
    return counts

# Root variable evaluated at z. Closing a root component of order j
# gives sum(z**j for z in palette). No orientation multiplier.
@cache
def poly(t, palette):
    if not t:
        return [[z] + [0]*K for z in palette]
    def edge(u):
        rows = poly(u, palette)
        closed = [0] + [sum(col) % P for col in zip(*rows)]
        return [[(a+b) % P for a,b in zip(row, closed)] for row in rows]
    return [[z * sum(a[i]*b[k-i] for i in range(k+1)) % P for k in range(K+1)]
            for z,a,b in zip(palette, edge(t[0]), edge(t[1]))]

for n in range(6):
    assert A != B and size(A) == size(B) == 8*4**n-1
    if n:
        assert size(A[0]) == size(A[1]) == size(B[0]) == size(B[1])
    if n <= 1:
        for k in range(2**(n+1)-1):
            assert direct(A, k) == direct(B, k)
    for palette in [(2,3,5), (7,11,13,17)]:
        x,y = poly(A, palette), poly(B, palette)
        first = next(k for k in range(K+1) if any(a[k]!=b[k] for a,b in zip(x,y)))
        assert first == 2**(n+1)-1
        full = next(k for k in range(K+1) if sum(a[k]-b[k] for a,b in zip(x,y)) % P)
        assert full >= first
    print(n, size(A), first, full)
    A,B = fork(fork(A,A),fork(B,B)),fork(fork(A,B),fork(A,B))
assert 511 < 6*2**7-2 and 8191 < 6*2**15-2

# Independent boundary checks. Use the published odd formula directly.
for m in range(2, 4097):
    level = (m+1).bit_length()-1
    order = 8*4**level-1
    proposed = (6*2**(m//2) if m%2 == 0 else 18*2**(m//2-1))-2
    assert 2**level-2 < m <= 2**(level+1)-2
    assert order < 8*(m+1)**2
    assert (order < proposed) == (m in (13,14) or m >= 17)
    if m >= 18:
        r = (m-18)//4
        assert 2**r * 8*(m+1)**2 <= proposed
print("Parity, depth, strict comparison and factor checks passed through 4096")
