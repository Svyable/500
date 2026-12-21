"""Exact independent recurrence replay; no use of the Lean evaluator."""
from collections import Counter
from functools import cache
from itertools import combinations

L = ()
A = ((L, L, L, L), ((L,), (L,)))
B = ((L, L, (L,)), (L, L, (L,)))


@cache
def rooted(tree, cap):
    """States (root-component size, sorted detached sizes) by cut grade."""
    rows = [Counter() for _ in range(cap + 1)]
    rows[0][1, ()] = 1
    for child in tree:
        out = [Counter() for _ in rows]
        for i, row in enumerate(rows):
            for j, child_row in enumerate(rooted(child, cap - i)):
                for (s, S), x in row.items():
                    for (q, Q), y in child_row.items():
                        out[i+j][s+q, tuple(sorted(S+Q))] += x*y
                        if i+j < cap:
                            out[i+j+1][s, tuple(sorted(S+Q+(q,)))] += x*y
        rows = out
    return rows


def root_direct(parent, cap):
    """Independent check of the seed using literal deleted edges."""
    rows = [Counter() for _ in range(cap + 1)]
    for k in range(cap + 1):
        for cut in combinations(range(1, len(parent)), k):
            def rep(v):
                while v and v not in cut:
                    v = parent[v]
                return v
            sizes = Counter(rep(v) for v in range(len(parent)))
            rows[k][sizes[0], tuple(sorted(sizes[x] for x in cut))] += 1
    return rows


def bridge(a, b, cap):
    rows = [Counter() for _ in range(cap + 1)]
    for i, row in enumerate(rooted(a, cap)):
        for j, b_row in enumerate(rooted(b, cap-i)):
            for (s, S), x in row.items():
                for (q, Q), y in b_row.items():
                    rows[i+j][tuple(sorted(S+Q+(s+q,)))] += x*y
                    if i+j < cap:
                        rows[i+j+1][tuple(sorted(S+Q+(s,q)))] += x*y
    return rows


ar = root_direct([0,0,1,1,1,1,0,6,7,6,9], 3)
br = root_direct([0,0,1,1,1,4,0,6,6,6,9], 3)
assert ar == rooted(A, 3) and br == rooted(B, 3)
assert ar[:3] == br[:3] and ar[3] != br[3]
aa, bb, ab = A+A, B+B, A+B
g, h = bridge(aa, bb, 7), bridge(ab, ab, 7)
assert g[:7] == h[:7] and g[7] != h[7]
assert set(g[0]) == set(h[0]) == {(42,)}
assert {tuple(sorted(x)) for x in (aa,bb)}.isdisjoint({tuple(sorted(ab))})
print("42 vertices: all multiplicities agree through 6 cuts; grade 7 differs.")
print("Seed direct check: all 56 cut sets through grade 2 on each tree agree as decks.")
