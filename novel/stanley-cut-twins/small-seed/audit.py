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

# Mixed 11+6 seeds: arbitrary root identification is concatenation of children.
C = (L, L, ((L,),))
D = ((L,), (L, L))
assert rooted(C, 2)[:2] == rooted(D, 2)[:2]
assert rooted(C, 2)[2] != rooted(D, 2)[2]
g, h = bridge(A+C, B+D, 6), bridge(A+D, B+C, 6)
assert g[:6] == h[:6] and set(g[0]) == {(32,)}
assert sum(sum(row.values()) for row in g[:6]) == 206368
assert sum(g[6].values()) == sum(h[6].values()) == 736281
assert sum(g[6][p] != h[6][p] for p in g[6].keys() | h[6].keys()) == 29
assert (g[6][(1,1,2,3,3,6,16)], h[6][(1,1,2,3,3,6,16)]) == (94, 93)


def degree_six_signature(left, right):
    adj = [[], []]

    def join(u, v):
        adj[u].append(v)
        adj[v].append(u)

    def attach(root, children):
        for child in children:
            v = len(adj)
            adj.append([])
            join(root, v)
            attach(v, child)

    join(0, 1)
    attach(0, left)
    attach(1, right)
    return [sum(len(adj[v]) == 5 for v in nbrs)
            for nbrs in adj if len(nbrs) == 6]


assert degree_six_signature(A+C, B+D) == [2]
assert degree_six_signature(A+D, B+C) == [1]
print("32 vertices: all multiplicities agree through 5 cuts; grade 6 differs.")
