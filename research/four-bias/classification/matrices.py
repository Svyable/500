from itertools import combinations as C


import networkx as nx, pynauty as pn

U = range(8)
P = list(C(U, 2))
T = list(C(U, 3))
D = list(C(U, 4))


def canon(n, edges, colors=[]):
    adj = {i: [] for i in range(n)}
    for x, y in edges:
        adj[x].append(y)
    return pn.certificate(pn.Graph(n, adjacency_dict=adj, vertex_coloring=colors))


from math import factorial, comb


def verify_atlas():
    atlas = [g for g in nx.graph_atlas_g() if len(g) == 7]
    seen = set()
    mass = 0
    for g in atlas:
        adj = {i: list(g[i]) for i in range(7)}
        graph = pn.Graph(7, adjacency_dict=adj)
        cert = pn.certificate(graph)
        assert cert not in seen
        seen.add(cert)
        _, a, b, *_ = pn.autgrp(graph)
        mass += factorial(7) // int(a * 10**b)
    assert mass == 2**21


def simple():
    seen = set()
    for g in nx.graph_atlas_g():
        if len(g) != 7:
            continue
        for num in range(max(0, 9 - g.size()), min(7, 14 - g.size()) + 1):
            for e in C(range(7), num):
                a = list(g.edges()) + [(i, 7) for i in e]
                key = canon(8, a)
                if key in seen:
                    continue
                seen.add(key)
                yield [p for p in P if p not in a]


def gen(kinds):
    for a in simple():
        for k in kinds:
            u = len(a) + k - 18
            if k == 3 and (u != 0 or any(all(p not in a for p in C(t, 2)) for t in T)):
                continue
            if u not in [-2, -1, 0, 1]:
                continue
            if u in [-2, 1] and k >= 1:
                continue
            seen = set()
            for doubles in C(a, k):
                m = [(p in a) + (p in doubles) for p in P]
                deg = [sum(x for x, p in zip(m, P) if i in p) for i in U]
                if k == 3 and (min(deg) < 4 or max(deg) > 5):
                    continue
                if min(deg) < 2 or max(deg) > 7:
                    continue
                if sum(d not in range(3, 7) for d in deg) > 2:
                    continue
                if k:
                    key = canon(
                        8 + k,
                        a + [(x, 8 + i) for i, t in enumerate(doubles) for x in t],
                        [set(U), set(range(8, 8 + k))],
                    )
                    if key in seen:
                        continue
                    seen.add(key)
                print("".join(map(str, m)))


verify_atlas()
gen(range(3))
gen([3])
