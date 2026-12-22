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


import sys

data = {}
for f in sys.argv[1:]:
    for line in open(f):
        g, q, l = line.split()
        edges = [p for p, v in zip(P, g) if v == "0"]
        colored = [
            [i for i, (a, c) in enumerate(zip(items, s)) if c == x]
            for items, s, x in [
                (P, g, "2"),
                (T, q, "0"),
                (T, q, "2"),
                (T, q, "3"),
                (T, q, "4"),
                (T, q, "5"),
            ]
        ]
        cls = [set(U)]
        n = 8
        for j, subset in enumerate(colored):
            cls.append(set(range(n, n + len(subset))))
            for i in subset:
                edges.extend((x, n) for x in (P if j == 0 else T)[i])
                n += 1
        cert = (tuple(map(len, cls)), canon(n, edges, [c for c in cls if c]))
        data[cert] = line
for line in data.values():
    print(line, end="")
