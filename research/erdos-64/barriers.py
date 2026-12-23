"""Check the two limits of fixed-terminal prefix reordering by exhaustive DFS."""


def barrier(n, chords, bipartite):
    adj = [set() for _ in range(n)]
    for i, j in [(i, i + 1) for i in range(n - 1)] + chords:
        adj[i].add(j)
        adj[j].add(i)
        if bipartite:
            assert (i - j) % 2
    lengths = set()
    starts = set()

    def walk(path):
        x = path[-1]
        if len(path) == n and x == n - 1:
            starts.add(path[0])
        if len(path) >= 3 and path[0] in adj[x]:
            lengths.add(len(path))
        for y in adj[x]:
            if y not in path:
                walk(path + [y])

    for v in range(n):
        walk([v])
    assert starts and all(len(adj[x]) == 3 for x in starts)
    assert all(k & (k - 1) for k in lengths)
    assert min(map(len, adj)) == 2
    print(n, "possible starts", sorted(starts), "cycle lengths", sorted(lengths))


barrier(14, [(0, 5), (0, 12), (3, 11), (4, 13)], False)
barrier(26, [(0, 17), (0, 9), (1, 24), (8, 25), (16, 25)], True)
