"""Build and replay a compressed one-exchange history. Only changed edges need storage."""
from fractions import Fraction
from itertools import count, islice
from math import isqrt, lcm


def primes():
    for p in count(5, 2):
        if all(p % j for j in range(3, isqrt(p) + 1, 2)):
            yield p


def construct(parents):
    """Parent of vertex i+1 is parents[i]. Return ranks, star size in edges and moves."""
    n = len(parents)
    children = [[] for _ in range(n + 1)]
    for v, u in enumerate(parents, 1):
        assert 0 <= u < v
        children[u].append(v)

    splits = sum(len(row) // 2 for row in children[1:])
    ps = primes()
    choices = iter(list(islice(ps, splits)))
    ranks = [Fraction(0)] * (n + 1)
    for v in children[0]:
        ranks[v] = Fraction(next(ps))
    moves = []
    for u in range(1, n + 1):
        a = ranks[u]
        row = children[u]
        if len(row) % 2:
            ranks[row[-1]] = a / 2
            moves.append((a / 2, a))
        for i in range(0, len(row) - 1, 2):
            p = next(choices)
            k, z = p // 2, a / p
            x, y = k * z, (k + 1) * z
            ranks[row[i]], ranks[row[i + 1]] = x, y
            moves.extend((z, j * z) for j in range(2, k + 2))
            moves.extend([(x, a), (y, a)])
            moves.extend((Fraction(0), j * z) for j in range(k - 1, 0, -1))
    scale = lcm(*(x.denominator for x in ranks))
    def integer(r):
        assert (r * scale).denominator == 1
        return int(r * scale)
    labels = list(map(integer, ranks))
    return labels, max(labels), [(integer(x), integer(y)) for x, y in moves]


def replay(parents, history):
    ranks, m, moves = history
    assert len(ranks) == len(parents) + 1 and ranks[0] == 0
    assert len(set(ranks)) == len(ranks) and min(ranks) == 0 and max(ranks) <= m
    # Every omitted length d stands for the spoke (0,d), including each new maximum.
    changed = {}
    for top, (a, b) in enumerate(moves, m + 1):
        assert 0 <= a < b <= top
        d = b - a
        assert changed.get(d, (0, d)) != (a, b)
        if a:
            changed[d] = (a, b)
        else:
            del changed[d]
        # Omitted spokes contract to zero. Exactly the vertices indexed by
        # changed lengths remain distinct from the contracted root.
        rep = {i: i for i in changed}
        rep[0] = 0
        for v, w in changed.values():
            x, y = rep.get(v, rep[0]), rep.get(w, rep[0])
            assert x != y, "cycle after exchange"
            for j in rep:
                if rep[j] == x:
                    rep[j] = y
    expected = {}
    for i, parent in enumerate(parents, 1):
        x, y = sorted((ranks[parent], ranks[i]))
        if x:
            assert y - x not in expected
            expected[y - x] = (x, y)
    assert changed == expected and set(changed) == {
        ranks[i] for i, u in enumerate(parents, 1) if u
    }
    return m + len(moves) - len(parents)


if __name__ == "__main__":
    from itertools import product
    assert __debug__, "run without -O"
    total = 0
    for n in range(9):
        for tree in product(*(range(i) for i in range(1, n + 1))):
            assert replay(tree, construct(tree)) >= 0
            total += 1
    print(total, "parent arrays passed")
    sample = (0, 1, 1)
    ranks, m, moves = construct(sample)
    try:
        replay(sample, (ranks, m, moves[1:]))
    except AssertionError as e:
        if str(e) != "cycle after exchange":
            raise
        print("missing first move rejected by cycle check")
    else:
        raise AssertionError("missed broken history")
