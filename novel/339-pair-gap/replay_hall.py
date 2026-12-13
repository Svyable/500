"""Check the exact completion formula and search for failures of the rank step."""

from functools import cache
from itertools import combinations
from math import comb


def check(condition):
    if not condition:
        raise ArithmeticError("failed Hall or shadow check")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def layer(n, j):
    return [sum(1 << i for i in u) for u in combinations(range(n), j)]


def defect(graph):
    """Return matching deficiency and a Hall witness, using augmenting paths."""
    mate = {}

    def augment(u, seen):
        for v in graph[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in mate or augment(mate[v], seen):
                mate[v] = u
                return True
        return False

    for u in graph:
        augment(u, set())
    roots = graph.keys() - set(mate.values())
    left = set(roots)
    right = set()
    queue = list(roots)
    for u in queue:
        for v in graph[u]:
            check(v in mate)
            right.add(v)
            if mate[v] not in left:
                left.add(mate[v])
                queue.append(mate[v])
    check(len(mate) == len(set(mate.values())))
    check(all(v in graph[u] for v, u in mate.items()))
    check(len(left) - len(right) == len(roots))
    return len(roots), left, right


def inspect(n, r, tail):
    full = (1 << n) - 1
    blocked = {full ^ (a | b) for a, b in combinations(tail, 2) if not a & b}
    shadow = {u ^ i for u in blocked for i in bits(u)}
    cores = set(layer(n, r - 1))
    free = cores - blocked
    closed = all(u | i in tail for u in free for i in bits(full ^ u))
    return blocked, shadow, free, closed


def check_completion(n, r, tail):
    blocked, shadow, free, closed = inspect(n, r, tail)
    graph = {u: [v for v in free if not v & u and
                 any(not e & (v | u) for e in tail)] for u in free}
    d, left, excluded = defect(graph)
    if closed:
        check(d == len(free))
    x, y = 1 << n, 2 << n
    doubles = set(layer(n, r - 2)) - shadow
    family = (tail | {u | x for u in left} | {u | y for u in free - excluded}
              | {u | x | y for u in doubles})
    base = len(tail) + len(free) + len(doubles)
    target = comb(n + 2, r) - comb(n, r)
    check(len(family) == base + d <= target)
    # An r+1 point complement of two disjoint edges has r+1 candidate third edges.
    full = (1 << (n + 2)) - 1
    for a, b in combinations(family, 2):
        if not a & b:
            rest = full ^ (a | b)
            check(all(rest ^ i not in family for i in bits(rest)))
    return len(tail), len(blocked), len(shadow), len(free), target - base, d, len(family)


def small(r, shifted):
    n = 3 * r - 1
    edges = sorted(layer(n, r))
    pred = {a: [(a ^ i) | (i >> 1) for i in bits(a) if i > 1 and not a & (i >> 1)]
            for a in edges}
    count = closed_count = ties = 0
    peak = -10**9

    def visit(j, tail):
        nonlocal count, closed_count, ties, peak
        if j < len(edges):
            e = edges[j]
            visit(j + 1, tail)
            if not shifted or all(f in tail for f in pred[e]):
                tail.add(e)
                visit(j + 1, tail)
                tail.remove(e)
            return
        count += 1
        blocked, shadow, _, closed = inspect(n, r, tail)
        if r == 2:
            check_completion(n, r, tail)
        if closed:
            closed_count += 1
            value = len(tail) - 2 * len(blocked)
            peak = max(peak, value)
            check(value <= len(shadow))
            ties += value == len(shadow)

    visit(0, set())
    check(peak == comb(n - 2, r - 2))
    print("Rank, shifted, tails, closed, equality, peak", r, shifted, count, closed_count, ties, peak)
    return count, closed_count, ties


def thresholds(limit):
    # Every A = {e : |e intersect [p]| >= t} with p >= 3t-1 is closed.
    # A core is blocked precisely when it leaves at least 2t prefix points.
    c = cache(comb)
    count = 0
    for r in range(2, limit + 1):
        n = 3 * r - 1
        for t in range(1, r + 1):
            for p in range(3 * t - 1, n + 1):
                a = c(n, r) - sum(c(p, h) * c(n - p, r - h) for h in range(t))
                z = sum(c(p, h) * c(n - p, r - 1 - h)
                        for h in range(min(r, p - 2 * t + 1)))
                check(a - 2 * z <= c(n - 2, r - 2))
                check((a - 2 * z == c(n - 2, r - 2)) == (p == 2 and t == 1))
                count += 1
    print("Closed threshold parameter triples, maximum rank", count, limit)


if __name__ == "__main__":
    check(small(2, False) == (1024, 263, 10))
    check(small(3, True) == (2431, 496, 1))
    for p, expected in [(6, (115, 10, 10, 155, 70, 35, 350)),
                        (7, (175, 46, 34, 119, 70, 35, 350)),
                        (8, (238, 109, 55, 56, 91, 56, 350))]:
        tail = {e for e in layer(11, 4) if (e & ((1 << p) - 1)).bit_count() >= 3}
        result = check_completion(11, 4, tail)
        print("Remaining prefix, A Z shadow U allowance deficiency optimum", p, result)
        check(result == expected)
    thresholds(100)
