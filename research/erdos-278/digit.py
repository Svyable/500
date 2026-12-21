"""Exact digit recursion with weighted rows and unlabelled partitions.
Run directly for differential checks against residue enumeration.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import lcm


def factors(L):
    p = 2
    while L > 1:
        if p * p > L:
            p = L
        while L % p == 0:
            yield p
            L //= p
        p += 1


def partitions(items, p, blocks=()):
    if not items:
        yield blocks
        return
    i, rest = items[0], items[1:]
    for j, block in enumerate(blocks):
        yield from partitions(rest, p, blocks[:j] + (block | {i},) + blocks[j+1:])
    if len(blocks) < p:
        yield from partitions(rest, p, blocks + (frozenset([i]),))


def choices(rows, active, p):
    live = {pair for row, _ in rows for pair in combinations(sorted(row & active), 2)}
    if not live or len(active) <= p:
        return {frozenset(): tuple(frozenset([i]) for i in sorted(active))}
    keep = {}
    for blocks in partitions(sorted(active), p):
        edges = frozenset(pair for block in blocks
                          for pair in combinations(sorted(block), 2) if pair in live)
        if not edges:
            return {edges: blocks}
        if any(old <= edges for old in keep):
            continue
        keep = {old: rep for old, rep in keep.items() if not edges < old}
        keep[edges] = blocks
    return keep


def maximum(moduli, order=None):
    L = lcm(*moduli)
    ps = tuple(factors(L))
    if order is not None:
        assert sorted(order) == list(ps)
        ps = tuple(order)

    @cache
    def visit(k, rows):
        if k == len(ps):
            return sum(weight for row, weight in rows if row)
        p = ps[k]
        power = p ** (ps[:k+1].count(p))
        active = {i for i, m in enumerate(moduli) if m % power == 0}
        values = []
        for blocks in choices(rows, active, p).values():
            counts = Counter()
            for row, weight in rows:
                common = row - active
                for block in blocks:
                    counts[common | (row & block)] += weight
                counts[common] += weight * (p - len(blocks))
            child = tuple(sorted(((s, w) for s, w in counts.items() if s and w),
                                 key=lambda item: sorted(item[0])))
            values.append(visit(k+1, child))
        return max(values)

    return visit(0, ((frozenset(range(len(moduli))), 1),)), L


def brute(moduli):
    L = lcm(*moduli)
    masks = [[sum(1 << x for x in range(r, L, m)) for r in range(m)] for m in moduli]
    def merge(t):
        v = 0
        for u in t:
            v |= u
        return v.bit_count()
    return max(merge(t) for t in product(*masks)), L


if __name__ == "__main__":
    cases = [A for r in range(5) for A in combinations(range(1, 13), r)]
    cases.extend([(2, 2), (3, 3, 3), (4, 4, 6), (6, 10, 15, 30), (3, 6, 15, 21)])
    for A in cases:
        want = brute(A)
        assert maximum(A) == want, A
        assert maximum(A, tuple(reversed(tuple(factors(want[1]))))) == want, A
    print(len(cases), "families matched direct search in both prime orders")
    for A in [(2, 6, 10), (2, 4, 6, 12), (6, 10, 15, 30), (3, 6, 15, 21)]:
        print(A, maximum(A))
