"""Integer incidence certificates for a shift with at most 228 failures.

The proof using these finite sums is in FRONTIER.md.  This is a separate
computational extension of the Lean result through 97.
"""
from itertools import combinations
from math import prod
from pathlib import Path

from check import require, sieve
from verify_frontier import reconstruct, validate, verify_columns

CENTER = 62990
BUDGET = 228


def columns(H, primes, center):
    result = {}
    for p in primes:
        cells = [[] for _ in range(p)]
        for h in H:
            cells[h % p].append(h)
        require(not cells[center % p], 'center class occupied')
        result[p] = cells
    return result


def quick(costs):
    # Choose any 25 exceptions from the 83 primes with minimum load >= 16.
    group = [p for p, c in costs.items() if c >= 16]
    require(len(group) == 83, 'first group')
    weights = sorted(2*(costs[p]+costs[q])-24*(1+65475//(p*q))
                     for p, q in combinations(group, 2))
    require(sum(weights[:300]) == 16178 > 24*3*224, 'pair bound')
    require(62*300-sum(max(0, 62-w) for w in weights) == 16178, 'pair threshold')
    return 16+len(group)-24


def local_minimum(cell, q, cells, minimum):
    # For a fixed p-class, all q-classes meeting it are enumerated.
    # A disjoint class contributes at least twice its minimum size.
    best = 2*minimum
    overlaps = {}
    for h in cell:
        v = h % q
        m = overlaps.get(v, 0)+1
        overlaps[v] = m
        price = 2*len(cells[v])-29*m
        if price < best:
            best = price
    return best


def conditioned(table, costs, center, expected):
    # Fix p and its actual failed class before minimizing over its partners.
    by_prime = []
    for p, cells in table.items():
        trials = []
        for u, cell in enumerate(cells):
            if u == center % p:
                continue
            partners = [local_minimum(cell, q, rows, costs[q])
                        for q, rows in table.items() if p != q]
            trials.append(2*29*len(cell)+sum(sorted(partners)[:29]))
        by_prime.append(min(trials))
    lower = sum(sorted(by_prime)[:30])
    print('Ordered pair bound', lower, 'required to exceed', 29*6*BUDGET)
    require(lower == expected > 29*6*BUDGET, 'conditioned bound')
    return 15+len(table)-29


def main():
    H = reconstruct([tuple(map(int, row.split())) for row in Path('sieve.txt').read_text().splitlines()])
    primes = sieve(130951)
    validate(H, primes)
    verify_columns(H, primes)
    require(all(h % 2 == 1 for h in H), 'parity')
    # With at most 228 misses, all 15 primes through 47 divide
    # x + center. Use only offsets above 97 to establish this first.
    small = [p for p in primes if p <= 47]
    require(len(small) == 15 and prod(small) > CENTER+599, 'initial lower bound')
    core = [h-3236 for h in H if 3237 <= h <= 130809]
    require(len(core) == 12173, 'inner size')
    for A, center, limit, expected, n, exponent in [
            (H, CENTER, 599, 39778, 80, 166),
            (core, CENTER-3236, 587, 39870, 78, 161)]:
        first = columns([h for h in A if h > 97], small, center)
        require(all(len(cell) > BUDGET for p, cells in first.items()
                    for u, cell in enumerate(cells) if u != center % p), 'initial phases')
        tail = [p for p in primes if 47 < p <= limit]
        table = columns(A, tail, center)
        costs = {p: min(len(c) for u, c in enumerate(cells) if u != center % p)
                 for p, cells in table.items()}
        require(min(costs.values()) > 0, 'more than one omitted residue')
        if center == CENTER:
            # The simpler proof uses the original budget of 224.
            a = quick({p: c for p, c in costs.items() if p > 53})
            require(a == 75 and prod(primes[:a])-center > 10**153, 'first cutoff')
        b = conditioned(table, costs, center, expected)
        require(b == n and prod(primes[:b])-center > 10**exponent, 'conditioned cutoff')
        print('Width', max(A), 'forced prime factors', b, 'shift exceeds 10^', exponent)


if __name__ == '__main__':
    main()
