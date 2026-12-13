"""Integer incidence certificates for a shift with at most 224 failures.

The proof using these finite sums is in FRONTIER.md.  This is a separate
computational extension of the Lean result through 97.
"""
from itertools import combinations
from math import prod
from pathlib import Path

from check import require, sieve
from verify_frontier import reconstruct, validate, verify_columns

CENTER = 62990
BUDGET = 224


def columns(H, primes):
    result = {}
    for p in primes:
        cells = [[] for _ in range(p)]
        for h in H:
            cells[h % p].append(h)
        require(not cells[CENTER % p], 'center class occupied')
        result[p] = cells
    return result


def quick(costs):
    # Choose any 25 exceptions from the 83 primes with minimum load >= 16.
    group = [p for p, c in costs.items() if c >= 16]
    require(len(group) == 83, 'first group')
    weights = sorted(2*(costs[p]+costs[q])-24*(1+65475//(p*q))
                     for p, q in combinations(group, 2))
    require(sum(weights[:300]) == 16178 > 24*3*BUDGET, 'pair bound')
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


def conditioned(table, costs):
    # Fix p and its actual failed class before minimizing over its partners.
    by_prime = []
    for p, cells in table.items():
        trials = []
        for u, cell in enumerate(cells):
            if u == CENTER % p:
                continue
            partners = [local_minimum(cell, q, rows, costs[q])
                        for q, rows in table.items() if p != q]
            trials.append(2*29*len(cell)+sum(sorted(partners)[:29]))
        by_prime.append(min(trials))
    lower = sum(sorted(by_prime)[:30])
    print('Ordered pair bound', lower, 'required to exceed', 29*6*BUDGET)
    require(lower == 39778 > 29*6*BUDGET, 'conditioned bound')
    return 16+len(table)-29


def main():
    H = reconstruct([tuple(map(int, row.split())) for row in Path('sieve.txt').read_text().splitlines()])
    primes = sieve(130951)
    validate(H, primes)
    verify_columns(H, primes)
    require(all(h % 2 == 1 for h in H), 'parity')
    small = [p for p in primes if p <= 53]
    tail = [p for p in primes if 53 < p <= 599]
    require(len(small) == 16 and len(tail) == 93, 'groups')
    table = columns(H, tail)
    costs = {p: min(len(c) for u, c in enumerate(cells) if u != CENTER % p)
             for p, cells in table.items()}
    require(min(costs.values()) > 0, 'more than one omitted residue')
    a = quick(costs)
    b = conditioned(table, costs)
    require(a == 75 and prod(primes[:a])-CENTER > 10**153, 'first cutoff')
    require(b == 80 and prod(primes[:b])-CENTER > 10**166, 'second cutoff')
    print('Verified finite sums for the two incidence bounds. Forced factors:', a, b)


if __name__ == '__main__':
    main()
