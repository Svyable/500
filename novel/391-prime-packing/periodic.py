#!/usr/bin/env python3
"""Exact cyclic hitting densities. Standard library only, independent of Lean.

Bit 0 is the oldest site. Edge cost is the departing bit. A potential
certifies the lower bound on every cycle. A periodic word attains it.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd
import sys


def graph(shape):
    w = max(shape)
    mask = sum(1 << a for a in set(shape))
    for x in range(1 << w):
        for bit in (0, 1):
            y = x | (bit << w)
            if y & mask:
                yield x, y >> 1, x & 1


def check(shape, density, word, potential):
    def require(condition):
        if not condition:
            raise ValueError((shape, density, word))
    require(0 < len(word) <= 1 << max(shape))
    require(set(word) <= set("01"))
    require(density == Fraction(word.count("1"), len(word)))
    for i in range(len(word)):
        require(any(word[(i+a) % len(word)] == "1" for a in shape))
    p, q = density.numerator, density.denominator
    require(len(potential) == 1 << max(shape))
    for x, y, bit in graph(shape):
        require(potential[y] <= potential[x] + q*bit - p)


def solve(shape):
    edges = list(graph(shape))
    n = 1 << max(shape)
    word = "1"
    rate = Fraction(1)
    while True:
        p, q = rate.numerator, rate.denominator
        dist = [0]*n
        parent = [-1]*n
        while True:
            changed = False
            for x, y, bit in edges:
                candidate = dist[x] + q*bit - p
                if candidate < dist[y]:
                    changed = True
                    dist[y], parent[y] = candidate, x
            if not changed:
                check(shape, rate, word, dist)
                return rate, word, dist
            # Strict relaxation gives a negative cycle whenever parents loop.
            seen = [-1]*n
            best = rate
            for start in range(n):
                x = start
                while x >= 0 and seen[x] == -1:
                    seen[x] = start
                    x = parent[x]
                if x < 0 or seen[x] != start:
                    continue
                bits = [str(x & 1)]
                y = parent[x]
                while y != x:
                    bits.append(str(y & 1))
                    y = parent[y]
                value = Fraction(bits.count("1"), len(bits))
                if value < best:
                    best, word = value, "".join(reversed(bits))
            if best < rate:
                rate = best
                break


def exhaustive(shape):
    for m in range(1, (1 << max(shape)) + 1):
        for t in product((0, 1), repeat=m):
            if all(any(t[(i+a) % m] for a in shape) for i in range(m)):
                yield Fraction(sum(t), m)


def table(limit):
    print("a,b,c,threshold,period,deletion_word")
    for c in range(3, limit+1):
        for a, b in combinations(range(1, c), 2):
            if gcd(a, b, c) != 1 or (a, b) > (c-b, c-a):
                continue
            shape = (0, a, b, c)
            rate, word, _ = solve(shape)
            if c <= 4 and rate != min(exhaustive(shape)):
                raise ValueError(shape)
            print(a, b, c, rate, len(word), word, sep=",")


if __name__ == "__main__":
    if len(sys.argv) == 4:
        a, b, c = map(int, sys.argv[1:])
        if not 0 < a < b < c:
            raise ValueError("Require 0 < a < b < c")
        r, t, h = solve((0, a, b, c))
        print("strict cutoff", r, "periodic deletions", t)
        print("potential by state", *h)
    else:
        table(int(sys.argv[1]) if len(sys.argv) > 1 else 10)
