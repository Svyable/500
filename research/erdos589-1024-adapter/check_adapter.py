#!/usr/bin/env python3
"""Exact controls: degree bound sharpness + nonlinear falsifier."""
from itertools import combinations
def deg(E,v): return sum(1 for e in E if v in e)
def linear(E): return all(len(e)==3 for e in E) and all(len(a&b)<=1 for a,b in combinations(E,2))
# Fano plane n=7: degree 3 each, 2*3=6=n-1 sharp
fano=[{0,1,3},{1,2,4},{2,3,5},{3,4,6},{4,5,0},{5,6,1},{6,0,2}]
assert linear(fano) and all(2*deg(fano,v)==6 for v in range(7))
# nonlinear falsifier
bad=[{0,1,2},{0,1,3},{0,2,3}]
assert not linear(bad) and 2*deg(bad,0)>3
# exhaustive n=6 linear systems from all triples subset check degree bound (sample all maximal-ish via brute subsets of 20 triples too big; check all single/pair/triple edge sets)
triples=[set(t) for t in combinations(range(6),3)]
for r in range(4):
    for E in combinations(triples,r):
        if linear(E):
            assert all(2*deg(E,v)<=5 for v in range(6))
print("PASS fano sharp, nonlinear falsifier, exhaustive <=3 edges n=6")

# On four points distinct triples always conflict. Ignoring the deletion
# of neighbors would add an impossible two-edge packing.
from fractions import Fraction

def partition(edges, x):
    return sum(x**r for r in range(len(edges) + 1)
               for H in combinations(edges, r) if linear(H))

edges = [set(t) for t in combinations(range(4), 3)]
x = Fraction(1, 12)
for r in range(4):
    for A in combinations(edges[1:], r):
        B = tuple(f for f in A if len(edges[0] & f) <= 1)
        old = partition(A, x)
        new = partition(A + (edges[0],), x)
        if new != old + x * partition(B, x) or new < (1 + x/3) * old:
            raise RuntimeError("packing recurrence or growth bound failed")
        if r and new == (1+x) * old:
            raise RuntimeError("omitting the conflict filter went undetected")
print("PASS exact four-point packing recurrence and conflict mutation")
