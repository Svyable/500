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

# On the ternary square, an injective scalar coordinate alone flattens
# all nine points. A second coordinate preserves exactly eight triples.
from itertools import product

square = list(product(range(3), repeat=2))
def aligned(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) == (c[0]-a[0])*(b[1]-a[1])

def lines(project):
    return {t for t in combinations(square, 3) if aligned(*map(project, t))}

good = lines(lambda p: (p[0]+3*p[1], p[1]))
flat = lines(lambda p: (p[0]+3*p[1], 0))
if good != lines(lambda p: p) or len(good) != 8 or len(flat) != 84:
    raise RuntimeError("projection control failed")
print("PASS ternary square, 8 genuine triples and 76 spurious after flattening")

# Three points on the same digit sphere. In base 2 the carry creates
# the forbidden ratio 2:1. The proof uses base H*k = 6 instead.
from itertools import permutations

unit = [(1,0,0), (0,1,0), (0,0,1)]
def ratio_hits(base):
    labels = [sum(a*base**i for i,a in enumerate(w)) for w in unit]
    return [(x,y,z,p,q) for x,y,z in permutations(labels)
            for p,q in [(1,1),(1,2),(2,1)] if p*x+q*z == (p+q)*y]

if (1,2,4,2,1) not in ratio_hits(2) or ratio_hits(6):
    raise RuntimeError("carry mutation failed")
print("PASS rational ratio control, base 2 creates 2*1+4=3*2, base 6 avoids it")

# The third label must be exactly the negative sum of the first two.
# The determinant checks incidence independently of the algebraic formula.
def cubic_area(a, b, c):
    return (b-a)*(c**3-a**3) - (c-a)*(b**3-a**3)

for m in range(1, 7):
    for H in (0, 1, 37, 10**9):
        B = 2*m*H + 1
        X = list(range(B, B+2*m)) + [-2*B-m-k for k in range(2*m)]
        triples = set()
        for i in range(m):
            for j in range(m):
                a, b, c = X[i], X[m+j], X[2*m+i+j]
                if cubic_area(a, b, c) or a-c <= H*(b-a):
                    raise RuntimeError("lost cubic incidence or strict gap")
                if not cubic_area(a, b, c-1):
                    raise RuntimeError("shifted third label passed")
                triples.add(frozenset((a, b, c)))
        if len(triples) != m*m:
            raise RuntimeError("duplicate triple")
        if any(cubic_area(a,b,c) == cubic_area(a,b,d) == 0
               for a,b,c,d in combinations(X, 4)):
            raise RuntimeError("four collinear cubic points")
print("PASS cubic count, strict gaps, four-point exclusion and shifted-label mutation")

# Four collinear points, sample all four, request all four. No free
# triples. A non-strict test would accept an impossible sample.
from math import comb
cost = comb(0, 0) + 0 * comb(1, 1)
budget = comb(4, 4) * (4+1-4)
if cost != budget:
    raise RuntimeError("sample boundary case no longer tests equality")
print("PASS equality counterexample to non-strict sampling criterion")

# Independently enumerate collinear four-sets in a grid of side 4
# in three dimensions. Encode with every choice of anchor and partner.
from itertools import product
from math import gcd

cube = list(product(range(4), repeat=3))
count4 = 0
for four in combinations(cube, 4):
    a, b, c, d = four
    delta = tuple(y-x for x,y in zip(a,b))
    j = next(i for i,v in enumerate(delta) if v)
    if any((w[i]-a[i])*delta[j] != (w[j]-a[j])*delta[i]
           for w in (c,d) for i in range(3)):
        continue
    count4 += 1
    for a, b in product(four, repeat=2):
        if a == b:
            continue
        diff = tuple(y-x for x,y in zip(a,b))
        u = tuple(z//gcd(*diff) for z in diff)
        j = max(range(3), key=lambda i: abs(u[i]))
        s = 1 << (abs(u[j]).bit_length()-1)
        for w in four:
            r = (w[j]-a[j])//u[j]
            if abs(r) > 4//s or tuple(x+r*y for x,y in zip(a,u)) != w:
                raise RuntimeError("direction code loses a point")
if count4 != 76:
    raise RuntimeError("wrong three-dimensional cube count")
print("PASS 76 collinear four-sets, all anchors and ordered partners")

# Exhaust every direction on small finite-field surfaces. The same test
# must detect full lines as soon as the coefficient becomes a square.
for p, d in [(3, 2), (5, 2), (7, 3)]:
    def level(point, coeff):
        x, y, z = point
        return (x*x - coeff*y*y - z) % p
    def hits(a, u, coeff):
        return sum(level(tuple(x + m*y for x,y in zip(a,u)), coeff) == level(a, coeff)
                   for m in range(p))
    for a in product(range(p), repeat=3):
        for u in product(range(p), repeat=3):
            if any(u) and hits(a, u, d) > 2:
                raise RuntimeError("third parameter residue survived")
    if hits((0,0,0), (1,1,0), 1) != p:
        raise RuntimeError("square-coefficient mutation undetected")
print("PASS all affine directions modulo 3, 5 and 7, square-coefficient mutation")
