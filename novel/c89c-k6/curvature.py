"""Exact bounds on the quadratic part and higher orders. See TwoLabels.md."""
from fractions import Fraction as F
from math import comb
import sys


def check(test, name):
    if not test:
        raise ValueError(name)


rows = {}
for line in sys.stdin:
    color, degree, *vals = map(int, line.split())
    key = color, degree
    check(key not in rows and len(vals) == 12, "coverage")
    rows[key] = vals
check(set(rows) == {(c, k) for c in range(2) for k in range(2, 10)}, "incomplete")
lo, hi = F(43,100), F(44,100)
floor = [0]*3
for (c, k), vals in rows.items():
    check(all(vals[i] == 0 for i in (3,4,5,9,10,11)), "off-diagonal")
    low, high = (lo,hi) if c else (1-hi,1-lo)
    for i in range(3):
        diag, cross = vals[i], vals[i+6]
        # The ordered different-direction average lies between -V/3 and V.
        z = diag + min(-F(cross,3),cross)
        floor[i] += z*(low if z >= 0 else high)**(k-2)
floor = [F(z, scale) for z,scale in zip(floor,(168,84,84))]
# Constant Walsh mode. Drop convex powers of the direction sum
# and use the different-direction lower bound for the red quartic.
floor.append(4*(14537195520-1692794880-3*hi*151388160)-2*165150720*hi**2)
blue = [0,0,58148782080,4411883520,1462763520,65667072,86507520,0,1966080,1310720]
red = [0,0,73822371840,11725701120,165150720]+[0]*5
tail = sum((blue[k]+red[k])*(1-lo)**(k-2)*sum(comb(k,i) for i in range(3,k+1))
           for k in range(3,10))
print("Quadratic lower bounds", *floor)
print("Higher order cost", tail)
check(min(floor)-tail >= 5_000_000_000, "insufficient curvature")
