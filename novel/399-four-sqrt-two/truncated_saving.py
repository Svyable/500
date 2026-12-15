#!/usr/bin/env python3
"""Independent exact check of the adaptive saving certificate."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

def require(b):
    if not b:
        raise AssertionError("adaptive saving replay failure")

def coefficient(n):
    return F(101,10) if n < 20 else F(12) if n < 40 else F(16) if n < 70 else F(20)

def density(n,m):
    return m*F(2,3)**n

def target(n):
    lo,hi=0,2*3**n//2**n+1
    while hi-lo>1:
        m=(lo+hi)//2
        u=density(n,m)
        if n*u*u+coefficient(n)*u>=32:
            hi=m
        else:
            lo=m
    return hi

def params(n):
    for limit,d,e in [(5,F(5,2),2),(8,F(2),4),(10,F(3,2),8),
                      (12,F(1),16),(14,F(1,2),32)]:
        if n<=limit:
            return d,e
    return F(0),64

src=Path(__file__).with_name("TruncatedSaving.lean").read_text()
table=src.split("def badCard : ℕ → ℕ",1)[1].split("def smallD",1)[0]
rows={int(n):int(m) for n,m in re.findall(r"\|\s*(\d+)\s*=>\s*(\d+)",table)}
require(set(rows)==set(range(120)))
short=middle=0
for n,m in sorted(rows.items()):
    require(m==target(n))
    v=density(n,m-1)
    require(n*v*v+coefficient(n)*v<32)
    if n<20:
        u=density(n,m)
        if n<4:
            require(u>2)
        else:
            d,e=params(n)
            require(all((F(a,2)-4+d)*2**a>=-e for a in range(8)))
            require((8-d)*u>8+e*F(3,4)**n*u*u)
        short+=1
    else:
        K=n//3+1
        A=sum(F((k-4)*comb(n,k),3**k) for k in range(4,K+1))-76
        B=F(31,4)*2**n-sum((k-4)*comb(n,k) for k in range(4,K+1))
        require(A*m*m+B*m>8*3**n)
        middle+=1
require(all(4+3*a+a*(a-1)+a*(a-1)*(a-2)//6 <= 76+F(2**a,4)
            for a in range(121)))
require(F(5,14)*240*F(28,29)**120+2048*F(27,32)**120<=2)
require(F(3,8)*240*F(29,30)**120<=2)
require(102*F(5,9)**2+30*F(5,9)>32)
# A real code gives a ceiling on any constant uniform linear correction.
# This finite witness is independent of the upper-bound proof.
C=[(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2)]
require(len(set(C))==9)
require(all(any(len({x[i],y[i],z[i]})==3 for i in range(4))
            for x,y,z in combinations(C,3)))
u=density(4,9)
require(4*u*u+F(98,9)*u==32)
print(f"Adaptive saving replay: {short} small guards, {middle} truncated guards, "
      "121 pair-envelope controls, analytic tail checks; 84 triples in the nine-word ceiling example")
