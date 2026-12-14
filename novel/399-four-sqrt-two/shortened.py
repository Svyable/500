#!/usr/bin/env python3
"""Independent exact rational replay of the shortened signed-moment cutoff."""
from fractions import Fraction as F
from math import comb, isqrt
from itertools import combinations, product

def require(condition):
    if not condition:
        raise AssertionError("shortened-moment check failed")

def coefficients(n):
    # Different expression from Lean's recursive accumulator.
    A = -4 - 3*n + sum(F((k-4)*comb(n,k),3**k)
                      for k in range(4,n//3+2))
    B = 8*2**n + 4 + 3*n
    B += sum((k-4)*comb(n,k)*(2*F(3,2)**(n-k)-1) for k in (2,3))
    B -= sum((k-4)*comb(n,k) for k in range(4,n//3+2))
    return A,B

guards=0
for n in range(23,39):
    lo = isqrt((32*9**n-1)//(n*4**n))+1
    a,b=coefficients(n)
    q=a*lo**2+b*lo-8*3**n
    require(n*(lo-1)**2*4**n < 32*9**n <= n*lo**2*4**n)
    require(a>=0 and 2*a*lo+b>=0 and q>0)
    guards+=1
# At 22, the same scalar certificate really does fail: no threshold claim.
n=22
lo=isqrt((32*9**n-1)//(n*4**n))+1
a,b=coefficients(n)
require(a*lo**2+b*lo-8*3**n < 0)

# Exhaustive mask/fiber checks on all 512 subsets of the length-two space,
# independent of the collision-sum proof. Also test every size-two fiber.
words=list(product(range(3),repeat=2))
codes=checks=0
for bits in range(1<<len(words)):
    C=[w for i,w in enumerate(words) if (bits>>i)&1]
    if not all(any(len({x[i],y[i],z[i]})==3 for i in range(2))
               for x,y,z in combinations(C,3)):
        continue
    codes+=1
    for k in range(3):
        for I in combinations(range(2),k):
            cap=2*F(3,2)**(2-k)
            coll=sum(x!=y and all(x[i]==y[i] for i in I) for x in C for y in C)
            require(coll <= len(C)*(cap-1))
            for x in words:
                fiber=[y for y in C if all(x[i]==y[i] for i in I)]
                masks=[q for q in words if all(q[i]!=x[i] for i in I)]
                require(len(masks)==2**k*3**(2-k))
                require(len(fiber)*4<=2*len(masks))
                checks+=1
print(f"Shortened-moment replay: {guards} exact thresholds, n=22 boundary, "
      f"{codes} trifferent codes, {checks} fiber/mask checks")
