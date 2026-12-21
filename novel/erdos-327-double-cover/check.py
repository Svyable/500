"""Verify matching changes independently. Input: python3 check.py prime_limit k < paths"""
from functools import lru_cache
from fractions import Fraction
from math import isqrt, prod
import sys
if not __debug__: raise SystemExit("assertions required")
P,k=map(int,sys.argv[1:3])
assert P>=2 and k>0
primes=[p for p in range(2,P+1) if all(p%i for i in range(2,isqrt(p)+1))]
density=prod(Fraction(p-1,p) for p in primes)
@lru_cache(None)
def smooth(x):
    assert x>0
    for p in primes:
        while x%p==0: x//=p
    return x==1
L,R={},{}
last=total=rows=0
unit=10**14
for line in sys.stdin:
    b,side,*path=map(int,line.split())
    assert b>=last and side in (0,1) and path and len(path)%2==0
    left,right=(L,R) if side==0 else (R,L)
    old=len(L)
    for x,y in zip(path[::2],path[1::2]):
        assert 0<x<=b and 0<y<=b and x!=y and smooth(x) and smooth(y)
        assert k*x*y%(x+y)==0 and y not in right
        if x in left:
            assert right.pop(left[x])==x
        left[x]=y
        right[y]=x
    assert len(L)==len(R)==old+1
    total+=unit//b
    last=b
    rows+=1
assert rows > 0
bound=1-density*Fraction(total,2*unit)
print('p,k,rows,last,weight,upper,decimal',P,k,rows,last,total,bound,float(bound))
if len(sys.argv)==4:
    from tail_bound import saving
    X=int(sys.argv[3])
    assert last<=X
    final=bound-saving(P,X)
    print('with tail',final,'approx',float(final))
    targets={(149,1):(297275,469799847315388,738177),
             (97,2):(183040,434836736446245,737257)}
    if X==5000000 and (P,k) in targets:
        count,weight,numerator=targets[P,k]
        assert rows==count and total==weight and final<Fraction(numerator,10**6)
