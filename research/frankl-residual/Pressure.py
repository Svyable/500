"""Exhaustive weighted trace tests for the six-row family. Standard library only."""
from itertools import combinations, product
from collections import Counter
S = (0,9,13,6,14,15)
def project(x,I):
    return sum(((x>>i)&1)<<j for j,i in enumerate(I))
def materialize(I,r):
    k=len(I)
    w=Counter(project(x,I) for x in S)
    return [w[i]**r for i in range(2**k)]
def passes(I,r):
    k=len(I)
    w=materialize(I,r)
    return sum(v*4**(k-i.bit_count()) for i,v in enumerate(w))<=2**k*w[-1]
assert [passes((2,3),r) for r in range(1,5)]==[False,True,True,True]
assert materialize((0,2,3),1)==[1,0,1,0,0,1,1,2]
assert [passes((0,2,3),r) for r in range(1,6)]==[False,False,False,True,True]
# The theorem only needs the top word. Show why that relaxation costs a repetition.
# Six blocks. Take every word of Hamming weight below six, and also the top.
patterns={x for x in range(4096) if x.bit_count()<6 or x==4095}
assert 7 in patterns and 56 in patterns and (7|56) not in patterns
for r in (1,2):
    w=materialize((2,3),r)
    mass={x:1 for x in patterns}
    for x in patterns:
        for b in range(6):mass[x]*=w[(x>>(2*b))&3]
    counts=[sum(mass[x] for x in patterns if x>>i&1) for i in range(12)]
    print(r,sum(mass.values()),counts)
    if r==1:assert sum(mass.values())==4967 and counts==[2323]*12
    else:assert 2*min(counts)>sum(mass.values())
# Exhaust all top-containing two-block pair codes via the worst possible
# aggregate deficit. Including negative contributions can only decrease it.
for I,r in [((2,3),2),((0,2,3),4)]:
    k=len(I)
    w=materialize(I,r)
    for n in range(1,6):
        best=-k*n*w[-1]**n
        for p in product(range(len(w)),repeat=n):
            deficit=k*n-2*sum(t.bit_count() for t in p)
            if deficit>0:
                for t in p:deficit*=w[t]
                best+=deficit
        assert best<0
        print(I,n,best)

w=materialize((0,2,3),3)
assert sum(v*3**(2-(i>>1).bit_count()) for i,v in enumerate(w))==3*w[7]==24
w=materialize((0,2,3),2)
assert [w[i]+w[i+1] for i in range(0,8,2)]==[1,1,1,5]
coef=[1]
for _ in range(20):
    b=[0]*(len(coef)+2)
    for i,a in enumerate(coef):
        for j,v in enumerate([1,2,5]): b[i+j]+=a*v
    coef=b
n=sum(coef[:20])+coef[-1]
hits=sum(i*v for i,v in enumerate(coef[:20]))+40*coef[-1]
assert hits%40==0 and 2*hits<40*n
assert all((not (x&1) or x&8) and (not (x&2) or x&4) for x in S)
print('triple boundary',n,hits//40)
