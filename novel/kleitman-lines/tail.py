"""Exact polynomial and finite arithmetic in the written proof."""
from math import comb as C

def positive(x):
    if x<=0: raise ValueError(x)

def B(n):return C(n,3)

def gaps(s,l):
    n=4*s-l
    # EMC branch, no pair, short witness, no-witness EMC branch
    loss=B(n-s+1)-B(n-l+1)
    yield B(n)-B(n-s+1)-B(3*s-1)
    yield B(n-3*l-1)+loss
    if l<=3:
        yield B(n-3*l+3)+loss-C(n+1,2)
    else:
        yield B(n-9)+loss-n
        yield B(n-5)+loss-C(n+1,2)
    yield B(n)-B(n-l+1)-B(3*l-1)

for l,start,end in [(2,9,9),(3,9,12),(4,10,15)]:
    for s in range(start,end):
        n=4*s-l
        a=list(gaps(s,l))
        gap=a.pop(1)
        for x in a: positive(x)
        h=12 if s==14 else 9
        t=l+h//3-1
        weak=B(n-3*l-1)+B(n)-B(n-l+1)-max(B(3*t+2),B(n)-B(n-t))
        positive(weak)
        r=s-l
        m=n-3*l-h
        u,v=divmod(h,r)
        positive(u)
        extra=min(C(h,j)*C(m,4-j)//w for j,w in [(u,r-v),(u+1,v)] if w)
        positive(gap+extra)
        print("transition",l,s,weak,gap+extra)
    # Newton basis coefficients for degree at most three
    for col in zip(*(gaps(s,l) for s in range(end,end+4))):
        ds=[]
        while col:
            ds.append(col[0])
            if len(ds)==1 or col[0]!=0: positive(col[0])
            col=[b-a for a,b in zip(col,col[1:])]
        print("tail",l,end,ds)
