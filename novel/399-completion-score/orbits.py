"""Decompose the paired words into paths on special labels and isolated cycles."""
from collections import Counter
from math import factorial,prod
def orb(a,b,r,lo=0):
 if sum(a)==0:
    yield ()
    return
 i=next(i for i,x in enumerate(a) if x)
 for j,y in enumerate(b):
    if not y:continue
    aa=a[:];bb=b[:];aa[i]-=1;bb[j]-=1
    for l in range(r+1):
        x=(i,j,l)
        if lo and x<lo:continue
        for edges in orb(aa,bb,r-l,x):
            yield (x,)+edges
def parts(n,l=1):
 if n==0:yield ()
 for a in range(l,n+1):
    for t in parts(n-a,a):yield (a,)+t
def all_orb():
 for i,j in [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(2,3)]:
    k=max(i,j)+1;r=9-k;a=[4,3]+[1]*(k-2);b=[1]*k;b[i]=4;b[j]=3
    m=(1 if k==2 else 7 if k==3 else 42)*144*factorial(r)
    for e in orb(a,b,r):
        divisor=prod(factorial(x) for x in Counter(e).values())
        if m%divisor: raise ValueError("nonintegral path mass")
        y=m//divisor
        for c in parts(r-sum(l for i,j,l in e)):
            d=prod(c)*prod(factorial(x) for x in Counter(c).values())
            if y%d:raise ValueError("nonintegral cycle mass")
            yield k,e,c,y//d
def generate(out):
 for k,e,c,y in all_orb():
    edge=[]
    for i,j,l in e:
        chain=[i]+list(range(k,k+l))+[j];k+=l;edge.extend(zip(chain,chain[1:]))
    for d in c:
        chain=list(range(k,k+d))+[k];k+=d;edge.extend(zip(chain,chain[1:]))
    if len(edge)!=14 or k!=9: raise ValueError("edge count")
    for pos in range(2):
        if sorted(Counter(pair[pos] for pair in edge).values()) != [1]*7+[3,4]:
            raise ValueError("invalid multiplicities")
    out.write(str(y)+' '+''.join(str(i)+str(j) for i,j in edge)+'\n')

if __name__=="__main__":
    import sys
    generate(sys.stdout)
