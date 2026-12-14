"""Exact exclusion of strict improvements retaining six Goldberg sites."""
from itertools import combinations, product
from math import gcd
from functools import lru_cache
P=[(2,0),(4,0),(0,2),(6,2),(2,4),(4,4),(0,6),(6,6),(3,7),(1,9),(5,9)]
P=[(x,y,1) for x,y in P]
def cut(Q,a,b,c):
    out=[]
    for (x,y,z),(u,v,w) in zip(Q,Q[1:]+Q[:1]):
        d=a*x+b*y+c*z
        e=a*u+b*v+c*w
        if d>=0: out.append((x,y,z))
        if d*e<0:
            A,B,C=d*u-e*x,d*v-e*y,d*w-e*z
            g=gcd(A,B,C)*(1 if C>0 else -1)
            out.append((A//g,B//g,C//g))
    return tuple(out)
def big(p,q,r):
    x,y,z=p
    a,b,c=q
    u,v,w=r
    return abs(x*(b*w-c*v)+y*(c*u-a*w)+z*(a*v-b*u))>4*z*c*w
@lru_cache(200000)
def fits(A,B,C):
    return any(big(a,b,c) for a,b,c in product(A,B,C))
def split(A):
    # Floating point chooses an axis only. Both children use exact cuts.
    def bounds(i):
        return min(A,key=lambda p:p[i]/p[2]),max(A,key=lambda p:p[i]/p[2])
    i=max(range(2),key=lambda j:max(p[j]/p[2] for p in A)-min(p[j]/p[2] for p in A))
    l,h=bounds(i)
    n=l[i]*h[2]+h[i]*l[2]
    d=2*l[2]*h[2]
    return [cut(A,s*d*(1-i),s*d*i,-s*n) for s in (1,-1)]
def test(F):
    Q=[((0,0,1),(6,0,1),(6,9,1),(0,9,1))]
    for (x,y,_),(u,v,_) in combinations(F,2):
        Q=[cut(A,s*(y-v),s*(u-x),s*(x*v-y*u)-4) for A in Q for s in (1,-1)
           if any(s*((y-v)*a+(u-x)*b+(x*v-y*u)*c)>4*c for a,b,c in A)]
    fixed=[(p,) for p in F]
    count=0
    def rec(S,depth):
        nonlocal count
        count+=1
        if depth>=10 and all(any(all(abs(a-x*c)*20<=c and abs(b-y*c)*10<=c for a,b,c in A) for A in S+fixed) for x,y,_ in P):return
        if depth>80 or count>100000: raise RuntimeError((F,depth,count))
        i=max(range(len(S)),key=lambda j:max(max(p[k]/p[2] for p in S[j])-min(p[k]/p[2] for p in S[j]) for k in range(2)))
        B=S[:i]+S[i+1:]
        for A in split(S[i]):
            if all(fits(A,b,c) for b,c in combinations(B+fixed,2)):
                rec(B+[A],depth+1)
    def go(S,C):
        if len(S)==11-len(F):return rec(S,0)
        for i,A in enumerate(C):
            go(S+[A],[B for B in C[i:] if all(fits(A,B,X) for X in fixed+S)])
    go([],Q)
    return count
if __name__=='__main__':
    import sys
    k=int(sys.argv[1]) if len(sys.argv)>1 else 6
    rows=[test(F) for F in combinations(P,k) if all(big(*t) for t in combinations(F,3))]
    print(k,len(rows),sum(rows),max(rows))
