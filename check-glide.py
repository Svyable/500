# Exact independent chain enumeration: no Lean proof code reused.
from itertools import product
import random

def require(ok,msg):
    if not ok: raise ValueError(msg)

def chains(w):
    n=len(w)
    out=[]
    for mask in range(1<<n):
        v=[w[i] for i in range(n) if (mask>>i)&1]
        if all(a<=b for a,b in zip(v,v[1:])) or all(a>=b for a,b in zip(v,v[1:])):
            out.append((mask,len(v),sum(v)))
    return out

def shift(w,d): return tuple(v+d for v in w)
def glide(w,d): return shift(w[::-1],d)
def cap(w): return max(v for _,_,v in chains(w))
def feasible(w,k,S,d): return min(shift(w,d))>=0 and cap(shift(w,d))<=S+k*d

def check(w,k):
    data=chains(w)
    C=max(v for _,_,v in data)
    checks=0
    for d in range(-3,5):
        x=shift(w,d)
        g=glide(w,d)
        a=chains(x)
        require(a==[(s,m,v+m*d) for s,m,v in data],"chain translation")
        require(cap(g)==cap(x),"reverse cap")
        require(sum(g)==sum(w)+k*k*d,"mass")
        require(glide(g,-d)==w,"inverse")
        require((g==w)==(d==0 and w[::-1]==w),"stabilizer")
        for S in [C-1,C,C+2]:
            price=all((m-k)*d<=S-v for _,m,v in data)
            require((cap(x)<=S+k*d)==price,"cap iff")
            checks+=1
    # Test exact finite upper endpoint, not arbitrary cutoff.
    long=[(s,m,v) for s,m,v in data if m>k]
    if long:
        for S in [C,C+2]:
            end=min((S-v)//(m-k) for _,m,v in long)
            require(end>=0 and feasible(w,k,S,end),"upper feasible")
            require(not feasible(w,k,S,end+1),"upper terminal")
            require(any(S+k*end-(v+m*end)<m-k for _,m,v in long),"near-tight long")
            ds=[d for d in range(-min(w)-1,end+2) if feasible(w,k,S,d)]
            require(ds==list(range(min(ds),max(ds)+1)),"interval")
    return checks

count=sum(check(w,2) for w in product(range(5),repeat=4))
rng=random.Random(1026)
for _ in range(120):
    w=tuple(rng.randrange(8) for _ in range(9))
    count+=check(w,3)

# Actual integer failure at B=1,r=2 (N=6), not translation invariant.
w=(2,1,1,2);k=2;B=1;r=2;S=4
require(sum(w)==k*k*B+r and cap(w)==S,"real bad word")
require(sum(shift(w,1))==k*k*(B+1)+r and cap(shift(w,1))==7>S+k,"naive upward invariance")
# Nonnegative boundary is load-bearing independently of order.
require(min(shift((0,1,2,3),-1))<0,"boundary")
print("translation/reflection cap comparisons",count)
