import random
from itertools import product

rng=random.Random(771)
checks=0
for _ in range(10000):
    n=rng.randint(2,7)
    edges=[(rng.randrange(n),rng.randrange(n),rng.randrange(8)) for _ in range(rng.randrange(1,30))]
    x=[rng.randint(-10,10) for _ in range(n)]
    kappa=min(sum(w for a,b,w in edges if ((mask>>a)^(mask>>b))&1) for mask in range(1,(1<<n)-1))
    y=sorted(x)
    E=sum(w*(x[a]-x[b])**2 for a,b,w in edges)
    assert E>=kappa*sum((u-v)**2 for u,v in zip(y,y[1:]))
    if E<kappa*sum((u-v)**2 for u,v in zip(y,y[1:])): raise RuntimeError((n,edges,x))
    checks+=1
for n,k in product(range(2,12),range(1,9)):
    edges=[(i,i+1,k) for i in range(n-1)]
    cap=lambda mask:sum(w for a,b,w in edges if ((mask>>a)^(mask>>b))&1)
    if min(cap(mask) for mask in range(1,(1<<n)-1))!=k or cap(1)!=k: raise RuntimeError((n,k))
    checks+=1
print(checks,"exact cut controls")
