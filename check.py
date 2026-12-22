"""Replay ordinary component partitions directly from edges, without determinant identities."""
from collections import Counter
from functools import cache

L = ()
P = (L,)
seeds = {
    2: ((L,L), (P,)),
    3: ((L,L,(P,)), (P,(L,L))),
    4: (((L,L,L,L),(P,P)), ((L,L,P),(L,L,P)))
}

@cache
def size(t):
    return 1 + sum(map(size,t))

def cross(k):
    a,b = rooted(k//2)
    c,d = rooted(k-k//2)
    return ((a+c,b+d), (a+d,b+c))

@cache
def rooted(k):
    return seeds[k] if k in seeds else cross(k)

def ordinary(k):
    return tuple(left+(right,) for left,right in cross(k))

@cache
def deck(t,limit):
    # root component size, sorted sizes of detached components
    out = Counter({(1,()):1})
    for child in t:
        nxt = Counter()
        for (i,a),u in out.items():
            for (j,b),v in deck(child,limit-len(a)).items():
                nxt[i+j,tuple(sorted(a+b))] += u*v
                if len(a)+len(b)<limit:
                    nxt[i,tuple(sorted(a+b+(j,)))] += u*v
        out = nxt
    return out

def close(t,limit):
    out = Counter()
    for (i,a),u in deck(t,limit).items():
        out[tuple(sorted(a+(i,)))] += u
    return out

@cache
def marker(k):
    if k<=4:
        return {2:(1,),3:(1,3),4:(1,1,3)}[k]
    return closed_product(k)

def closed_product(k):
    i,j = k//2,k-k//2
    a,b = marker(i),marker(j)
    h = size(rooted(i)[0])+size(rooted(j)[0])-1
    return tuple(sorted(a+b+(h-sum(a)-sum(b),)))

def witness(m):
    k = m+2
    n = size(ordinary(k)[0])
    return n,closed_product(k)+(n//2,)

def replay(m,extra=0):
    from math import comb
    a,b = ordinary(m+2)
    n,p = witness(m)
    if extra:
        a,b = cross(m+2)
        for _ in range(extra-1):
            a,b = (a,), (b,)
        n += extra
        p = p[:-1]+(p[-1]+extra,)
    assert n==size(a)==size(b)
    x,y = close(a,m+1),close(b,m+1)
    for counts in (x,y):
        assert all(sum(q)==n for q in counts)
        totals = Counter()
        for q,c in counts.items():
            totals[len(q)-1] += c
        assert all(totals[i]==comb(n-1,i) for i in range(m+2))
    assert all(x[q]==y[q] for q in x.keys()|y.keys() if len(q)<=m+1)
    assert len(p)==m+2 and x[p]-y[p]==1
    print(m,n,p,x[p],y[p],flush=True)

if __name__=='__main__':
    for k,(a,b) in seeds.items():
        assert deck(a,k-2)==deck(b,k-2)
        delta = deck(a,k-1).copy()
        delta.subtract(deck(b,k-1))
        lead = max((q for q in delta if delta[q]),key=lambda q:(q[0],q[1][::-1]))
        assert lead[1]==marker(k) and delta[lead]==1
    for m in range(2,9):
        replay(m)
        deck.cache_clear()

    for extra in (1,2,5):
        for m in range(2,7):
            replay(m,extra)
            deck.cache_clear()
    orders = [0,0,3,6,11]
    for k in range(5,4099):
        orders.append(2*(orders[k//2]+orders[(k+1)//2])-1)
        m = k-2
        n = orders[k]-1
        d = 1 << (k.bit_length()-2)
        triple = 9*k*d-10*d*d if k<=3*d else 15*k*d-28*d*d
        assert 3*n+2==triple and 40*triple<=81*k*k
        conjecture = (9 if m%2 else 6)*2**(m//2)-2
        assert (n<conjecture)==(m>=5)
