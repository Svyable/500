"""Exhaustive labelled posets. Add a final point via its strict lower and upper sets."""
from collections import defaultdict
from itertools import combinations
import sys

def orders(n):
    if n == 0:
        yield (), ()
        return
    bit = 1 << (n-1)
    for P,F in orders(n-1):
        lower, upper = {0}, {0}
        for p,f in zip(P,F):
            lower |= {a|p for a in lower}
            upper |= {a|f for a in upper}
        for a in lower:
            allow = bit - 1
            for i,f in enumerate(F):
                if a >> i & 1:
                    allow &= f ^ (1 << i)
            for b in upper:
                if b & ~allow:
                    continue
                yield (tuple(p | (bit if b >> i & 1 else 0) for i,p in enumerate(P))+(a|bit,),
                       tuple(f | (bit if a >> i & 1 else 0) for i,f in enumerate(F))+(b|bit,))

def connected(N, edges):
    group = {0}
    for _ in range(N):
        for i,j in edges:
            if i in group or j in group:
                group.update((i,j))
    return len(group)==N

def check(n):
    U=range(n)
    pairs=list(combinations(U,2))
    tables=defaultdict(list)
    for P,F in orders(n):
        d=bytes((P[i]^P[j]).bit_count()+(F[i]^F[j]).bit_count() for i,j in pairs)
        tables[d].append((P,F))
    total=sum(map(len,tables.values()))
    assert total == [1,1,3,19,219,4231,130023][n]
    counts=[0]*7
    for key, group in tables.items():
        d=[[0]*n for i in U]
        for (i,j),w in zip(pairs,key):
            d[i][j]=d[j][i]=w
        triple=[]; short=[]; extra=[]
        for i,j in pairs:
            if any(d[i][j]+d[j][k]==d[i][k] or d[i][j]+d[i][k]==d[j][k]
                   for k in U if k!=i and k!=j):
                triple.append((i,j))
            if d[i][j]<4:
                short.append((i,j))
            if d[i][j]==4 and any(d[i][k]!=d[j][k] for k in U if k!=i and k!=j):
                extra.append((i,j))
        links=triple+short
        strong=links+extra
        extended=strong+[(i,j) for i,j in pairs if d[i][j]==5 and
              sum(abs(d[i][z]-d[j][z])==3 for z in U)!=1]
        P,F=group[0]
        bounded=max(P)==max(F)==2**n-1
        unique=len(group)==2 or len(group)==1
        for T,S in group:
            assert all((T[i]|S[i])>>j&1 for i,j in extended)
        assert not connected(n,extended) or (len(group)==2 and group[1]==(F,P))
        for i,t in enumerate((bounded,connected(n,triple),connected(n,links),
                              connected(n,strong),connected(n,extended),unique,len(group)>2)):
            if t: counts[i]+=len(group)
    print(n,total,*counts,flush=True)

if __name__=='__main__':
    for n in range(3,1+int(sys.argv[1] if len(sys.argv)>1 else '6')):
        check(n)
