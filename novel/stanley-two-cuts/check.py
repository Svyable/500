"""Exhaustive unlabeled unique-centroid test. A rooted tree is its sorted children."""
from collections import Counter
from functools import cache
from itertools import combinations
@cache
def trees(n):
    return tuple(forests(n-1,n-1))
def forests(k,cap,last=()):
    if not k:
        yield ()
    for j in range(1,min(k,cap)+1):
        for t in trees(j):
            if (j,t)>=last:
                for tail in forests(k-j,cap,(j,t)):
                    yield ((j,t),)+tail
@cache
def edges(t):
    out=[]
    for j,u in t:
        start=len(out)
        out.append((j,start+j))
        out.extend((i,start+1+stop) for i,stop in edges(u))
    return tuple(out)
def test(n):
    known={}
    total=good=0
    for t in forests(n-1,(n-1)//2):
        total+=1
        e=edges(t)
        m=Counter(j for j,_ in e if j>1)
        nested=Counter()
        cuts=Counter()
        for p,(j,stop) in enumerate(e):
            for q in range(p+1,len(e)):
                i=e[q][0]
                if q<stop:
                    parts=(i,j-i,n-j)
                    if i>1: nested[i,j]+=1
                else: parts=(i,j,n-i-j)
                if min(parts)>=2: cuts[tuple(sorted(parts))]+=1
        # Restore slot multiplicity and compare with the signed transform.
        for a,b in combinations(sorted(m),2):
            c=n-a-b
            slots=(a,b,c)
            expected=0
            for i,j in combinations(range(3),2):
                x,y=slots[i],slots[j]
                expected+=m[x]*(m[y]-(x==y))-nested[x,y]-nested[y,x]
                expected+=nested[x,x+y]+nested[y,x+y]
            assert expected==(1+(c==a or c==b))*cuts[tuple(sorted(slots))]
        sep=all(sum(s)!=n for s in combinations(m,3))
        rigid=all(m[j]==1 for _,j in nested)
        key=(tuple(sorted(m.items())),tuple(sorted(cuts.items())))
        if key in known:
            assert n>=9
            u,d,r=known[key]
            if sep:
                assert d==nested and not (r or rigid)
            elif d!=nested and not witness:
                witness.extend([n,u,t,d,nested])
        known[key]=t,nested,rigid
        good+=sep and rigid
    print(n,total,good,flush=True)
if __name__ == "__main__":
    witness=[]
    for n in range(3,17): test(n)
    print('first difference',witness)
    assert witness[0]==9
