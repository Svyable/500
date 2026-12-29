"""Uniform construction for k >= 1. Validate structure without enumerating outages."""
from itertools import product, islice
from collections import Counter
from verify_seven import A, B

def build_family(k):
    if k < 1:
        raise ValueError("k must be positive")
    h = range(3)
    core = list(product(h, repeat=k))
    extra = 0 if k == 1 else 2*(k-1)*3**(k-2)
    for i in range(k):
        for v in product(h,repeat=k-1):
            for t in [3,4]:
                core.append(v[:i]+(t,)+v[i:])
        pads = (v for v in product((0,1,5,6), repeat=k-1) if max(v,default=0) >= 5)
        for v in islice(pads, extra):
            core.append(v[:i]+(3,)+v[i:])
    # Separately build the Lean pivot construction using the least pivot.
    tagged = set()
    for v in product(h, repeat=k):
        tagged.add(v)
        positions = [i for i in range(k) if v[i]==2]
        for i in positions:
            for bit in (0,1):
                tagged.add(v[:i]+(3+bit,)+v[i+1:])
                for j in positions:
                    if j == i:
                        continue
                    rest = [u for u in positions if u!=j]
                    w = list(v)
                    w[j] = 3
                    for u in rest:
                        w[u] = 5 + ((u==i) ^ (bit and u==rest[0]))
                    tagged.add(tuple(w))
    if len(tagged) != len(core):
        raise AssertionError("Unexpected number of pivot labels")
    for i in range(k):
        if Counter(v[i] for v in tagged)[2] != Counter(v[i] for v in tagged)[3]:
            raise AssertionError("Unbalanced pivot labels")
        counts=Counter(v[i] for v in core)
        if counts[2] != counts[3]:
            raise AssertionError(counts)
    def menu(m):
        def block(t):
            return tuple(map(int,m[t]))
        return [sum((block(t) for t in v),())+(int(3 in v or 4 in v),) for v in core]
    return menu(A),menu(B)

def check(k):
    a,b=build_family(k)
    assert len(a)==len(set(a))==len(set(b))==len(b)
    assert list(map(Counter,zip(*a))) == list(map(Counter,zip(*b)))
    for menu,attack,target in [(a,(0,0,1)*k+(1,),2*k),(b,(0,0,0)*k+(0,),k)]:
        assert min(sum(i==j for i,j in zip(p,attack)) for p in menu)==target
    # All pair distances factor through this seven-by-seven block matrix.
    blocks=lambda m: [tuple(map(int,p)) for p in m]
    dist=lambda m: [sum(i!=j for i,j in zip(x,y)) for x in blocks(m) for y in blocks(m)]
    assert dist(A)==dist(B)
    for m in (A,B):
        for x in product(range(4),repeat=3):
            c=[sum(int(i)==j for i,j in zip(p,x)) for p in m[:5]]
            if m==A:
                assert min(c[:3])<=2 and min(c[3:])<=2
            else:
                assert min(c[:3])<=1 and (min(c[3:])<=1 or min(c[:3])==0)
    print(k,len(a),3*k+1,2*k,k)

if __name__=="__main__":
    for k in range(1,7):
        check(k)
