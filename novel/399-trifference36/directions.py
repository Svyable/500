"""Independent scalar-digit / quotient-bitset check. Python 3.11+."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

def add(x,h):
    return tuple((u+v)%3 for u,v in zip(x,h))

def audit(shape):
    a,b,c,d=shape
    z=11-sum(shape)
    H=[(u,)*a+(v,)*b+((u+v)%3,)*c+((u-v)%3,)*d+(0,)*z
       for u,v in product(range(3),repeat=2)]
    N=3**9
    allbits=(1<<N)-1
    stripes=[]
    r=1
    for i in range(11):
        if i in (0,a):
            stripes.append((allbits,0,0))
        else:
            base=allbits//((1<<(3*r))-1)*((1<<r)-1)
            stripes.append((base,base<<r,base<<(2*r)))
            r*=3
    def constrain(p,pairs):
        for x,y in pairs:
            m=0
            for i,(u,v) in enumerate(zip(x,y)):
                if u!=v:m|=stripes[i][3-u-v]
            p&=m
            if not p:break
        return p
    def words(p):
        while p:
            low=p&-p
            n=low.bit_length()-1
            p-=low
            w=[]
            for i in range(11):
                if i in (0,a):w.append(0)
                else:
                    n,t=divmod(n,3)
                    w.append(t)
            yield tuple(w)
    def augment(p,C,B):
        return constrain(constrain(p,product(C,B)),combinations(B,2))
    initial=constrain(allbits,combinations(H,2))
    cuts=(0,a,a+b,a+b+c,a+b+c+d,11)
    def key(w):
        return min(tuple(tuple(sorted((s*w[i]+h[i])%3 for i in range(l,r)))
                         for l,r in zip(cuts,cuts[1:])) for h in H for s in (1,-1))
    reps={key(w):w for w in words(initial)}
    hist=Counter()
    for x in reps.values():
        X=[add(x,h) for h in H]
        p=augment(initial,H,X)
        for y in words(p):
            Y=[add(y,h) for h in H]
            q=augment(p,H+X,Y)
            hist[q.bit_count()]+=1
            if q:
                assert shape==(4,3,2,2) and q.bit_count()==1
                Z=[add(next(words(q)),h) for h in H]
                C=H+X+Y+Z
                assert len(set(C))==36
                assert all(any(len(set(t))==3 for t in zip(*T)) for T in combinations(C,3))
    name=''.join(map(str,shape))+'+'+str(z)
    return f'{name} {initial.bit_count()} {len(reps)} {hist.total()} :'+''.join(
        f' {k}={v}' for k,v in sorted(hist.items()))

if __name__=='__main__':
    expected=Path(__file__).with_name('directions.txt').read_text().splitlines()
    shapes=sorted(t[::-1] for t in combinations_with_replacement(range(1,9),4) if sum(t)<=11)
    assert len(shapes)==len(expected)==38
    for shape,line in zip(shapes,expected):
        found=audit(shape)
        if found!=line: raise ValueError((found,line))
        print(found,flush=True)
