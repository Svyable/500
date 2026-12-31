"""Exact integer controls for the reflection and centroid tariffs."""
from itertools import product

def conv(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j] += a*b
    return out

def B(a,b,hat=False):
    r = sum(x*y for x,y in zip(a,b))
    if not hat:
        return r
    return 4*r + sum(a[j-1]*b[j] + b[j-1]*a[j] for j in range(1,len(a)))

def check(ok,label):
    if not ok:
        raise RuntimeError(label)

n=neq=noncenter=0
for L in range(2,7):
    for f in product(range(4),repeat=L):
        if not any(f):
            continue
        rev=f[::-1]
        e=[a+b for a,b in zip(f,rev)]
        o=[a-b for a,b in zip(f,rev)]
        ee,eo,oo,ff=conv(e,e),conv(e,o),conv(o,o),conv([2*a for a in f],[2*a for a in f])
        x=range(1-L,L)
        mu=sum(i*v for i,v in zip(x,eo))
        S=sum(i*i for i in x)
        for hat in [False,True]:
            check(B(ff,ff,hat)==B(ee,ee,hat)+2*B(eo,eo,hat)+B(oo,oo,hat),'split')
            check(B(ee,oo,hat)==-B(eo,eo,hat),'sign')
            check(B(ee,eo,hat)==B(oo,eo,hat)==0,'parity')
        check(B(eo,eo)*S>=mu*mu,'ordinary centroid')
        check(B(eo,eo,True)*L**3>=9*mu*mu,'hat centroid')
        if mu:
            noncenter+=1
            if B(eo,eo)*S==mu*mu:
                neq+=1
        n+=1
check((n,noncenter,neq)==(5451,5130,14),'coverage')
# Reflection is not energy preservation; pure endpoint vs its symmetric average.
check(B(conv([2,0],[2,0]),conv([2,0],[2,0]))==16,'endpoint')
check(B(conv([1,1],[1,1]),conv([1,1],[1,1]))==6,'centered')
print('PASS',n,'profiles;',noncenter,'noncentered;',neq,'ordinary equalities')
