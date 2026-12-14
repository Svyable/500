"""Obstruction to downward-closed degree-distance tests in this ensemble."""
from fractions import Fraction as Q
from verify import S, N, ln, load_counts, require
tables=load_counts(True)
U=Q(27091,10000)
G=Q(11625833,10000000)

def lower(x):
    return Q(-ln(x.denominator,x.numerator),S)

def trial(name,nums,s2,lo):
    u0=Q(2 if lo else 3)
    n=len(nums)
    coeff={k[:-1]:Q(val,N if n==2 else N**2) for k,val in tables[n].items()}
    require(len(coeff)==(15 if n==2 else 680) and min(coeff.values())>0,
            'full support for unit transfers')
    # Each row is tilted by integer weights. Common scales cancel.
    raw={}
    for k in coeff:
        v=coeff[k]
        for b,e in zip(nums,k): v*=b**e
        raw[k]=v
    total=sum(raw.values())
    q={k:v/total for k,v in raw.items()}
    h=tuple(sum(q[k]*k[i] for k in q)/14 for i in range(n))
    c=tuple(Q(i,9 if n==2 else 81) for i in [1]+[8]*(n-1))
    L=sum(q[k]*lower(coeff[k]/q[k]) for k in q)/14
    E=sum(x*lower(x) for x in h)
    r2=tuple(Q(i,10**9) for i in s2) if s2 else h
    # The pivot determines the second probability vector by slot balance.
    r3=tuple((U*z-2*(3-U)*a)/(3*(U-2)) for z,a in zip(h,r2))
    for prob in [h,r2,r3]:
        require(min(prob)>0 and sum(prob)==1,'not a probability')
    def var(d,r):
        return sum(p*lower(ci**(1-d)/p) for p,ci in zip(r,c))
    def gap(u,a,b):
        return u*(L+E)+(3-u)*var(2,a)+(u-2)*var(3,b)+(4 if n==2 else 8)*lower(G)
    vals=[gap(U,r2,r3),gap(u0,h,h)]
    print(name,'lower gaps at pivot and outer endpoint in units 1e-9',*[int(v*10**9) for v in vals])
    require(min(vals)>Q(3,10**7),'insufficient obstruction margin '+name)
    def distances(r):
        if n==2:return [r[1]]
        return [sum(r[1:])-x for x in r[1:]]
    return [distances(r) for r in [r2,r3,h]]

def compare(pair,trip):
    for p,t in zip(pair,trip):
        print('coordinate margin in units 1e-9', int((min(t)-p[0])*10**9))
        require(min(t)-p[0]>=Q(826,10**9),'coordinatewise distance comparison')

def audit():
    near=trial('lower pair',[100,15],None,True)
    symmetric=trial('symmetric triple',[10**9]+[714391213]*3,[57104926]+[314298358]*3,True)
    compare(near,symmetric)
    far=trial('upper pair',[10**9,107529504],[551923000,448077000],False)
    skew=trial('asymmetric triple',[10**9,939751872,476974500,476974500],
                [65158630,486763370,224039000,224039000],False)
    compare(far,skew)
if __name__=='__main__':audit()
