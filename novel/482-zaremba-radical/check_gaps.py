"""Exact replay of gap seeds and their full mixed-fold schedules."""
import json
from math import gcd
from pathlib import Path
def require(ok, label):
    if not ok:
        raise ValueError(label)
def act(w):
    q,a=1,0
    for d in reversed(w):
        q,a=d*q+a,q
    return q,a
def euclid(q,a):
    w=[]
    while a:
        d,r=divmod(q,a)
        w.append(d)
        q,a=a,r
    require(q==1,"not reduced")
    return w
def verify(w,q,a=None):
    Q,A=act(w)
    require(Q==q and (a is None or A==a),"continuant")
    require(0<A<Q and gcd(Q,A)==1 and euclid(Q,A)==w,"Euclid")
    require(w[0]==w[-1]==2 and all(1<=d<=3 for d in w),"stable endpoints")
def fold(w,z):
    P,b=w[:-1],w[-1]
    return P+([b+1,b-1] if z==1 else [b,z-1,1,b-1])+P[::-1]
rows=json.loads(Path(__file__).with_name("gap_seeds.json").read_text())
require({(r["p"],r["c"]) for r in rows}=={(7,31),(7,33),(11,27)},"seed coverage")
pure=mixed=0
for r in rows:
    q=r["p"]**r["c"]
    verify(r["w"],q,int(r["a"]))
    w,Q=r["w"],q
    for _ in range(3):
        w=fold(w,1)
        Q*=Q
        verify(w,Q)
        pure+=1
    states=[(r["w"],q,0)]
    for j in range(1,5):
        next_states=[]
        for w,Q,a in states:
            for e in range(3):
                z=2**e
                W=fold(w,z)
                d=z*Q*Q
                verify(W,d)
                next_states.append((W,d,2*a+e))
                mixed+=1
        require({a for _,_,a in next_states}==set(range(2*(2**j-1)+1)),"complete twist interval")
        states=next_states
    bad=r["w"].copy()
    bad[0]=4
    try:
        verify(bad,q)
    except ValueError:
        pass
    else:
        raise ValueError("accepted mutant")
print(f"PASS: {len(rows)} gap seeds, {pure} pure folds, {mixed} mixed folds, 3 mutants")
