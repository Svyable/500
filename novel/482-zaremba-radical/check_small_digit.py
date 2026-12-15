"""Exact replay of the word certificates and three square folds per seed."""
import json
from math import gcd
from pathlib import Path

def require(ok, label):
    if not ok:
        raise ValueError(label)

def evaluate(w):
    q, a = 1, 0
    for d in reversed(w):
        q, a = d*q+a, q
    return q,a

def quotients(q,a):
    ds=[]
    while a:
        d,r=divmod(q,a)
        ds.append(d)
        q,a=a,r
    require(q==1,"not reduced")
    return ds

def verify(w,Q,A=None):
    q,a=evaluate(w)
    require(q==Q and (A is None or a==A),"continuant")
    require(0<a<q and gcd(a,q)==1,"reduced")
    require(w[0]==w[-1]==2 and all(1<=d<=3 for d in w),"stable")
    require(quotients(q,a)==w,"Euclid")
    return q,a

rows=json.loads(Path(__file__).with_name("small_digit_seeds.json").read_text())
require(len(rows)==22,"seed count")
require({r["c"] for r in rows if r["p"]==7}=={2,*range(3,26,2)},"seven coverage")
require({r["c"] for r in rows if r["p"]==11}=={2,*range(3,18,2)},"eleven coverage")
count=0
for row in rows:
    p,c,w=row["p"],row["c"],row["w"]
    q,a=verify(w,p**c,int(row["a"]))
    bad=w.copy()
    bad[0]=4
    try:
        verify(bad,q)
    except ValueError:
        pass
    else:
        raise ValueError("mutant accepted")
    for j in range(3):
        P=w[:-1]
        w=P+[w[-1]+1,w[-1]-1]+P[::-1]
        q,a=verify(w,q*q)
        count+=1
print(f"PASS: {len(rows)} exact seed fractions, {count} square folds, 22 mutants")
