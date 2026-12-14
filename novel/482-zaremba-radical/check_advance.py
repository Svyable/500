"""Replay new continued fractions, three folds per seed, and the exact twist range."""
import json
from math import gcd
from pathlib import Path
def require(ok,label):
    if not ok: raise ValueError(label)
def act(w):
    q,a=1,0
    for d in reversed(w): q,a=d*q+a,q
    return q,a
def cf(q,a):
    w=[]
    while a:
        d,r=divmod(q,a)
        w.append(d)
        q,a=a,r
    require(q==1,"gcd")
    return w
rows=json.loads(Path(__file__).with_name("advance_seeds.json").read_text())
require({(r["p"],r["c"]) for r in rows}=={(7,27),(7,29),(11,19),(11,21),(11,23),(11,25),(7, 31),(7, 33),(7, 35),(7, 37),(11, 27)},"coverage")
folds=0
for row in rows:
    w=row["w"]
    q,a=act(w)
    require(q==row["p"]**row["c"] and a==int(row["a"]),"denominator/numerator")
    require(0<a<q and gcd(a,q)==1 and cf(q,a)==w,"Euclid")
    require(w[0]==w[-1]==2 and all(1<=d<=3 for d in w),"stable")
    for _ in range(3):
        P=w[:-1]
        w=P+[3,1]+P[::-1]
        q2,a2=act(w)
        require(q2==q*q and cf(q2,a2)==w and max(w)<=3,"square fold")
        q=q2
        folds+=1
    bad=row["w"].copy()
    bad[0]=4
    require(act(bad)[0]!=row["p"]**row["c"],"mutant")
# All redundant-binary exponent sequences give exactly this interval.
reached={0}
for j in range(13):
    require(reached==set(range(2*(2**j-1)+1)),"twist interval")
    reached={2*b+e for b in reached for e in (0,1,2)}
print(f"PASS: {len(rows)} new seeds, {folds} square folds, {len(rows)} mutants, 13 exact twist ranges")
