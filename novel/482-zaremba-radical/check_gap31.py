import json
from pathlib import Path
from math import gcd
from itertools import product
def require(ok,data):
    if not ok: raise RuntimeError(data)
def euclid(q,a):
    ds=[]
    while a:
        ds.append(q//a)
        q,a=a,q%a
    return q,ds
def fraction(ds):
    q,a=1,0
    for d in reversed(ds): q,a=d*q+a,q
    return q,a
def fold(ds,z):
    w,b=ds[:-1],ds[-1]
    return w+([b+1,b-1] if z==1 else [b,z-1,1,b-1])+w[::-1]
rows=json.loads(Path(__file__).with_name("gap31_seeds.json").read_text())
count=0
for row in rows:
    p,c,k,a,q,ds=(row[t] for t in ("p","exponent","bound","numerator","denominator","digits"))
    q,a=int(q),int(a)
    require(q==p**c and 0<a<q and gcd(q,a)==1,(p,c))
    require(euclid(q,a)==(1,ds) and fraction(ds)==(q,a),(p,c,"Euclid"))
    require(ds[0]==ds[-1]==2 and all(1<=d<=k for d in ds),(p,c,"digits"))
    allowed=(1,2,3,4) if k==3 else (2,3)
    for depth in range(4):
        for zs in product(allowed,repeat=depth):
            w,n=ds,q
            for z in zs: w=fold(w,z);n=z*n*n
            Q,A=fraction(w)
            require(Q==n and euclid(Q,A)==(1,w) and w[0]==w[-1]==2 and max(w)<=k,(p,c,zs))
            count+=1
print("PASS",len(rows),"exact seed fractions and",count,"fold schedules")
