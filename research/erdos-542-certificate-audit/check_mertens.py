"""Independent integer check of the exact pinned Cert.checkSieveMertens.
No Lean or C++ code imported. This is numerical evidence, not a kernel proof.
"""
from math import isqrt
import json
P=2_500_000
S=2**40
L,H=762123384785,762123384787

def ceil(n,d):
    return -(-n//d)

def exp_enclosure(r,upper):
    t=u=S
    for j in range(1,8):
        t=ceil(t*r,S*j) if upper else (t*r)//(S*j)
        u+=t
    return u+2*ceil(t*r,S*8) if upper else u

# Independent composite mask: each potential least factor up to sqrt(P),
# including composite factors; elementary sieve, no donor table.
isp=bytearray(b'\x01')*(P+1)
isp[0]=isp[1]=0
for d in range(2,isqrt(P)+1):
    if d*d<=P:
        isp[d*d:P+1:d]=b'\x00'*((P-d*d)//d+1)
assert 1600**2>=P and 4*H<=3*S and L<H
lo=hi=S
nprime=0
minima={}
checkpoints=[]
def record(k,p,margin):
    assert margin>0,(k,p,margin)
    if k not in minima or margin<minima[k][1]:
        minima[k]=[p,margin]
for p in range(2,P):
    if p==2 or p%100000==0:
        checkpoints.append({"p":p,"remaining":P-p,"dLo":lo,"dHi":hi,"processedPrimes":nprime})
    if not isp[p]:
        continue
    nprime+=1
    assert 0<hi
    if p>=3:
        k,r=divmod(579423*S*S//(1000000*hi),H)
        if k<25:
            record("A",p,(exp_enclosure(r,False)<<k)-p*S)
    lo=lo*(p-1)//p
    hi=ceil(hi*(p-1),p)
    assert lo>0
    if p>=5:
        c=540408 if p>=61 else 471629
        cutoff=p if p>=61 else p+1
        k,r=divmod(ceil(c*S*S,1000000*lo),L)
        assert k<25
        record("B" if p>=61 else "C",p,cutoff*S-(exp_enclosure(r,True)<<k))
checkpoints.append({"p":P,"remaining":0,"dLo":lo,"dHi":hi,"processedPrimes":nprime})
out={"source":"shubhamphal/erdos-542@b4d78c8b14967298d5bcaed2d634adc83eb909cb","check":"checkSieveMertens","evidence":"independent arbitrary-precision arithmetic only; not a Lean proof","primes":nprime,"minimumPositiveIntegerMargins":minima,"checkpoints":checkpoints}
print(json.dumps(out,indent=2))
