from fractions import Fraction
from math import gcd, isqrt

def require(ok,msg):
    if not ok: raise ValueError(msg)
Ns=(40,80,160,300,600)
M=max(Ns)*5
prime=[True]*(M+1)
prime[0]=prime[1]=False
for p in range(2,isqrt(M)+1):
    if prime[p]:
        for j in range(p*p,M+1,p): prime[j]=False
Ps=[[]]+[[p for p in range(2*b,5*b+1) if prime[p]] for b in range(1,max(Ns)+1)]
def factors(x):
    return [p for p in range(2,x+1) if prime[p] and x%p==0]
F=[factors(x) for x in range(max(Ns)+1)]
R=lambda m,b: all(p>b for p in F[m])
controls=0
for N in Ns:
    total_pair=Fraction(0)
    pair_cap=Fraction(0)
    total_rough=Fraction(0)
    rough_cap=Fraction(0)
    for b in range(1,N+1):
        for p in Ps[b]:
            hits=[n for n in range(b+1,N+1) if (n-b)%p==0]
            require(len(hits)<=(N//p),"no-endpoint-tax")
            rh=[n for n in hits if R(n-b,b)]
            require(len(rh)<=sum(R(t,b) for t in range(1,N//p+1)),"rough quotient")
            total_rough+=Fraction(len(rh),b)
            rough_cap+=Fraction(sum(R(t,b) for t in range(1,N//p+1)),b)
            for q in Ps[b]:
                if q==p or p*q>N-b: continue
                h=[n for n in hits if (n-b)%q==0]
                require(len(h)==(N-b)//(p*q),"ordered pair exact")
                total_pair+=Fraction(len(h),b)
                pair_cap+=Fraction(N,b*p*q)
                controls+=1
            controls+=1
    require(total_pair<=pair_cap and total_rough<=rough_cap,"finite incidence caps")
    for anchor in (False,True):
        near=proper=raw_pair=raw_rough=Fraction(0)
        for n in range(1,N+1):
            used=set(F[n]) if anchor else set()
            A=[]
            for b in range(1,n):
                if used.isdisjoint(F[n-b]):
                    A.append(b)
                    used.update(F[n-b])
            for b in range(1,n):
                m=sum(2*b<=p<=5*b for p in F[n-b])
                raw_pair+=Fraction(m*(m-1),b)
                if R(n-b,b): raw_rough+=Fraction(m,b)
                if b in A:
                    near+=Fraction(m,b)
                    if not R(n-b,b): proper+=Fraction(1,b)
            controls+=1
        require(raw_pair==total_pair and raw_rough==total_rough,"counting order consistency")
        require(near+proper+raw_pair<=2*proper+raw_rough+2*raw_pair,"joint finite bound")
print("near-carrier finite mean controls PASS",controls)
