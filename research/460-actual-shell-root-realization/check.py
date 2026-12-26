from math import gcd, prod
from itertools import combinations

def primes_lt(N):
    return [x for x in range(2,N) if all(x % j for j in range(2, int(x**0.5)+1))]

def crt(rs):
    M = prod(rs)
    return sum(a*(M//p)*pow(M//p,-1,p) for p,a in rs.items()) % M + M

def rough(n,d):
    return all((n-d)%p for p in primes_lt(d+1))

def verify(c,msg):
    if not c: raise ValueError(msg)

for n,roots in [(6216630,{11}),(8822100,{11,13,17,19})]:
    verify({p for p in primes_lt(20) if n%p==0}=={2,3,5,7},"shadow")
    verify({d for d in range(10,20) if rough(n,d)}==roots,"roots")
    selected=[0]
    for d in range(1,20):
        if d==1 or all(gcd(n-d,n-b)==1 for b in selected): selected.append(d)
    verify(set(selected).intersection(range(10,20))=={11,13,17,19},"full selected shell")

cases=0
for X in range(3,31):
    U=primes_lt(2*X)
    S=[p for p in U if X<p]
    for k in range(1,len(S)+1):
        for P in combinations(S,k):
            for j in range(k):
                for roots in combinations(P[1:],j):
                    R={P[0],*roots}
                    rs={p:0 for p in U}
                    for i,q in enumerate(P):
                        rs[q]=P[i+1]-q if i+1<k and P[i+1] not in R else 1
                    n=crt(rs)
                    verify({p for p in U if n%p!=0}==set(P),"CRT mask")
                    verify({d for d in range(X,2*X) if rough(n,d)}==R,"CRT roots")
                    for i,d in enumerate(P):
                        if d not in R:
                            verify([p for p in primes_lt(d+1) if (n-d)%p==0]==[P[i-1]],"actual unique least blocker")
                    cases += 1
print("SHELL ROOT REALIZATION PASS",cases,"cases")
