from math import gcd, isqrt, prod

def require(ok,msg):
    if not ok: raise ValueError(msg)
packets=[
(2,67,6,4723,3,316578,137,15),
(3,149,6,22807,4,3398694,451,30),
(4,257,30,67411,5,17325660,1033,49),
(5,401,30,163321,5,65493750,2029,71),
(6,577,210,337261,5,194603220,3623,97),
(8,1031,210,1072471,6,1105726020,8419,162),
(10,2311,2310,5370751,7,12411830970,25409,329),
(12,30047,30030,903272371,14,27140625321810,390373,3209),
(14,30047,30030,903422521,14,27145136938920,450433,3209),
(16,510529,510510,261911029381,27,133713175927531200,8678651,42205),
]
Pmax=max(max(p[1] for p in packets),isqrt(max(p[3] for p in packets)))
sieve=[True]*(Pmax+1)
sieve[0]=sieve[1]=False
for p in range(2,isqrt(Pmax)+1):
    if sieve[p]:
        for j in range(p*p,Pmax+1,p): sieve[j]=False
primes=[p for p in range(2,Pmax+1) if sieve[p]]
def prime(q):
    return q>=2 and all(q%p for p in primes if p*p<=q)
def primorial(D): return prod(p for p in primes if p<=D)
total=0
for K,p,Q,s,D,n,b,expected in packets:
    r=b-K*p
    require(Q==primorial(K+1) and 1<=r<=Q<p,"anchor residue")
    require(prime(p) and prime(s) and s>b and D<p,"primes and height")
    require(n==p*(s+K)+r and n-b==p*s and n%Q==0,"actual endpoint")
    require((s-1)%primorial(max(D,K+1))==0,"actual CRT")
    require(gcd(n,n-b)==1,"owner anchor compatibility")
    require(all(gcd(n,n-(r+j*p))>1 for j in range(K)),"prior p-hits")
    # Independent actual greedy prefix on the two smallest controls.
    if K<=3:
        A=[]
        for a in range(1,b+1):
            if gcd(n,n-a)==1 and all(gcd(n-a,n-c)==1 for c in A): A.append(a)
        require(b in A and all(r+j*p not in A for j in range(K)),"direct greedy replay")
    dmax=b+p*(p+1)
    require(D**8>=dmax and (D-1)**8<dmax,"preliminary cutoff")
    count=0
    MD=primorial(D)
    for q in primes:
        if q>p: break
        if q*q<p: continue
        d=b+(q+1)*p
        require(q>D and q>=K+2 and d<=dmax<n,"target scope")
        require((n-d)%p==0 and gcd(n-d,MD)==1,"forward survivor")
        require(d<=2*p*q and b>=K*p,"exact relative mass summand")
        count+=1
    require(count==expected,"target cardinality")
    total+=count
require(total==49376,"all target controls")
print("two-sided late-owner packet PASS",len(packets),total)
