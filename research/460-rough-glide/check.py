from math import prod, isqrt

def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

count=0
for A in range(2,61,2):
    B=2*A-1
    S=3*A-1
    ps=[p for p in range(2,B+1) if prime(p)]
    P=prod(p for p in ps if p!=2)
    for k in range(1,5):
        n=(S+P)//2+k*P
        rough=[d for d in range(A,B+1) if all((n-d)%p for p in ps if p<=d)]
        expected=[d for d in ((S-1)//2,(S+1)//2) if (n-d)%2]
        if rough!=expected or len(rough)!=1:
            raise ValueError((A,n,rough,expected))
        count+=1
checks=0
for A in (8,16,32,64,128,256,512,1024):
    for n in range(5):
        for m in range(5):
            def mirror(a):
                return all(((n-d)%5==0)==((m-(3*a-1-d))%5==0)
                           for d in range(a,2*a))
            if mirror(A) and mirror(2*A):
                raise ValueError((A,n,m))
            checks+=1
print(f"PASS: {count} exact fixed-shell lifts and {checks} joint-phase controls")

from math import lcm
def order2(p):
    q, k = 2 % p, 1
    while q!=1:
        q=(q*2)%p
        k+=1
    return k
periods=[]
for j in range(2,9):
    A=2**j
    ps=[p for p in range(5,2*A) if prime(p)]
    P=prod(ps)
    L=lcm(*map(order2,ps))
    if pow(2,L,P)!=1:
        raise ValueError((A,P,L))
    for r in range(1,200):
        if (pow(2,r,P)==1)!=(r%L==0):
            raise ValueError((A,r,L))
    periods.append(L)
if periods[:4]!=[12,60,27720,240360120]:
    raise ValueError(periods)
print("PASS: joint-phase order controls:",periods)
# Reverse-lift control: one rough mark does not force the fixed phase.
A=8
n=30037
ps=[p for p in range(2,2*A) if prime(p)]
rough=[d for d in range(A,2*A) if all((n-d)%p for p in ps if p<=d)]
if rough!=[8] or all((2*n-(3*A-1))%p==0 for p in ps if p!=2):
    raise ValueError("nonfixed unique shell control")
