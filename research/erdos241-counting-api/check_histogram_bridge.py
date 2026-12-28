from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction as F
from collections import Counter

def conv(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out
def q(a):
    return Counter(x+y-z-w for x,y,z,w in product(a,repeat=4))
def b3(a):
    vals=[sum(t) for t in combinations_with_replacement(a,3)]
    return len(vals)==len(set(vals))
def audit(h):
    M=sum(h)
    if M==0:return
    b=conv(h,h);L=len(h);ell=len(b)
    z=[0]+b+[0]
    E=sum(x*x for x in b);D=sum((y-x)**2 for x,y in zip(z,z[1:]))
    seg=sum(F(x*x+x*y+y*y,3) for x,y in zip(z,z[1:]))
    if seg!=E-F(D,6):raise RuntimeError("identity")
    if D*ell*(ell+1)*(ell+2)<12*M**4:raise RuntimeError("Cauchy")
    if L*seg!=L*E-F(L*D,6):raise RuntimeError("scale")
weights=0
for L in range(1,7):
    for h in product(range(4),repeat=L):
        if sum(h):
            audit(h);weights+=1
fixtures=0
for N in range(1,13):
    for mask in range(1,1<<N):
        A=[i for i in range(N) if mask>>i&1]
        if not b3(A):continue
        k=len(A);qa=q(A)
        for u in range(1,9):
            H=conv([int(i in A) for i in range(N)],[1]*u)
            audit(H)
            b=conv(H,H);E=sum(x*x for x in b)
            qi=q(range(u))
            if E!=sum(qa[h]*v for h,v in qi.items()):raise RuntimeError("regroup")
            # Exact sqrt-free local cap: each neighborhood count m satisfies m(m−1)≤8u.
            local=[sum(abs(a-b)<=2*u for b in A) for a in A]
            if any(m*(m-1)>8*u for m in local):raise RuntimeError("Sidon local")
            if E>2*k*u**4+2*k*sum(local)*u**3:raise RuntimeError("upper")
            fixtures+=1
print("weight vectors",weights,"B3 convolution fixtures",fixtures)
