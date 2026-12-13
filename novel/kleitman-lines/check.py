"""Independent exact replay. Only the Python standard library is used."""
from itertools import combinations
from math import comb
from pathlib import Path
import json, lzma

def check(ok):
    if not ok:
        raise ValueError("certificate error")

def feasible(sets,s):
    # Consecutive deadlines for the copies of coordinate j must be met.
    # Reconstruct multiplicities from the first time each template occurs.
    deadlines=sorted((x,i) for i,A in enumerate(sets) for x in A)
    reps=[0]*len(sets)
    time=0
    for x,i in deadlines:
        if not reps[i]:
            reps[i]=x-time
        check(reps[i]>0)
        time+=reps[i]
        check(time==x)
    check(sum(reps)==s)

def replay(s,l):
    n=4*s-l
    v=json.loads(lzma.open(Path(__file__).parent / "data" / f"proof{n}.json.xz").read())
    a,b,D,q,rows=v
    check((a,b)==(s,l) and type(D)==int and D>0 and q==1000 and D%1000==0)
    coeff={A:0 for k in range(1,5) for A in combinations(range(1,n+1),k)}
    cost=0
    for *terms,r,w in rows:
        check(type(w)==int and w>0 and type(r)==int)
        sets=[tuple(A) for A,k in terms]
        signs=[k for A,k in terms]
        check(all(type(k)==int for k in signs) and all(type(x)==int for A in sets for x in A))
        if signs==[1,-1]:
            A,B=sets
            check(r==0 and len(A)==len(B) and all(y<=x for x,y in zip(A,B)))
        else:
            check(1<=len(sets)<=3 and signs==[1]*len(sets) and r==len(sets)-1)
            feasible(sets,s)
        for A,k in zip(sets,signs):
            coeff[A]+=w*k
        cost+=r*w
    total=2**n-1
    for A,c in coeff.items():
        outsider=len(A)+sum(x<l for x in A)<4
        if n==19: outsider=sum(x<=17 for x in A)<3
        total-=outsider
        cost+=max(0,D+(n!=19)*outsider*(D//q)-c)
    small=total-(2**n-1-len(coeff))
    check(cost==D*small)
    if n==19: check(total==2**19-4*(1+17+comb(17,2)))
    else: check(total==2**n-1-n-comb(n,2)+comb(l-1,2)-comb(n-l+1,3))
    print(n,s,total,len(rows),cost-D*small)

if __name__=='__main__':
    print("n s e rows excess")
    for s in range(4,12):
        for l in range(2,min(s,6)):
            if s==9 and l not in (3,4) or s>=10 and l!=3: continue
            replay(s,l)
