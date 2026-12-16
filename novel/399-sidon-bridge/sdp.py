import sys, math
import numpy as np
import cvxpy as cp
from collections import defaultdict
def types(n):
    out=[]
    def rec(k,rem,cur):
        if k==8: out.append(tuple(cur+[rem])); return
        for v in range(rem+1): rec(k+1,rem-v,cur+[v])
    rec(0,n,[]); return out
def bad_type(t):
    e=t[5]+t[7]
    xy=sum(t[i*3+j] for i in (1,2) for j in range(3))
    yz=sum(t[i*3+j] for i in range(3) for j in range(3) if (j-i)%3!=0)
    xz=sum(t[i*3+j] for i in range(3) for j in (1,2))
    return e==0 and xy>0 and yz>0 and xz>0
def dists(t):
    return (sum(t[i*3+j] for i in (1,2) for j in range(3)),
            sum(t[i*3+j] for i in range(3) for j in (1,2)),
            sum(t[i*3+j] for i in range(3) for j in range(3) if (j-i)%3!=0))
def perm_type(t,f):
    out=[0]*9
    for i in range(3):
        for j in range(3):
            i2,j2=f(i,j); out[i2*3+j2]+=t[i*3+j]
    return tuple(out)
def solve(n):
    ts=types(n); idx={t:i for i,t in enumerate(ts)}
    # symmetry orbits
    parent=list(range(len(ts)))
    def find(x):
        while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
        return x
    def union(a,b):
        a,b=find(a),find(b)
        if a!=b: parent[a]=b
    for t in ts:
        for f in [lambda i,j:(j,i),lambda i,j:((-i)%3,(j-i)%3),lambda i,j:((-i)%3,(-j)%3)]:
            union(idx[t],idx[perm_type(t,f)])
    orbits=defaultdict(list)
    for i,t in enumerate(ts): orbits[find(i)].append(t)
    reps=list(orbits.values()); R=len(reps)
    rep_of={}
    for ri,orb in enumerate(reps):
        for t in orb: rep_of[t]=ri
    B=cp.Variable(R,nonneg=True); P=cp.Variable(n+1,nonneg=True)
    cons=[]
    cons.append(B[rep_of[tuple([n]+[0]*8)]]==1)
    for ri,orb in enumerate(reps):
        if any(bad_type(t) for t in orb): cons.append(B[ri]==0)
    for k in range(n+1):
        cons.append(cp.sum([len([t for t in orb if dists(t)[0]==k])*B[ri]
                            for ri,orb in enumerate(reps) if any(dists(t)[0]==k for t in orb)])==P[k])
    cons.append(cp.sum([len([t for t in orb if dists(t)[0]==0])*B[ri]
                        for ri,orb in enumerate(reps) if any(dists(t)[0]==0 for t in orb)])==P[0])
    pairtypes=[(u,v) for u in range(n+1) for v in range(n+1-u)]
    pidx={p:i for i,p in enumerate(pairtypes)}; D=len(pairtypes)
    def pxz(t): return (sum(t[i*3+1] for i in range(3)),sum(t[i*3+2] for i in range(3)))
    def pyz(t): return (sum(t[i*3+j] for i in range(3) for j in range(3) if (j-i)%3==1),
                        sum(t[i*3+j] for i in range(3) for j in range(3) if (j-i)%3==2))
    omega=np.exp(2j*np.pi/3)
    sigmas=[(s1,s2) for s1 in range(n+1) for s2 in range(n+1-s1)]
    # kernel table kern[sigma][(c1,c2)]
    kern={}
    for s1,s2 in sigmas:
        for c1 in range(n+1):
            for c2 in range(n+1-c1):
                c0=n-c1-c2
                poly=np.zeros((n+1,n+1),dtype=complex); poly[0,0]=1
                for cnt,i in [(c0,0),(c1,1),(c2,2)]:
                    for _ in range(cnt):
                        new=poly.copy()
                        new[1:,:]+=poly[:-1,:]*(omega**(-i))
                        new[:,1:]+=poly[:,:-1]*(omega**(-2*i))
                        poly=new
                kern[(s1,s2,c1,c2)]=poly[s1,s2]
    for s1,s2 in sigmas:
        # M = sum_ri B[ri] * A_ri, A_ri constant complex matrix
        terms=[]
        for ri,orb in enumerate(reps):
            A=np.zeros((D,D),dtype=complex)
            for t in orb:
                c1=sum(t[3+j] for j in range(3)); c2=sum(t[6+j] for j in range(3))
                A[pidx[pxz(t)],pidx[pyz(t)]]+=kern[(s1,s2,c1,c2)]
            if np.max(np.abs(A))>1e-10:
                terms.append(B[ri]*np.real(A))
        cons.append(cp.sum(terms)>>0)
    print(f"n={n} types={len(ts)} orbits={R} pairtypes={D} sigmas={len(sigmas)}",flush=True)
    prob=cp.Problem(cp.Maximize(P[0]),cons)
    prob.solve(solver=cp.CLARABEL,verbose=False)
    print(f"n={n} status={prob.status} Mbound={prob.value} rate={prob.value**(1/n) if prob.value else None} 1.49^n={1.49**n:.3f} 1.5^n={1.5**n:.3f}",flush=True)
for n in [int(x) for x in sys.argv[1:]]:
    solve(n)
