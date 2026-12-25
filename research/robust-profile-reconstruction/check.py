"""Independent integer controls for quantitative max-envelope tomography."""
from itertools import product, permutations

def ck(p, why):
    if not p:
        raise RuntimeError(why)

def dot(a,q): return sum(x*y for x,y in zip(a,q))
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def env(A,q): return max(dot(a,q) for a in A)
e1,e2,e3=(1,0,0),(0,1,0),(0,0,1)
U=(e1,e2)
def queries(V):
    return list(U)+[v for row in V for v in row]+[plus(u,v) for u,row in zip(U,V) for v in row]+[plus(*U)]
def match(A,B,V,eps):
    return any(all(abs(dot(B[p[i]],v)-env(A,v))<=2*eps for i in range(2) for v in V[i]) for p in permutations(range(2)))
A=((0,-10,0),(-10,0,0)); B=((1,-10,-2),(-10,0,0)); V=((e3,),(e3,))
ck(all(abs(env(A,q)-env(B,q))<=1 for q in queries(V)),"tight probe fits")
ck(match(A,B,V,1) and abs(dot(B[0],e3)-env(A,e3))==2,"tight active error")
ck(all(not all(abs(dot(B[p[i]],v)-env(A,v))<=1 for i in range(2) for v in V[i]) for p in permutations(range(2))),"one epsilon fails")
# At exact four epsilon strict margin, both true profiles need the same candidate for the measured active probe.
A4=((0,-4,0),(-4,0,0)); B4=((0,-4,-3),(-2,-1,1))
ck(all(abs(env(A4,q)-env(B4,q))<=1 for q in queries(V)),"margin boundary fits")
ck(not match(A4,B4,V,1),"strict threshold is load-bearing")
# A spare candidate defeats simultaneity at zero error even with all required sums.
zero=((0,0,0),); spare=((0,0,-1),(0,-1,0))
ck(all(env(zero,q)==env(spare,q) for q in [e1,e2,e3,plus(e1,e2),plus(e1,e3)]),"spare data")
ck(all(not (dot(b,e2)==0 and dot(b,e3)==0) for b in spare),"no joint representative")
# Actual full-rank integer panels, row inverse norms at most 2.
V=((e1,e3,plus(e1,e2)),(e2,e3,plus(e1,e2)))
tested=accepted=0
for delta in product(range(-2,3),repeat=6):
    B=tuple(tuple(A[i][j]+delta[3*i+j] for j in range(3)) for i in range(2))
    eps=max(abs(env(A,q)-env(B,q)) for q in queries(V))
    tested+=1
    if 4*eps>=10: continue
    accepted+=1
    ck(match(A,B,V,eps),"full rank profile matching")
    ck(any(all(abs(B[p[i]][d]-A[i][d])<=4*eps for d in range(3) for i in range(2)) for p in permutations(range(2))),"conditioned coordinate error")
print(f"{tested} integer candidate lists, {accepted} satisfy strict margin; 3 exact boundary controls")
