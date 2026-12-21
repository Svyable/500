"""Search for an eight-candidate top-two profile. Recheck any hit in integers."""
import itertools as it
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from fractions import Fraction
V=range(8)
A=list(it.permutations(V,2))
C=list(it.combinations(V,3))
def votes(S,c):
    return [int(x in S or (y in S and x!=c)) for x,y in A]
rows=[]; bounds=[]
def add(v,b=0):
    rows.append(v); bounds.append(b)
N=len(A)+1+5*len(C)
for j,S in enumerate(C):
    for i,c in enumerate(sorted(set(V)-set(S))):
        row=np.zeros(N); row[:56]=votes(S,c); row[56]=-1; row[57+5*j+i]=1
        add(row,1)
    row=np.zeros(N); row[57+5*j:62+5*j]=-1
    add(row,-1)
for i in range(7):
    row=np.zeros(N); row[:56]=[int(i+1 in a)-int(i in a) for a in A]
    add(row)
row=np.zeros(N);row[:56]=-1;add(row,-1);add(-row,1)
# A committee's first-place mass is always secure.
for S in C:
    row=np.zeros(N);row[:56]=[int(x in S) for x,y in A];row[56]=-1;add(row)
def score(w):
    return max(min(sum(x*y for x,y in zip(w,votes(S,c))) for c in V if c not in S) for S in C)
def run():
    obj=np.zeros(N); obj[56]=1
    r=milp(obj,integrality=np.arange(N)>56,bounds=Bounds(0,1),
        constraints=LinearConstraint(rows,-np.inf,bounds),options={'time_limit':120})
    print(r.message,r.fun,getattr(r,'mip_dual_bound',None))
    if r.x is not None:
        w=[round(x*10**9) for x in r.x[:56]]
        print(Fraction(score(w),sum(w)),w)
        if 19*score(w)<10*sum(w):print('Strict counterexample')
if __name__=='__main__':run()
