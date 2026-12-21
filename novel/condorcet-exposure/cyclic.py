"""Independent test in the cyclic triangle plus arbitrary five-block model."""
import itertools as it
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
V=range(3,8)
A=list(it.permutations(V,2))
choices=[]
for n in [1,2,3]:
 for S in it.combinations(V,n):
    # r=3-n triangle seats, touching respectively 3,2,0 arcs
    t=[0,3,2,0][n]
    rows=[[int(x in S or (y in S and x!=c)) for x,y in A]+[t] for c in V if c not in S]
    if n<3: rows.append([int(x in S or y in S) for x,y in A]+[t-1])
    choices.append(rows)
N=22+sum(map(len,choices))
obj=np.zeros(N);obj[21]=1
cs=[];bs=[]
def add(r,b=0):cs.append(r);bs.append(b)
r=np.zeros(N); r[:20]=1;r[20]=3;add(r,1);add(-r,-1)
r=np.zeros(N);r[20]=3;r[21]=-1;add(r)
for i in range(3,7):
    r=np.zeros(N); r[:20]=[int(i+1 in a)-int(i in a) for a in A];add(r)
j=22
for rows in choices:
    r=np.zeros(N);r[j:j+len(rows)]=-1;add(r,-1)
    for row in rows:
        r=np.zeros(N);r[:21]=row;r[21]=-1;r[j]=1;add(r,1);j+=1
res=milp(obj,integrality=np.arange(N)>=22,bounds=Bounds(0,1),constraints=LinearConstraint(cs,-np.inf,bs),options={'time_limit':120,'mip_rel_gap':1e-9})
print(res.message,res.fun,res.mip_dual_bound,res.x[:21])
