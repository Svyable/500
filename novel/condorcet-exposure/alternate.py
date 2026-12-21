from itertools import combinations
from random import Random
V=range(8)
T=list(combinations(V,3))
arcs=[(i,j) for i in V for j in V if i!=j]
import numpy as np
# Search around the tight family by alternating exact best challenges
# and linear optimization over the entire directed simplex.
from scipy.optimize import linprog
J=np.array([[ [int(i in s or (j in s and i!=c)) if c not in s else 2 for i,j in arcs] for c in V] for s in T])
rng=np.random.default_rng(276)
def score(w):
 return (J@w).min(1).max()
def follow(w):
 for _ in range(25):
  val=J@w
  cs=(val+rng.random(val.shape)*1e-10).argmin(1)
  M=J[np.arange(56),cs,:]
  res=linprog([0]*56+[1],A_ub=np.column_stack((M,-np.ones(56))),b_ub=np.zeros(56),A_eq=[[1]*56+[0]],b_eq=[1],method='highs')
  w=res.x[:-1]
  if abs(score(w)-val.min(1).max())<1e-9:break
 return w
best=1
for i in range(600):
 if i%2:
  w=np.zeros(56)
  for a in [(0,1),(1,2),(2,0)]: w[arcs.index(a)]=3
  for a in combinations(range(3,8),2): w[arcs.index(a if rng.random()<.5 else a[::-1])]=1
  w=(w+rng.exponential(.05,size=56));w/=w.sum()
 else:w=rng.dirichlet(np.full(56,rng.choice([.04,.2,1.])))
 q=follow(w)
 v=score(q)
 if v<best-1e-9:
  best=v
  z=np.rint(q*10**9).astype(np.int64)
  print(i,v,score(z),z.sum(),flush=True)
  if 19*score(z)<10*z.sum():print(z.tolist());break
print('done',best)
