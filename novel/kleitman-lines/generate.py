from itertools import combinations,combinations_with_replacement,product
from math import comb
import scipy.optimize as so,scipy.sparse as sp,numpy as np,sys,json
s,l=map(int,sys.argv[1:3])
n=4*s-l
sets=[a for k in range(1,5) for a in combinations(range(1,n+1),k)]
idof={a:i for i,a in enumerate(sets)}
target=sum(len(a)+sum(x<l for x in a)>=4 for a in sets)
if (s,l)==(6,5): target=4420
rows=[];b=[];I=[];J=[];V=[]
def add(row,r):
 for i,v in row:I.append(len(b));J.append(i);V.append(v)
 rows.append(row);b.append(r)
for i,a in enumerate(sets):
 for j,x in enumerate(a):
  if x>1 and (not j or a[j-1]<x-1):add([(i,1),(idof[a[:j]+(x-1,)+a[j+1:]],-1)],0)
def weave(t,cs,j=0):
 if not any(k for k,r in t):
  yield tuple(idof[tuple(c)] for c in cs);return
 for i,(k,r) in enumerate(t):
  if k and (not i or specs[i]!=specs[i-1] or cs[i] or cs[i-1]):
   cs[i].append(j+r);t[i]=(k-1,r)
   yield from weave(t,cs,j+r)
   cs[i].pop();t[i]=(k,r)
for d in range(1,4):
 for specs in combinations_with_replacement(list(product(range(1,5),range(1,s+1))),d):
  if sum(r for k,r in specs)!=s or sum(k*r for k,r in specs)>n:continue
  if d==3 and sum(k*r for k,r in specs)<n-1:continue
  for a in weave(list(specs),[[] for _ in specs]):add([(x,1) for x in a],d-1)
 print(d,len(b),flush=True)
 A=sp.coo_matrix((V,(I,J)),shape=(len(b),len(sets))).tocsr()
 out=np.array([int(len(a)+sum(x<l for x in a)<4) for a in sets])
 if (s,l)==(6,5): out[:]=0
 z=so.linprog(-np.ones(len(sets))-out/1000,A,b,bounds=(0,1),method='highs-ipm')
 print(-z.fun,target,flush=True)
 if -z.fun<target+0.00001:
  D=100000000
  w=np.rint(-z.ineqlin.marginals*D).astype(np.int64)
  up=np.maximum(0,D+out*(D//1000)-A.T@w)
  print(w@b+sum(up),D*target)
  json.dump([s,l,D,1000,[[[list(sets[i]),v] for i,v in row]+[r,int(y)] for row,r,y in zip(rows,b,w) if y]],open(f'proof{n}.json','w'))
  break
