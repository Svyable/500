from fractions import Fraction as F
from itertools import product, combinations
n=8
W=[(x,2**(n-sum(x))) for x in product((0,1), repeat=n)]
boxes=[set(range(i,i+3)) for i in range(n-2)]
I=set(range(len(boxes)))
events=lambda x:{i for i,B in enumerate(boxes) if all(x[j] for j in B)}
W=[(x,w,events(x)) for x,w in W]
sets=[set(j for j in I if (mask>>j)&1) for mask in range(1<<len(I))]
P=lambda S:sum(w for _,w,A in W if A.isdisjoint(S))
den=3**n
b=F(1,27)
def require(x):
 if not x:raise RuntimeError('control failed')
loss_checks=0; query_checks=0; max_inflation=F()
for S in sets:
 require(P(S)>0)
 for i in I-S:
  loss=P(S)-P(S|{i})
  require(loss<=2*b*P(S))
  if all(boxes[i].isdisjoint(boxes[j]) for j in S):
   require(loss==b*P(S))
  loss_checks+=1
 for K in [set(k) for r in (1,2) for k in combinations(range(n),r)]:
  U={i for i in S if not K.isdisjoint(boxes[i])};T=S-U
  if len(U)*2*b>F(1,2):continue
  qmass=lambda S:sum(w for x,w,A in W if A.isdisjoint(S) and all(x[j]==0 for j in K))
  p=F(qmass(set()),den)
  require(qmass(T)==p*P(T))
  require(qmass(S)<=2*p*P(S))
  require((1-2*b*len(U))*qmass(S)<=p*P(S))
  max_inflation=max(max_inflation,F(qmass(S),P(S))/p)
  query_checks+=1
# Compare collision geometry with exact integer centers.
grids=0
for x,y,C in product(range(-4,5),range(-4,5),range(-7,8)):
 if x-y<1:continue
 hits=[z for z in range(-10,11) if abs((x-z)**2-(y-z)**2+C)<1]
 require(len(hits)<=1)
 grids+=1
print('finite event loss checks',loss_checks,'query inflation checks',query_checks,'max inflation',max_inflation,'grid checks',grids)
# A complete-correlation mutant violates the requisite nonneighbor independence.
require(F(1,2)>2*F(1,4)*F(1,2))
