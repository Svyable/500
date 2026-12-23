"""Verify an omission packing by scheduling the five shadow sets independently in every row."""
import sys
from itertools import combinations
def require(b):
    if not b: raise ValueError("certificate failed")
m=int(sys.argv[1])
n=5*m+1
outsiders={sum(1<<j for j in a) for k in range(m+1) for a in combinations(range(n),k) if k+sum(j<3 for j in a)<=m}
used={0}
for line in open(sys.argv[2]):
    x,c,*ys=map(int,line.split())
    require(x in outsiders and 1<=c<=5 and len(ys)+c==5)
    require(all(0<y<2**n and y not in outsiders for y in ys))
    row=set(ys+[x])
    require(used.isdisjoint(row))
    used.update(row)
    deadlines=sorted(j+1 for z in [x]*c+ys for j in range(n) if z>>j&1)
    require(all(i<=j for i,j in enumerate(deadlines,1)))
missing=outsiders-used
print('candidate',2**n-len(outsiders),'upper',2**n-len(outsiders)+len(missing),'gap',len(missing))
if '--exact' in sys.argv:require(not missing)
