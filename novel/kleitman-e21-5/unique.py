"""Check equality propagation at n=21. Run the full packing check first."""
import subprocess,sys
subprocess.run([sys.executable,'-O','check.py','4','21.txt','--exact'],check=True)
import sys
rows=[set([int(l.split()[0])]+list(map(int,l.split()[2:]))) for l in open('21.txt')]
owner={z:i for i,r in enumerate(rows) for z in r}
def test(start):
 stack=[(start,True)]
 stack.extend((z,True) for z in owner if any((z>>j)&3==1 and z^(3<<j) not in owner for j in range(20)))
 known={}
 while stack:
    z,b=stack.pop()
    if z in known:
        if known[z]!=b:return True
        continue
    known[z]=b
    if z not in owner:
        if not b:return True
    else:
        row=rows[owner[z]]
        if not b:stack.extend((y,True) for y in row if y!=z)
        else:
            left=[y for y in row if not known.get(y,False)]
            if not left:return True
            if len(left)==1:stack.append((left[0],False))
    for j in range(20):
        if ((z>>j)&3)==(2 if b else 1):stack.append((z^(3<<j),b))
 return False
for x in [1,3,25,120]:
    if not test(x):raise ValueError('surviving outsider')
    print('contradiction for mask',x)
# For reversing a shift, remove marked point 2 and ordinary point 3.
from itertools import combinations
ground=set(range(21))-{2,3}
def weight(S):return len(S)+len(S&{0,1})
vertices=[set(t) for k in (2,3) for t in combinations(ground,k) if weight(set(t))==3]
edges=0
for A,B in combinations(vertices,2):
    if A&B:continue
    edges+=1
    rest=ground-A-B
    blocks=[set(),set(),set()]
    for p in sorted(rest):
        dest=min(blocks,key=weight)
        dest.add(p)
    if any(weight(S)!=5 for S in blocks):raise ValueError('bad completion')
# Connectedness via a common disjoint all-ordinary triple
if len(ground-{0,1})-6<3:raise ValueError('bridge failed')
print(len(vertices),'vertices,',edges,'disjoint pairs completed')
