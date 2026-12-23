"""Check equality propagation at n=26. Run the full packing check first."""
import subprocess,sys
subprocess.run([sys.executable,'-O','check.py','5','26.txt','--exact'],check=True)
import sys
rows=[set([int(l.split()[0])]+list(map(int,l.split()[2:]))) for l in open('26.txt')]
owner={z:i for i,r in enumerate(rows) for z in r}
def test(start):
 stack=[(start,True)]
 stack.extend((z,True) for z in owner if any((z>>j)&3==1 and z^(3<<j) not in owner for j in range(25)))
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
    for j in range(25):
        if ((z>>j)&3)==(2 if b else 1):stack.append((z^(3<<j),b))
 return False
for x in [1,3,11,57,248]:
    if not test(x):raise ValueError('surviving outsider')
    print('contradiction for mask',x)
