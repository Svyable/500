from itertools import combinations,product
from pathlib import Path
import ast
C=Path('code36.txt').read_text().split()
assert list(map(lambda s:int(s,3),C))==ast.literal_eval(next(line for line in Path('Code36.lean').read_text().splitlines() if line.strip().startswith('[')))
def masks(s):return [sum(1<<i for i,x in enumerate(s) if x==a) for a in '012']
def req(a,b):return [a[i]&b[j]|a[j]&b[i] for i,j in [(1,2),(0,2),(0,1)]]
def bad(x,t):return not(x[0]&t[0]|x[1]&t[1]|x[2]&t[2])
for f in ['code36.txt','second36.txt']:
 C=Path(f).read_text().split()
 assert len(C)==len(set(C))==36 and all(len(x)==11 and set(x)<=set('012') for x in C)
 M=list(map(masks,C))
 assert all(not bad(a,req(b,c)) for a,b,c in combinations(M,3))
 print(f,'7140 PASS')
 P=[(1<<i|1<<j,req(M[i],M[j])) for i,j in combinations(range(36),2)]
 best=18
 for w in product('012',repeat=11):
  if ''.join(w) in C: continue
  x=masks(w); used=0
  for e,t in P:
   if not used&e and bad(x,t):
    used|=e
    if used.bit_count()>=2*best:break
  best=min(best,used.bit_count()//2)
 print('minimum greedy disjoint conflicts',best)
