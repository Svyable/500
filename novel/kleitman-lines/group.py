"""Reconstruct the 616 disjoint obstructions in Upper.lean. Only Lean checks the theorem."""
import json,lzma
from collections import defaultdict
s,l,D,q,rows=json.loads(lzma.open('data/proof19.json.xz').read())
flow=defaultdict(list)
requests=[]
for *terms,r,w in rows:
 assert w%D==0
 a=[tuple(A) for A,v in terms]
 if terms[-1][1]<0:
  flow[a[1]]+=[a[0]]*(w//D)
 else:
  requests.extend([a]*(w//D))
def fetch(a):
 if flow[a]:return fetch(flow[a].pop())
 return a
groups=[[fetch(a) for a in row] for row in requests]
used=set()
ok=[]
for g in sorted(groups,key=len):
 if used.isdisjoint(g) and len(set(g))==len(g):
  ok.append(g); used.update(g)
from itertools import product
def mask(a):return sum(1<<(x-1) for x in a)
ok.append([(),(8,10,16)])
ms=[mask(x) for g in ok for x in g]
assert len(ok)==616 and len({x%22689 for x in ms})==len(ms)
def witness(g):
 for reps in product(range(1,7),repeat=len(g)):
  if sum(reps)!=6:continue
  w=[[[] for _ in range(r)] for r in reps]
  j=0
  for x,i in sorted((x,i) for i,a in enumerate(g) for x in a):
   if j+reps[i]>x:break
   for t in w[i]:j+=1;t.append(j)
  else:
   return [(mask(a),t) for a,parts in zip(g,w) for t in parts]
 raise ValueError(g)
def encode(a,t):
 b=mask(t)
 src=[i for i in range(19) if (a&~b)>>i&1]
 dst=[i for i in range(19) if (b&~a)>>i&1]
 assert len(src)==len(dst)<=4 and all(i<j for i,j in zip(dst,src))
 return a+(sum((i+32*j)*1024**k for k,(i,j) in enumerate(zip(dst,src)))<<19)
def emit(groups,path,size):
 with open(path,'w') as f:
  def out(x):print(x,file=f)
  out('import Blocks\nnamespace EK19\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 8192')
  nodes=[]
  for j in range(0,len(groups),size):
   sub=groups[j:j+size]
   bits=sum(1<<(mask(a)%22689) for g in sub for a in g)
   data=[[encode(a,t) for a,t in witness(g)] for g in sub]
   out(f'theorem batch{j} : Block {len(data)} {hex(bits)} := by\n  exact chunk 19 6 22689 {data} (by decide +kernel)')
   nodes.append((f'batch{j}',bits,len(data)))
  while len(nodes)>1:
   new=[]
   for j in range(0,len(nodes),2):
    if j+1==len(nodes):new.append(nodes[j]);break
    a,x,m=nodes[j];b,y,n=nodes[j+1]
    assert x&y==0
    name=f'join{len(nodes)}_{j}'
    out(f'theorem {name} : Block {m+n} {hex(x|y)} := combine {a} {b} (by decide +kernel)')
    new.append((name,x|y,m+n))
   nodes=new
  if len(groups)==616:
   out(f'''theorem upper19 (f : List Nat) (nd : f.Nodup) (lt : ∀ x ∈ f, x < 524288)
    (hn : No6 f) : f.length ≤ 523672 := finish {nodes[0][0]} f nd lt hn
#print axioms upper19''')
  out('end EK19')
emit(ok,'Upper.lean',8)
