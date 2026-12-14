"""Generate the 25-point upper proof from a solver proposal. Adapted from group.py."""
import json,lzma
from collections import defaultdict
s,l,D,q,rows=json.loads(open('proof25.json').read())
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
from itertools import combinations
extra=next(a for a in combinations(range(1,26),3) if a not in used and all(x>=7*i for i,x in enumerate(a,1)))
ok.append([(),extra])
ms=[mask(x) for g in ok for x in g]
assert len(ok)==1108 and len(set(ms))==len(ms)
buckets=defaultdict(list)
for x in ms:buckets[x%509].append(x//509)
occupied=set()
seed=0
for i,L in sorted(buckets.items(),key=lambda item:-len(item[1])):
 for d in range(32749):
  slots={(v+d)%32749 for v in L}
  if len(slots)==len(L) and not slots.intersection(occupied):
   occupied.update(slots)
   seed+=d<<(15*i)
   break
 else:raise ValueError('no collision-free shift')
def slot(x):return (x//509+((seed>>(15*(x%509)))%32768))%32749
assert len({slot(x) for x in ms})==len(ms)
def witness(g):
 for reps in product(range(1,9),repeat=len(g)):
  if sum(reps)!=8:continue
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
 src=[i for i in range(25) if (a&~b)>>i&1]
 dst=[i for i in range(25) if (b&~a)>>i&1]
 assert len(src)==len(dst)<=4 and all(i<j for i,j in zip(dst,src))
 return a+(sum((i+64*j)*4096**k for k,(i,j) in enumerate(zip(dst,src)))<<64)
def emit(groups,path,size):
 with open(path,'w') as f:
  def out(x):print(x,file=f)
  out('import Blocks25\nnamespace EK19.Big\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 8192')
  out(f'def seed : Nat := {hex(seed)}')
  out('abbrev Block := Cert 25 8 seed')
  nodes=[]
  for j in range(0,len(groups),size):
   sub=groups[j:j+size]
   bits=sum(1<<(slot(mask(a))) for g in sub for a in g)
   data=[[encode(a,t) for a,t in witness(g)] for g in sub]
   out(f'theorem batch{j} : Block {len(data)} {hex(bits)} := by\n  exact chunk 25 8 seed {data} (by decide +kernel)')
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
  if len(groups)==1108:
   out(f'''theorem upper25 (f : List Nat) (nd : f.Nodup) (lt : ∀ x ∈ f, x < 33554432)
    (hn : Free 8 f) : f.length ≤ 33553324 := finish {nodes[0][0]} f nd lt hn
#print axioms upper25''')
  out('end EK19.Big')
emit(ok,'Upper25.lean',6)
