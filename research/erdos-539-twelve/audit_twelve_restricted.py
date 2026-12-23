"""Independent graph, coverage, witness and deletion checks; Lean checks all children."""
import ast
import re
from itertools import product
from collections import Counter
from pathlib import Path
from math import gcd
ROOT = Path(__file__).resolve().parent
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def key(state):
    r,b=state
    return tuple(r),tuple(b)
def digits(profile):
    return tuple(x for x,n in enumerate(profile) for _ in range(n))
raw=(ROOT/"TwelveKernel.lean").read_text()
cat=ast.literal_eval(raw.split("def catalog : List (List ℕ × ℕ) := ",1)[1].split("\n\ndef",1)[0])
require(len(cat)==142 and len({(tuple(h),b) for h,b in cat})==142,"catalog")
nodes={}
for line in (ROOT/"TwelveRData.lean").read_text().splitlines():
    m=re.fullmatch(r"def rn(\d+) : RNode := ⟨(\d+),⟨(\d+),(.*),(\[.*\])⟩⟩",line)
    if not m: continue
    i,limit,depth=map(int,m.group(1,2,3))
    state,kids=ast.literal_eval("("+m[4]+","+m[5]+")")
    require(i not in nodes,"duplicate id")
    nodes[i]=(limit,depth,key(state),tuple(map(key,kids)))
require(set(nodes)==set(range(148)),"node census")
def check(N):
    index={(L,d,S) for L,d,S,K in N.values()}
    if len(index)!=len(N): return False
    if not all((j,1,(digits(h),(b,))) in index for j,(h,b) in enumerate(cat)): return False
    for L,d,(rows,bounds),kids in N.values():
        if d not in (1,2) or len(rows)!=12 or tuple(sorted(rows))!=rows or len(bounds)!=d: return False
        for r,b in kids:
            if (L,d+1,(r,b)) not in index or tuple(x//9 for x in r)!=rows or b[1:]!=bounds:return False
            x=next(v for v in rows if rows.count(v)>1)
            if len({y for y in r if y//9==x})<2:return False
    return True
require(check(nodes),"coverage")
require(Counter(d for L,d,S,K in nodes.values())=={1:142,2:6},"layers")
require(sum(len(K) for L,d,S,K in nodes.values())==6,"edges")
for i in nodes:
    require(not check({j:x for j,x in nodes.items() if i!=j}),f"missing node {i} accepted")
A={2,4,6,9,12,18,27,36,54,81,162,243}
Q={x//gcd(x,y) for x,y in product(A,repeat=2)}
require(Q=={1,2,3,4,6,9,18,27,81,243},"witness")
print("142 maximum-profile roots + 6 children, 6 links, 148 deletion controls and ten-cofactor witness verified; child enumeration is checked by Lean.")
