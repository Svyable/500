# Independent integer line controls. No Lean computation reused.
from itertools import combinations_with_replacement
import random

def require(ok, message):
    if not ok: raise ValueError(message)

def check(k, B, A, row):
    n=len(row); S=k*B+A; g=S-sum(row)
    if g<0 or not all(B<=2*w and w<=2*B for w in row): return 0
    V=sum(abs(w-B) for w in row)
    v=sum((w-B)**2 for w in row)
    F=sum(w*(w-B) for w in row)
    # Exact identity (for arbitrary line length).
    require(F-B*A == -B*g-B*B*(n-k)+v, "signed count identity")
    if n!=k:
        require(B<=A+g+V, "integer length defect")
    require(abs(F-B*A)<=B*g+2*k*v, "new signed tariff")
    return 1

count=0
for k in range(1,4):
    for B in range(2,9):
        for n in range(0,2*k+1):
            for row in combinations_with_replacement(range((B+1)//2,2*B+1),n):
                count+=check(k,B,0,row)

rng=random.Random(1026)
for _ in range(200000):
    k=rng.randint(1,20);B=rng.randint(16,10000);A=rng.randint(0,B//16)
    row=[rng.randint((B+1)//2,2*B) for _ in range(rng.randint(0,2*k))]
    count+=check(k,B,A,row)

# The mutation controls are genuine two-axis Sweeps, not arbitrary row data.
def sweep(S, tiles):
    for w,x,y in tiles:
        require(w>0 and 0<=x and x+w<=S and 0<=y and y+w<=S, "inside")
    for i,(w,x,y) in enumerate(tiles):
        for v,a,b in tiles[:i]:
            if max(y,b)<min(y+w,b+v):
                require((x+w<=a and v<w) or (a+v<=x and w<v),"horizontal sweep")
            if max(x,a)<min(x+w,a+v):
                require((y+w<=b and v<w) or (b+v<=y and w<v),"vertical sweep")

# Unit coefficient on k*v is false with n>k, valid A, no gap.
k,B,A=2,48,3
tiles=[(48,0,0),(34,0,48),(33,34,48),(32,67,48)]
sweep(k*B+A,tiles)
row=[w for w,x,y in tiles if y<=48<y+w]
g=k*B+A-sum(row);v=sum((w-B)**2 for w in row);F=sum(w*(w-B) for w in row)
require(g==0 and 16*A<=B and abs(F-B*A)>B*g+k*v and abs(F-B*A)<=B*g+2*k*v, 'coefficient 1 mutant')
# Dropping coarse compactness permits n>2k within a genuine Sweep.
k,B,U=3,16,29
tiles=[(20,0,0),(19,0,20)]
x=0
for w in range(14,7,-1):
    tiles.append((w,x,39));x+=w
sweep(k*B+U,tiles)
row=[w for w,x,y in tiles if y<=39<y+w]
require(sum(row)==k*B+U and len(row)>2*k and all(B<=2*w<=4*B for w in row), 'compactness mutant')
# Same total, wrong cardinality: F−BA=−Bg+v is false.
k,B,A,row=2,16,0,[32]
g=k*B+A-sum(row);v=sum((w-B)**2 for w in row);F=sum(w*(w-B) for w in row)
require(F-B*A != -B*g+v, "n=k mutation should fail")
# Drop A≤B/16: all piles exactly B and no gap/energy, but F−BA≠0.
k,B,A,row=2,16,16,[16,16,16]
g=k*B+A-sum(row);v=sum((w-B)**2 for w in row);F=sum(w*(w-B) for w in row)
require(abs(F-B*A)>5*(B*g+4*k*v), "large A mutation should fail")
print("independent signed-line controls",count)
