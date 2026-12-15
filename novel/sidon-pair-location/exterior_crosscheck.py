from itertools import combinations_with_replacement
from functools import lru_cache
def sidon(A):
    sums=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(sums)==len(set(sums))
def triples(A,x):
    return tuple((a,b,c) for a in sorted(A) for b,c in combinations_with_replacement(sorted(A),2) if x+a==b+c)
def adj(p,q):
    return p!=q and bool(set(p)&set(q))
def require(ok,msg):
    if not ok:raise AssertionError(msg)
def minimum_cover(L):
    if not L:return 0
    return 1+min(minimum_cover(tuple(q for q in L if v not in q)) for v in set(L[0]))
def greedy(L):
    if not L:return 0
    p=min(L,key=lambda t:len([q for q in L if adj(t,q)]))
    nbr=[q for q in L if adj(p,q)]
    require(len(nbr)<=1,"forest")
    v=min(set(p)&set(nbr[0])) if nbr else p[0]
    return 1+greedy(tuple(q for q in L if v not in q))
n=0;states=0;intn=0
for mask in range(1,1<<14):
    A={a for a in range(14) if mask>>a&1}
    if not sidon(A):continue
    for x in set(range(15))-A:
        L=triples(A,x)
        if x<min(A) or x>max(A):
            n+=1
            for p in L:
                for q in L:
                    if p!=q and p[0] in q[1:]:
                        require(abs(p[0]-x)<abs(q[0]-x),"rank")
            for mask2 in range(1<<len(L)):
                R=tuple(t for i,t in enumerate(L) if mask2>>i&1)
                require(greedy(R)==minimum_cover(R),"leaf recurrence")
                states+=1
        else:intn+=1
A={0,2,3,7};x=4;L=triples(A,x)
require(sidon(A) and len(L)==3 and all(adj(p,q) for i,p in enumerate(L) for q in L[i+1:]),"interior triangle")
require(not any(b+c==2*x for b,c in combinations_with_replacement(sorted(A),2)),"no midpoint")
L=triples({1,2,4,8,16},0)
require(len(L)==4 and minimum_cover(L)==2 and 1+minimum_cover(tuple(q for q in L if 4 not in q))==3,"non-leaf greedy fails")
print(f"PASS {n} exterior candidates; {states} induced residual states; {intn} interior candidates scanned; triangle and non-leaf negative controls")
