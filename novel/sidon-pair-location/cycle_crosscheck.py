"""Independent exact cover checks and arbitrary-length cycle constructions."""
from itertools import combinations
from collections import Counter

def require(b,data):
    if not b: raise RuntimeError(data)

def sidon(A):
    return len({a+b for i,a in enumerate(A) for b in A[i:]})==len(A)*(len(A)+1)//2

def collisions(A,x):
    return [(a,b,c) for a in A for j,b in enumerate(A) for c in A[j:] if x+a==b+c]

def adj(p,q):
    return p!=q and bool(set(p)&set(q))

def cover_cost(L):
    labels=sorted(set().union(*(set(p) for p in L)))
    return next(i for i in range(len(labels)+1) if any(
        all(set(D)&set(p) for p in L) for D in combinations(labels,i)))

def cycles(L):
    succ={p:next(q for q in L if p[0] in q[1:]) for p in L}
    require(len(set(succ.values()))==len(L),L)
    todo=set(L); ans=[]
    while todo:
        p=min(todo);q=p;C=[]
        while q not in C:
            require(q in todo,(L,C,q))
            C.append(q);todo.remove(q);q=succ[q]
        require(q==p and len(C)>=3,(L,C,q))
        for t in C:
            require(sum(adj(t,u) for u in C)==2,(L,C,t))
            require(all(not adj(t,u) for u in L if u not in C),(L,C,t))
        ans.append(C)
    return ans

counts=Counter()
for k in range(1,8):
    for A in combinations(range(16),k):
        if not sidon(A): continue
        for x in range(17):
            if x in A: continue
            C=collisions(A,x);counts['candidates']+=1
            for m in range(1,len(C)+1):
                for L in combinations(C,m):
                    counts['residuals']+=1
                    if any(sum(adj(p,q) for q in L)<=1 for p in L): continue
                    counts['cores']+=1
                    cs=cycles(L)
                    for c in cs: counts['cycle '+str(len(c))]+=1
                    require(cover_cost(L)==sum((len(c)+1)//2 for c in cs),(A,x,L,cs))
require(counts==Counter({'candidates':25406,'residuals':29786,'cores':158,
    'cycle 3':156,'cycle 4':2}),counts)

# Translate {-2^j: 0<=j<m} union {2^(m-1)-1} by x=2^(m-1).
# The unique positive old shifted label closes the chain of diagonal tails.
for m in range(3,17):
    x=2**(m-1)
    A=sorted([x-2**j for j in range(m)]+[2*x-1])
    require(sidon(A) and x not in A,(m,A))
    C=collisions(A,x)
    cs=cycles(C)
    require(len(C)==m and len(cs)==1,(m,A,C))
    # Explicit consecutive pair cover + at most one singleton.
    D=[cs[0][j][0] for j in range(0,m-1,2)]
    if m%2: D.append(cs[0][-1][0])
    require(len(D)==(m+1)//2 and all(set(D)&set(p) for p in C),(m,C,D))
    require(all(sum(v in p for p in C)<=2 for v in A),(m,C))
    require(not any(a+b==2*x for a in A for b in A),(m,A,x))
    if m<=8: require(cover_cost(C)==(m+1)//2,(m,C))
print("PASS",dict(counts),"powers-of-two cycle lengths 3..16")
