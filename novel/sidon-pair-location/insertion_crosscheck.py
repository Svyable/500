from itertools import combinations, combinations_with_replacement
def sidon(A):
    sums = [a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(sums)==len(set(sums))
def triples(A,x):
    return {(a,b,c) for a in A for b,c in combinations_with_replacement(sorted(A),2) if x+a==b+c}
def require(ok,msg):
    if not ok: raise AssertionError(msg)
n=0; repairs=0
for mask in range(1<<10):
    A={i for i in range(10) if mask>>i&1}
    if not sidon(A): continue
    for x in set(range(10))-A:
        L=triples(A,x); n+=1
        for v in A:
            require(sum(a==v for a,b,c in L)<=1,"head")
            require(sum(v in (b,c) for a,b,c in L)<=1,"tail")
        for k in range(len(A)+1):
            for D in combinations(A,k):
                if sidon((A-set(D))|{x}):
                    repairs+=1
                    require(len(L)<=2*k,"repair bound")
require(triples({1,2,4},0)=={(2,1,1),(4,2,2)} and sidon({0,1,4}),"sharp")
print(f"PASS {n} Sidon/candidate pairs; {repairs} successful insertion/deletion pairs; sharp coefficient 2")
