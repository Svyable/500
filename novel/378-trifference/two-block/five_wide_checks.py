from itertools import combinations

def require(ok, witness):
    if not ok:
        raise RuntimeError(witness)

def trifferent(words):
    return all(any(len({a[i],b[i],c[i]})==3 for i in range(3))
               for a,b,c in combinations(words,3))

prices=0
for r in range(1,6):
    for d in range(1,7-r):
        require(24//r+12//d>=12+(d==1),(r,d))
        prices+=1
edges=list(combinations(range(5),2))
def base(k):
    return [(5*i+u,10*i+j,v) for i in range(k)
            for j,(a,b) in enumerate(edges) for u,v in [(a,b),(b,a)]]
triples=0
for k in range(1,5):
    B=base(k)
    require(trifferent(B),("base",k))
    for t in range(1,11):
        S=B[1:]+[(0,10*k+j,1) for j in range(t)]
        require(len(S)==20*k+t-1 and len(set(S))==len(S),("size",k,t))
        require(trifferent(S),("strip",k,t))
        n=len(S); triples+=n*(n-1)*(n-2)//6
    require(not trifferent(B+[(0,10*k,1)]),("undeleted mutant",k))
print(prices,"tariff cases;",triples,"exact triple controls; 4 undeleted mutants rejected")
