from itertools import combinations_with_replacement, combinations, product
def sidon(A):
    z=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(z)==len(set(z))
def require(ok,msg):
    if not ok:raise AssertionError(msg)
def cert(A,x):
    return {(a,b,c) for a in A for b,c in combinations_with_replacement(sorted(A),2) if x+a==b+c}
n=0; cases=0; strict=0
for mask in range(1<<10):
    A={a for a in range(10) if mask>>a&1}
    if not sidon(A):continue
    X=set(range(13))-A
    E=sum(len(cert(A,x)) for x in X)
    require(E<=len(A)**3,"global ledger")
    Y={x for x in X if not A or x>max(A)}
    F=sum(len(cert(A,x)) for x in Y)
    require(6*F+len(A)<=len(A)**3,"forward ledger")
    S=sorted(A)
    for q in (1,2,3,4):
        s=(len(A)+q-1)//q
        B=[set(S[i*s:(i+1)*s]) for i in range(q)]
        for t in (1,2,3):
            best=max(sum(sidon((A-set().union(*W))|{x}) for x in X) for W in product(B,repeat=t))
            require(t*len(X)<=E+t*q**t*best,"resilience")
            cases+=1
    n+=1
print(f"PASS {n} Sidon sets, {cases} common-deletion parameter cases, global and forward ledger bounds")
