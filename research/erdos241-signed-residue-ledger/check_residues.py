"""Independent exact finite checks for the signed residue ledger."""
from collections import Counter
from itertools import combinations_with_replacement

def need(condition, msg):
    if not condition:
        raise RuntimeError(msg)

def visit(A=(), sums=frozenset(), start=1):
    yield A
    for x in range(start, 23):
        B = (*A, x)
        new = [a+b+x for a,b in combinations_with_replacement(B, 2)]
        if len(new) == len(set(new)) and not sums.intersection(new):
            yield from visit(B, sums.union(new), x+1)

subsets = inequalities = 0
for A in visit():
    subsets += 1
    if not A:
        continue
    n = len(A)
    L, U = min(A), max(A)
    labels = [c-a-b for a,b in combinations_with_replacement(A,2)
              for c in A if c not in (a,b)]
    need(len(set(labels)) == len(labels), ("injectivity", A))
    need(not set(labels).intersection(-a for a in A), ("negative exclusion", A))
    for m in range(2,9):
        counts = Counter(a % m for a in A)
        genuine = Counter(x % m for x in labels)
        window = Counter(x % m for x in range(L-2*U,U-2*L+1))
        for r in range(m):
            ordered=sum(counts[s]*counts[t]*counts[(r+s+t)%m]
                        for s in range(m) for t in range(m))
            diag=sum(counts[s]*counts[(r+2*s)%m] for s in range(m))
            neg=counts[-r % m]
            need(2*genuine[r]+2*n*neg == ordered+diag, ("ledger", A,m,r))
            need(genuine[r]+neg <= window[r], ("capacity", A,m,r))
            inequalities += 1
    delta = sum(1 if a%2==0 else -1 for a in A)
    imbalance = sum(1 if x%2==0 else -1 for x in labels)
    need(2*imbalance == delta**3-n*delta, ("parity", A))
A=(1,3,5)
labels = sorted(c-a-b for a,b in combinations_with_replacement(A,2)
                for c in A if c>=a+b)
need(labels==[1,1,3], "falsifier labels")
need(all(sum(x<h for x in labels)<=h for h in range(0,5)), "prefix budget")
# All h>=4 have count 3; [0,2) has exactly one odd integer.
need(sum(0<=x<2 and x%2==1 for x in labels)==2, "odd collision")
need(subsets==3326 and inequalities==116375, "coverage drift")
print(f"{subsets} B3 subsets (including empty), {inequalities} residue inequalities and identities, parity checks and falsifier passed")
