from itertools import combinations
def check(condition):
    if not condition:
        raise RuntimeError("finite control failed")
U = set(range(1,9))
L = [tuple(x) for x in combinations(sorted(U),4)]
def down(gs):
    return {frozenset(x) for x in L if any(all(a<=b for a,b in zip(x,g)) for g in gs)}
A = down([(2,3,4,7),(1,5,6,8)])
B = down([(2,3,4,7),(1,5,6,7),(1,4,6,8),(1,2,7,8)])
check(A-B=={frozenset([1,5,6,8])})
check(B-A=={frozenset([1,2,7,8])})
check(len(A)==len(B)==33)
for k,c in [(5,41),(6,25),(7,8),(8,1)]:
    S = [frozenset(x) for x in combinations(sorted(U),k)]
    a = {x for x in S if any(y<=x for y in A)}
    b = {x for x in S if any(y<=x for y in B)}
    check(a==b and len(a)==c)
check(sum(not x&y for x,y in combinations(A,2))==1)
check(sum(not x&y for x,y in combinations(B,2))==0)
print("A/B: exact same upper layers, 33 generators each, disjoint pair versus none")
