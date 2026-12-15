from itertools import combinations,combinations_with_replacement
from functools import lru_cache
def sidon(A):
    s=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(s)==len(set(s))
def triples(A,x):
    return tuple((a,b,c) for a in sorted(A) for b,c in combinations_with_replacement(sorted(A),2) if x+a==b+c)
def hit(c,v): return v in c
def matching(L):
    L=tuple(L)
    @lru_cache(None)
    def rec(mask):
        if not mask:return 0
        bit=mask&-mask;i=bit.bit_length()-1;rest=mask^bit
        best=rec(rest)
        for j in range(i+1,len(L)):
            if rest>>j&1 and set(L[i])&set(L[j]):
                best=max(best,1+rec(rest^(1<<j)))
        return best
    return rec((1<<len(L))-1)
def require(ok,msg):
    if not ok:raise AssertionError(msg)
n=0; mid=0; no=0; repairs=0; strict=0
for mask in range(1<<11):
    A={a for a in range(11) if mask>>a&1}
    if not sidon(A):continue
    for x in set(range(11))-A:
        L=triples(A,x)
        ms=[(b,c) for b,c in combinations_with_replacement(sorted(A),2) if b+c==2*x]
        require(len(ms)<=1,"midpoint uniqueness")
        mixed=len(L)-matching(L)
        if ms:
            mid+=1
            b,c=ms[0]
            cost=1+min(len(R)-matching(R) for v in (b,c) for R in [tuple(t for t in L if not hit(t,v))])
        else:
            no+=1;cost=mixed
        min_mixed=len(A)+1; min_full=len(A)+1
        for k in range(len(A)+1):
            for D0 in combinations(sorted(A),k):
                D=set(D0)
                covered=all(set(t)&D for t in L)
                midpoint=all(b in D or c in D for b,c in ms)
                actual=sidon((A-D)|{x})
                require(actual==(covered and midpoint),"complete criterion")
                if covered:min_mixed=min(min_mixed,k)
                if actual:
                    min_full=min(min_full,k);repairs+=1
        require(min_mixed==mixed and min_full==cost,"exact matching formula")
        strict+=cost>mixed
        n+=1
print(f"PASS {n} pairs; {mid} with midpoint; {no} without; {repairs} successful repairs; midpoint strictly increases optimum in {strict}")
