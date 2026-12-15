"""Brute-force all legal first choices against exact deletion, including midpoint cases."""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache


def sidon(A):
    sums = [a+b for a,b in combinations_with_replacement(A,2)]
    return len(sums) == len(set(sums))


def avoid(L,v):
    return tuple(t for t in L if v not in t)


@lru_cache(maxsize=None)
def cover(L):
    if not L:
        return 0
    return 1 + min(cover(avoid(L,v)) for v in L[0])


def require(p,case):
    if not p:
        raise AssertionError(case)


def main():
    states = cores = openings = pairs = 0
    bad_edge = bad_mid = None
    N = range(16)
    for size in range(7):
        for A in combinations(N,size):
            if not sidon(A):
                continue
            sums = {a+b:(a,b) for a,b in combinations_with_replacement(A,2)}
            for x in set(N).difference(A):
                pairs += 1
                L = tuple((a,*sums[x+a]) for a in A if x+a in sums)
                for mask in range(1<<len(L)):
                    R = tuple(t for i,t in enumerate(L) if mask>>i & 1)
                    states += 1
                    if not R:
                        continue
                    shared = {v for v in A if len(R)-len(avoid(R,v))==2}
                    leafless = all(sum(bool(set(t).intersection(u)) for u in R if t!=u)>=2 for t in R)
                    if leafless:
                        cores += 1
                    for v in shared:
                        good = cover(R)==1+cover(avoid(R,v))
                        if leafless:
                            openings += 1
                            require(good,(A,x,R,v))
                        elif not good:
                            bad_edge = bad_edge or (A,x,R,v)
                if 2*x in sums:
                    costs = [1+cover(avoid(L,v)) for v in sums[2*x]]
                    if costs[0]!=costs[1]:
                        bad_mid = bad_mid or (A,x,costs)
                    cost = min(costs)
                else:
                    cost = cover(L)
                brute = next(d for d in range(len(A)+1)
                             if any(sidon((x,*set(A).difference(D))) for D in combinations(A,d)))
                require(cost==brute,(A,x,cost,brute))
    require(cores>0 and openings>0 and bad_mid and bad_edge,'guards did not fire')
    print(f'PASS {pairs} candidates, {states} residuals, {cores} cores, {openings} openings')
    print('Noncore edge counterexample:',bad_edge)
    print('Midpoint choice counterexample:',bad_mid)


if __name__ == '__main__':
    main()
