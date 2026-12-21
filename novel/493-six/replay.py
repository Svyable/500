"""ProofAtlas 493. Run with Python 3.10+ using only the standard library.

A fixed graph with offline vertices a,b,c,d,e,f has online neighborhoods
a, ab, ac, bd, abcde, abcdef. The diagonal a,b,c,d,e,f is a perfect matching.
Hide offline roles by a uniform permutation, independent of the uniform
arrival order. If arrivals have IDs, independently permute their names too.
IDs then reveal no information. The algorithm may know the whole prior.

For a visible history H and used mask U, value(H,U) is the maximum SUM
of additional matches over all worlds with prefix H, counting multiplicity.
Partition by the next observed neighborhood. In each part choose one
common action, including skip, then recurse. Every match earns the size
of that part. Thus induction gives the optimum even with private memory
(fix coins first). Average over labels to obtain a fixed graph for each
randomized algorithm. No future information is revealed to the policy.
"""
from itertools import permutations
from fractions import Fraction
from math import factorial

def check(graph):
    n = len(graph)
    assert all(i in row for i, row in enumerate(graph))
    worlds = sorted(
        history
        for labels in permutations(1 << i for i in range(n))
        for history in permutations(tuple(sum(labels[i] for i in row) for row in graph))
    )
    assert len(worlds) == factorial(n)**2

    def solve(lo, hi, depth):
        # All possible used masks in parallel. Never condition on hidden roles.
        total = [0] * (1 << n)
        while lo < hi:
            x = worlds[lo][depth]
            end = lo + 1
            while end < hi and worlds[end][depth] == x:
                end += 1
            count = end - lo
            if depth + 1 == n:
                for used in range(1 << n):
                    if x & ~used:
                        total[used] += count
            else:
                tail = solve(lo, end, depth + 1)
                for used, skip in enumerate(tail):
                    best = skip
                    free = x & ~used
                    while free:
                        bit = free & -free
                        best = max(best, count + tail[used | bit])
                        free -= bit
                    total[used] += best
            lo = end
        return total

    score = solve(0, len(worlds), 0)[0]
    ratio = Fraction(score, n * len(worlds))
    print(n, len(worlds), score, ratio, float(ratio))
    return score

if __name__ == "__main__":
    assert check([(0,), (0,1), (0,1,2)]) == 90
    graph = [(0,), (0,1), (0,2), (1,3), tuple(range(5)), tuple(range(6))]
    result = check(graph)
    assert result == 2536938

