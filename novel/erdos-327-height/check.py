"""Small exhaustive checks of the finite identities in the written argument."""
from functools import cache
from math import gcd, prod


def maxima(xs, k, B=None):
    edges = [sum(1 << j for j, y in enumerate(xs[:i])
                 if k*x*y % (x+y) == 0 and (B is None or x <= B*gcd(x,y)))
             for i, x in enumerate(xs)]

    @cache
    def solve(mask):
        if not mask:
            return 0
        i = mask.bit_length()-1
        tail = mask ^ (1 << i)
        return max(solve(tail), 1 + solve(tail & ~edges[i]))

    return [solve((1 << i)-1) for i in range(len(xs)+1)]


def check(k, B, bound=48):
    primes = [n for n in range(2, 2*B+1) if all(n % j for j in range(2, n))]
    D = prod(primes)
    xs = list(range(1, bound+1))
    smooth = [x for x in xs if pow(D, bound, x) == 0]
    short = maxima(xs, k, B)
    full = maxima(xs, k)
    small = maxima(smooth, k, B)
    local = maxima(smooth, k)
    cover = set()
    for n in xs:
        for y in range(1, n):
            if k*n*y % (n+y):
                continue
            g = gcd(n, y)
            u, v = n//g, y//g
            t, r = divmod(k*g, u+v)
            assert r == 0 and k*n == t*u*(u+v) and k*y == t*v*(u+v)
            if u > B:
                cover.add(n)
        sizes = [sum(m*s <= n for s in smooth)
                 for m in range(1, n+1) if gcd(m, D) == 1]
        assert sum(sizes) == n
        assert short[n] == sum(small[i] for i in sizes)
        assert full[n] <= sum(local[i] for i in sizes) <= short[n]
        assert short[n]-full[n] <= len(cover)


if __name__ == '__main__':
    for multiplier in range(1, 7):
        for height in range(1, 10):
            check(multiplier, height)
    # Removing a rough factor can destroy a high edge. At B=1
    # the pair (3,6) projects to (1,2), whose sum does not divide 2.
    assert 3*6 % 9 == 0 and 1*2 % 3 != 0
    print('2592 intervals checked')
