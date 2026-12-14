"""Exact independent checks of the residue maximum. No proof depends on these."""
from math import gcd, isqrt


def digits(q, a):
    while a:
        d, a, q = q // a, q % a, a
        yield d


def maximum(k, t):
    return t*k + 2*((isqrt(t*t*k*(k+4))-t*k)//2)


def witness(k, t):
    # Search along the orbit in nearTail instead of using its loose size bound.
    u, v = 1, 2
    tail = [2]
    while v % t:
        u, v = v, v+u
        tail.insert(0, 1)
    j = (maximum(k, t)-t*k)//2
    while v % t or v <= t or u*t <= j*v:
        u, v = k*v+u, (k+1)*v+u
        tail[:0] = [1, k]
    word = tail[::-1] + [k] + tail
    A, Q = 0, 1
    for d in reversed(word):
        A, Q = Q, d*Q+A
    q, rem = divmod(Q, t)
    assert rem == 0 and gcd(A, Q) == 1 and Q == v*(k*v+2*u)
    assert list(digits(Q, A)) == word and max(word) == k
    assert max(digits(q, A % q)) == maximum(k, t)
    return q, A


if __name__ == '__main__':
    count = tight = 0
    for Q in range(4, 1001):
        divisors = [t for t in range(2, Q//2+1) if Q % t == 0]
        for A in range(1, Q):
            if gcd(A, Q) != 1:
                continue
            k = max(digits(Q, A))
            for t in divisors:
                q = Q//t
                d = max(digits(q, A % q))
                bound = maximum(k, t)
                assert d <= bound
                assert (bound == t*(k+2)-2) == (t <= k+1)
                count += 1
                tight += d == bound
    print(f'{count} residue tests, {tight} tight')
    for k in range(2, 21):
        for t in range(2, 61):
            witness(k, t)
    print('1121 mirrored witnesses attained the bound')
