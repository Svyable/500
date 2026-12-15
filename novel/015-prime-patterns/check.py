"""Independent finite controls. Explicit failures remain active with python -O."""
import ast
import hashlib
import re
from itertools import combinations
from math import prod
from pathlib import Path

from build_window import data, offsets, prime


def require(ok, label):
    if not ok:
        raise ValueError(label)


def reject(fun, label):
    try:
        fun()
    except ValueError:
        return
    raise ValueError('mutation survived: ' + label)


def sieve(n):
    flags = [False, False] + [True] * (n - 1)
    for p in range(2, n + 1):
        if flags[p]:
            for j in range(p * p, n + 1, p):
                flags[j] = False
    return [p for p in range(n + 1) if flags[p]]


def admissible(H):
    return all(len({h % p for h in H}) < p for p in sieve(len(H)))


def check_window(H, width):
    require(len(H) == len(set(H)) == 447 and H == sorted(H), 'size or order')
    require(1 <= H[0] and H[-1] <= width, 'boundary')
    require(len(sieve(width)) < len(H), 'density')
    require(admissible(H), 'admissibility')


def check_rigidity(H, primes, start, period):
    actual = [p for p in sieve(len(H)) if len({h % p for h in H}) == p-1]
    require(primes == actual and len(actual) == 36, 'saturated primes')
    require(period == prod(actual) and 0 <= start < period, 'period')
    require(all((h+start) % p for p in actual for h in H), 'progression')
    require((start+9) % 139 == 0 and 9 in H and 139 < start+9, 'first exclusion')


def budgets():
    # Enumerate changes to the quotas at each specified prime.
    # Compare the first feasible length with the formula, independent of CRT.
    for H in [[], [0], [0, 6], [0, 2, 6]]:
        require(admissible(H), 'control tuple')
        for P in [(2,), (3,), (2, 3), (3, 5)]:
            reserved = {p: min(set(range(p)) - {h % p for h in H}) for p in P}
            for d in [0, 1, 2]:
                demands = {p: {a: max(0, d - sum(h % p == a for h in H))
                               for a in range(p) if a != reserved[p]} for p in P}
                exact = max(map(lambda v: sum(v.values()), demands.values()))
                for n in {max(0, exact-1), exact, exact+1}:
                    # States record the remaining quotas after each offset.
                    feasible = True
                    for p, req in demands.items():
                        states = {tuple(req.values())}
                        for _ in range(n):
                            states = {tuple(max(0, v-(i == j)) for j, v in enumerate(state))
                                      for state in states for i in range(len(state))}
                        feasible &= (0,) * len(req) in states
                    require(feasible == (exact <= n), 'extension threshold')
    require(not admissible([0, 1]), 'odd pair')
    require(not admissible([0, 2, 4]), 'three residues')
    require(admissible([0, 2]) and admissible([0, 4]), 'even pairs')


def finite_windows():
    # Check both directions of beats_iff at the small-prime boundary.
    primes = set(sieve(200))
    for x in range(2, 101):
        for y in range(2, x+1):
            H = [a for a in range(1, y+1) if x+a in primes]
            require(admissible(H), 'window admissibility')
            require(len(H) == len([p for p in primes if x < p <= x+y]), 'open left')
    require(not admissible([2, 3]), 'ordering cannot be discarded')
    # At W = 2*3*5 and H = {0,2}, every failed copy costs a distinct offset.
    for m in range(1, 4):
        blocks = [{30*i, 30*i+2} for i in range(1, m+1)]
        A = set.union(*blocks)
        require(admissible(A), 'packed test')
        for n in range(len(A)+1):
            for missed in combinations(A, n):
                require(sum(bool(B.intersection(missed)) for B in blocks) <= n, 'counting')


def main():
    window = Path('Window.lean').read_text()
    block = window.split('-- BEGIN GENERATED DATA\n')[1].split('-- END GENERATED DATA')[0]
    require(block == data(), 'generated vectors differ')
    H = offsets()
    digest = hashlib.sha256(','.join(map(str, H)).encode()).hexdigest()
    require(digest == '4ef04716111695e2071b6b91713d294906aabc168d6950b0f54c0e532ccb2601',
            'published tuple hash')
    require(len(sieve(3159)) == 446, 'prime count')
    check_window(H, 3159)
    reject(lambda: check_window(H[:-1], 3159), 'deleted offset')
    reject(lambda: check_window(H[:-1] + [H[-2]], 3159), 'duplicate')
    reject(lambda: check_window([2] + H[1:], 3159), 'wrong parity')
    reject(lambda: check_window(H, 3158), 'one unit shorter')
    reject(lambda: check_window(H, 3163), 'extra prime')
    rigid = Path('Rigid.lean').read_text()
    ps = ast.literal_eval(re.search(r'def primes : List ℕ := (\[[^\]]+\])', rigid)[1])
    n = int(re.search(r'def start : ℕ := (\d+)', rigid)[1])
    m = int(re.search(r'def period : ℕ := (\d+)', rigid)[1])
    check_rigidity(H, ps, n, m)
    reject(lambda: check_rigidity(H, ps, n+1, m), 'shift')
    reject(lambda: check_rigidity(H, ps[:-1], n, m), 'missing prime')
    reject(lambda: check_rigidity(H, ps, n, m+1), 'period')
    require(all(any(not prime(x+h) for h in H) for x in range(164)), 'small shifts')
    budgets()
    finite_windows()
    print('PASS: 447 offsets, 446 primes, 36 saturated primes, CRT, quotas and mutations')


if __name__ == '__main__':
    main()
