"""Independent finite tests for the interval theorem and the large witness."""
import ast
import re
from itertools import combinations
from math import isqrt, prod
from pathlib import Path

from check import require, reject, sieve


WIDTH = 130951
SIZE = 12464
MASK = 1 << 17


def reconstruct(classes):
    values = set(range(1, WIDTH + 1))
    for p, r in classes:
        require(0 <= r < p, 'sieve class')
        values.difference_update(range(r, WIDTH + 1, p))
    return sorted(values)


def validate(H, primes):
    require(len(H) == len(set(H)) == SIZE, 'cardinality')
    require(min(H) == 1 and max(H) == WIDTH, 'width')
    for p in primes:
        if p > SIZE:
            break
        require(len({x % p for x in H}) < p, 'occupied every class')


def read_vector(text):
    return [
        item for chunk in text.strip().split(' ++\n  ') for item in ast.literal_eval(chunk)]


def verify_data(H, primes):
    src = Path('Dense.lean').read_text()
    word = int(re.search(r'def pattern : ℕ := (0x[0-9a-f]+)', src)[1], 16)
    expected = sum(1 << a for a in H)
    require(expected == word, 'offset bitset')
    codes = read_vector(src.split('def codes : List ℕ :=')[1].split('theorem admissible')[0])
    rows = read_vector(src.split('def sieve : List (ℕ × ℕ) :=')[1].split('theorem pi_le')[0])
    require(len(codes) == SIZE-1, 'number of tested moduli')
    for p, code in enumerate(codes, 2):
        if code < p:
            require(1 < code and p % code == 0, 'proper divisor')
        else:
            k, r = divmod(code, p)
            require(p * (1 << k) >= MASK, 'short row')
            require(not any(a % p == r for a in H), 'bad omission')
    require([p for p, _ in rows] == [p for p in primes if p <= isqrt(WIDTH)], 'prime factors')
    require(all(p * (1 << k) >= WIDTH for p, k in rows), 'short prime sieve')


def verify_columns(H, primes):
    small = [p for p in primes if p <= 97]
    require(prod(small) == 2305567963945518424753102147331756070, 'primorial')
    costs = {}
    for p in small:
        q = {2: 16, 3: 27, 5: 25, 7: 49}.get(p, p)
        require(q % p == 0, 'subprogression')
        count = [0] * q
        for a in H:
            if a >= 98:
                count[a % q] += 1
        require(all((a-62990) % p for a in H), 'phase')
        costs[p] = min(count[a % q] for a in range(98, 98+p) if (a-62990) % p)
    require(min(costs[p] for p in small if p <= 53) == 225, 'sharp single loss')
    tail = [p for p in small if p > 53]
    require(min(costs[p]+costs[q]-WIDTH//(p*q)-1 for p,q in combinations(tail, 2)) == 234,
            'double loss')
    require(min(costs[p] for p in tail) < 225, 'singleton negative control')
    return costs


def brute(A, cap):
    # Enumerate every possible retained subset of the selected offsets.
    n = len(cap)-1
    windows = [(((1 << (j-i))-1) << i, cap[j-i])
               for i in range(n) for j in range(i+1, n+1)]
    B = A
    optimum = A.bit_count()
    while True:
        if all((B & I).bit_count() <= c for I, c in windows):
            optimum = min(optimum, A.bit_count() - B.bit_count())
        if not B:
            break
        B = (B-1) & A
    # The right endpoint order gives the best disjoint family.
    packed = [0]
    for j in range(1, n+1):
        packed.append(max([packed[-1]] + [
            packed[i] + ((A >> i) & ((1 << (j-i))-1)).bit_count() - cap[j-i]
            for i in range(j)]))
    return optimum, packed[-1]


def main():
    primes = sieve(WIDTH)
    require(len(primes) == 12239, 'prime count')
    classes = [tuple(map(int, row.split())) for row in Path('sieve.txt').read_text().splitlines()]
    require(len(classes) == len(dict(classes)) == 331, 'sieve length')
    H = reconstruct(classes)
    validate(H, primes)
    verify_data(H, primes)
    verify_columns(H, primes)
    reject(lambda: validate(H[:-1], primes), 'drop one offset')
    reject(lambda: validate(H[:1] + [2] + H[2:], primes), 'break parity')
    reject(lambda: validate(reconstruct(classes[1:]), primes), 'drop sieve row')
    require(447*225 > SIZE*8, 'factor eight')
    require(447*225*(1445823//SIZE) <= 8*1445823, 'last failing floor')
    require(447*225*116 > 8*(117*SIZE-1), 'first permanent floor')
    for cap in [[1,1,1,2,2,3,3,4,4], [0,0,0,1,2,2,5,6,6], [1]*9, list(range(9))]:
        for A in range(1 << 8):
            a, b = brute(A, cap)
            require(a == b, 'min-max failure')
    require(brute(7, [0,1,0,3]) == (3,2), 'nonmonotone falsifier')
    print('PASS: 331 rows, 12464 offsets, 12239 primes, 225 single and 234 pair costs, 1024 interval tests')


if __name__ == '__main__':
    main()
