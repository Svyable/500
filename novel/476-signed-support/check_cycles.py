"""Exact independent controls for two fixed rows in signed Latin squares.
Enumerates all reduced squares at orders 2, 4 and 6. It restores the row
orders with the first row fixed by symmetry, then tests every restriction
of the second row, including injections with no extension to a square.
No dependencies. Run with python3 check_cycles.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, combinations
from math import factorial, prod

def sign(row):
    return (-1)**sum(x > y for x, y in combinations(row, 2))

def enumerate_signed(n):
    I = tuple(range(n))
    signs = {r: sign(r) for r in permutations(I)}
    options = [[(r, sum(1 << (i*n+x) for i, x in enumerate(r)))
                for r in signs if r[0] == j] for j in I]
    mass = Counter()
    reduced = 0
    def visit(rows, mask):
        nonlocal reduced
        if len(rows) < n:
            for row, bits in options[len(rows)]:
                if not mask & bits:
                    visit(rows+[row], mask | bits)
            return
        reduced += 1
        weight = prod(signs[r] for r in rows)*prod(signs[col] for col in zip(*rows))
        for row in rows[1:]:
            mass[row] += weight*factorial(n-2)
    visit([I], sum(1 << (i*n+i) for i in I))
    return reduced, mass

def prediction(n, q):
    arcs = dict(q)
    visited = set()
    even_paths = cycles = 0
    # A path starts at each vertex with no incoming edge.
    for v in set(range(n)).difference(arcs.values()):
        length = 0
        while v in arcs:
            visited.add(v)
            v = arcs[v]
            length += 1
        visited.add(v)
        even_paths += int(length % 2 == 0)
    for v in range(n):
        if v in visited:
            continue
        cycles += 1
        length = 0
        while v not in visited:
            visited.add(v)
            v = arcs[v]
            length += 1
        if length % 2:
            return 0
    quotient, rem = divmod(2**cycles * factorial(n-len(q)+1), even_paths+1)
    if rem:
        raise ValueError((q, rem))
    return quotient

def check(n, expected):
    count, mass = enumerate_signed(n)
    if count != expected:
        raise ValueError((count, expected))
    total = sum(mass.values())
    scale = Fraction(total, factorial(n))
    if not scale:
        raise ValueError(total)
    I = tuple(range(n))
    tested = 0
    for t in range(n+1):
        for slots in combinations(I, t):
            actual = Counter()
            for r, weight in mass.items():
                actual[tuple(r[i] for i in slots)] += weight
            for labels in permutations(I, t):
                q = tuple(zip(slots,labels))
                value = prediction(n, q) * scale
                if value != actual[labels]:
                    raise ValueError((q, value, actual[labels]))
                tested += 1
    supported = sum(weight != 0 for weight in mass.values())
    if supported != prod(range(1,n,2))**2:
        raise ValueError(supported)
    print(f'n={n}, reduced={count}, scale={scale}, nonzero={supported}, injections={tested}')

if __name__ == '__main__':
    for n, expected in [(2,1),(4,4),(6,9408)]:
        check(n, expected)
