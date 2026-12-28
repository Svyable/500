"""Independent integer controls for the sharp zero-ended mesh inequality."""
from itertools import product

def check(v):
    n = len(v) - 1
    m = sum(v)
    d = sum((b-a)**2 for a,b in zip(v,v[1:]))
    return 12*m*m, (n**3-n)*d

count = strict = 0
for n in range(1,9):
    for interior in product(range(-2,3), repeat=n-1):
        lhs, rhs = check((0,*interior,0))
        if lhs > rhs: raise RuntimeError((n, interior,lhs,rhs))
        count += 1
        strict += lhs < rhs
    lhs, rhs = check(tuple(i*(n-i) for i in range(n+1)))
    if lhs != rhs: raise RuntimeError(('parabola',n,lhs,rhs))
    if n >= 2:
        # Strengthening the coefficient of the mass by one fails at equality.
        if lhs == 0 or lhs + lhs//12 <= rhs:
            raise RuntimeError(('negative control',n))
if (count, strict) != (97656,97640): raise RuntimeError((count,strict))
print('PASS:',count,'signed meshes;',strict,'strict; 8 equality controls')
