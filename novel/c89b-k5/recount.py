"""Reconstruct the entire lifted matrix and recover the polynomial by enumeration."""
import subprocess
from math import comb
from verify import coeff

H = 10513395066818275147826100799711769550310436362030798385808594331071048783742
F = 113299068871412234784801180163379913387740185564219921975932157778020270080


def parity(x):
    return x.bit_count() % 2


def entry(x, y):
    z = (x ^ y) % 256
    if not (F >> z) & 1:
        return str(2 * ((H >> z) & 1))
    if parity(x & 73):
        x, y = y, x
    sign = (parity(x & 142) * parity(y & 135)) ^ (parity(x & 9) * parity(y & 9))
    return '2' if sign == ((x ^ y) >> 8) else '1'


matrix = ''.join(entry(i, j) for i in range(512) for j in range(512))
rows = subprocess.check_output(['./recount'], input=matrix, text=True).splitlines()
assert len(rows) == 2
result = [0] * 11
for row, (a, b) in zip(rows, [(-1, 2), (2, -2)]):
    # Each fractional edge has probability a + b*p in this colour.
    print(row)
    for k, n in enumerate(map(int, row.split())):
        for i in range(k+1):
            result[i] += n * comb(k, i) * a**(k-i) * b**i
assert result == list(coeff) + [0]*4, result
print("All coefficients agree.")
