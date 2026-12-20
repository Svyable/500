"""Independent arithmetic illustration. The Lean proof does not import this script."""
from math import isqrt, lcm


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


a, b, m = 6466, 1873012681, 36332699889481
p, r = 6411652921673, 1676893841053
f, g = 17, 65
if not (0 < a <= b <= m and a*a + b*b + m*m == 3*m*a*b
        and prime(p) and prime(r) and p > 2 and r > 2
        and 3*m - 2 == p*f and 3*m + 2 == r*g
        and 8*lcm(f, g)**4 < m):
    raise ValueError("invalid coupled example")
print(f"Arithmetic check passed at {m} with cofactors {f}, {g}")
