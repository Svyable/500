"""Exact rational guards for the one-fifth two-row deficit lemma.
Run with Python 3.10+ in either normal or optimized mode.
"""
from fractions import Fraction as F

ROWS = (
    (1111, 1300, 1080, 1603, 1061),
    (1300, 1341, 975, 1635, 813),
    (1341, 1354, 950, 1647, 761),
    (1354, 1370, 947, 1668, 745),
    (1370, 1390, 942, 1694, 726),
    (1390, 1414, 935, 1725, 701),
    (1414, 1443, 925, 1762, 672),
    (1443, 1476, 913, 1805, 636),
    (1476, 1514, 897, 1853, 596),
    (1514, 1558, 876, 1908, 550),
    (1558, 1608, 849, 1971, 498),
    (1608, 1666, 815, 2042, 438),
    (1666, 1735, 768, 2125, 370),
    (1735, 1823, 703, 2229, 291),
    (1823, 1951, 597, 2376, 191),
    (1951, 2000, 329, 2356, 52),
)

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def main():
    e, target = F(1, 10000), F(1, 5)
    last = 1111 * e
    require(last < F(1, 9), "bottom")
    for i, row in enumerate(ROWS, 1):
        l, u, w, a, b = (v * e for v in row)
        require(last == l < u <= target, (i, "coverage"))
        last = u
        n = target - l
        p = w + e
        require(0 < w and w*w > e + u*n, (i, "rectangle"))
        require(0 < b <= a and p+u+3*e < 1, (i, "size"))
        for cap, d in ((a, u), (b, n)):
            require(2*(1-e)*(cap-d) > (2*p+cap)*(cap+e),
                    (i, "assigned", cap))
        c = 1 - 2*e - 3*p - 2*a
        q = w + a - e
        require(0 < q < 1 and c >= a and c+l >= 2*a and c >= 2*b,
                (i, "threshold"))
        t = (p+b/2)/(1-e)
        require(0 < t < 1, (i, "slope"))
        x = max(F(0), (l-t)/(1-t))
        require(0 <= x <= a, (i, "forced assignments"))
        require(q*(c+u)+c*x-x*x/2 > u, (i, "largest row"))
        require(q*(c+n) > n, (i, "other rows"))
    require(last == target, "top")
    print(f"Verified {len(ROWS)} bands for m+n > r/5 when r >= 10000")

if __name__ == "__main__":
    main()
