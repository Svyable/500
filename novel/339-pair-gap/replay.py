"""Independent forward enumeration by state, using only Python integers."""
from bisect import bisect_left
from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
import re

R = 56
N = 3 * R + 1
# Last prefix length at each of the levels 1 through 57.
ENDS = [1, 3, 5, 7, 10, 12, 15, 17, 20, 22, 25, 28, 31, 33, 36, 39, 42,
        44, 47, 50, 53, 56, 59, 61, 64, 67, 70, 73, 76, 79, 82, 85, 88,
        91, 94, 97, 100, 103, 106, 109, 112, 115, 118, 121, 125, 128, 131,
        134, 137, 141, 144, 148, 151, 155, 158, 162, 169]
B = [bisect_left(ENDS, t) + 1 for t in range(N + 1)]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def histogram(n, r, b):
    states = {(0, False, False, True): 1}
    for t in range(1, n + 1):
        nxt = defaultdict(int)
        for (k, active, hit, safe), mass in states.items():
            for a in (k, k + 1):
                if a <= r <= a + n - t:
                    nxt[a, active or 3*a > t, hit or a >= b[t],
                        safe and 2*b[t] + a > t] += mass
        states = nxt
    hist = [0, 0, 0]
    for (k, active, hit, safe), mass in states.items():
        check(k == r and (active or not (hit and safe)), "invalid terminal")
        hist[active + (hit and safe)] += mass
    check(sum(hist) == comb(n, r), "count mismatch")
    return hist


def profile(e, n):
    return [sum(i < t for i in e) for t in range(n+1)]


def score(p, b):
    return int(any(3*k > t for t, k in enumerate(p))) + int(
        any(k >= b[t] for t, k in enumerate(p)) and
        all(t < k + 2*b[t] for t, k in enumerate(p)))


def main():
    src = Path(__file__).with_name('Gap.lean').read_text()
    block = src.split('def barrier (t : ℕ) : ℕ :=')[1].split('] : List ℕ')[0]
    check(list(map(int, re.findall(r'\d+', block))) == B, "barrier differs from Lean")
    for r in range(2, 6):
        n = 3*r + 1
        direct = [0, 0, 0]
        for e in combinations(range(n), r):
            direct[score(profile(e, n), B)] += 1
        check(direct == histogram(n, r, B), "small case mismatch")
    hist = histogram(N, R, B)
    u = comb(N, R) - comb(N-2, R)
    gap = hist[1] + 2*hist[2] - 3*u
    check(gap == 1125118151816655056557764597402977360461987 and gap > 0, "gap mismatch")
    check(histogram(N, R, [N+1]*(N+1))[2] == 0, "unreachable barrier")
    heads = [[0,14,19,24,27,30], [1,2,19,24,27,30], [3,4,5,6,27,30], list(range(6,12))]
    tail = [35,38,41,46,49,52,55,58,63,66,69,72,75,78,81,84,87,90,93,96,99,102,
            105,108,111,114,117,120,123,124,127,130,133,136,139,140,143,146,
            147,150,153,154,157,160,161,164,165,166,167,168]
    edges = [h + tail for h in heads]
    for edge in edges:
        check(len(set(edge)) == R and set(edge) <= set(range(N)), "invalid edge")
        check(score(profile(edge, N), B) == 2, "cut weight mismatch")
    for a, b, c in combinations(edges, 3):
        # Sorted deadlines, assigned consecutive positions starting from zero.
        check(all(i <= d for i, d in enumerate(sorted(a+b+c))), "triple fails to pack")
    print("counts at 0, 1/3, 2/3", hist)
    print("2-star", u)
    print("3 times objective", 3*u + gap)
    print("3 times excess", gap)
    print("Four-edge cut violated (8/3 > 2).")


if __name__ == '__main__':
    main()
