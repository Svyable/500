#!/usr/bin/env python3
"""Independent audit for the s=5 packet interface and the m=4 wall.

Recomputes, without Lean:
- ordered packet counts and the averaging ratio, m=1..8;
- candidate P at m=4 (n=21) by full enumeration, |P|=2092585;
- packet floor o4>=1497 and the packet-only size gap 3070;
- Kruskal-Katona colex down-set of 1497 four-sets, gap 2431;
- uniform profile-LP covering ceilings, integer gap 2225;
- P satisfies the weight obstruction (no 5 disjoint members);
- falsifiers: o4=1496 violates the packet inequality; dropping the
  last-bit star's shiftedness leaves a non-prefix singleton.

Explicit raises only; safe under python3 -O.
"""
from itertools import combinations
from math import comb


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def packet_counts(m):
    n = 5 * m + 1
    # ordered packets: choose the (m+1)-block, then ordered m-blocks
    big = 1
    rem = 4 * m
    for _ in range(4):
        big *= comb(rem, m)
        rem -= m
    total = comb(n, m + 1) * big
    small = comb(4 * m + 1, m + 1)
    rem = 3 * m
    for _ in range(3):
        small *= comb(rem, m)
        rem -= m
    return total, big, small


for m in range(1, 9):
    total, big, small = packet_counts(m)
    check(total == big * comb(5 * m + 1, m + 1), f"total/big m={m}")
    check(small * (m + 1) == big * (4 * m + 1), f"one-slot ratio m={m}")
    # four small slots give the interface coefficient 4(4m+1)
    check(4 * small * (m + 1) == 4 * big * (4 * m + 1), f"ratio m={m}")

# m=4 candidate by enumeration
N = 21
L = 0b111
keep = 0
omit = [0] * (N + 1)
for mask in range(1 << N):
    pc = mask.bit_count()
    if pc + (mask & L).bit_count() >= 5:
        keep += 1
    else:
        omit[pc] += 1
check(keep == 2092585, f"|P|={keep}")
check(omit[0] == 1 and omit[1] == 21 and omit[2] == 210, "P low omit")
check(omit[3] == 1275 and omit[4] == 3060 and omit[5] == 0, "P high omit")
check(sum(omit) == 4567, "P omit total")

# weight obstruction: L-points weigh 2, others 1, total 24 < 25
weight = (N - 3) * 1 + 3 * 2
check(weight == 24 and weight < 5 * 5, "P weight obstruction")

# packet floor at m=4: 5*o5 + 68*o4 >= 5*C(21,5), o5=0
c21_5 = comb(21, 5)
check(c21_5 == 20349, "C(21,5)")
check(68 * 1496 < 5 * c21_5, "o4=1496 violates packet floor")
check(5 * c21_5 <= 68 * 1497, "o4=1497 meets packet floor")
packet_ceiling = (1 << 21) - 1497
check(packet_ceiling == 2095655, "packet ceiling")
check(packet_ceiling - 2092585 == 3070, "packet-only gap")


def colex_ksets(n, k):
    sets = list(combinations(range(n), k))
    sets.sort(key=lambda s: tuple(reversed(s)))
    return sets


def shadow(family):
    out = set()
    for s in family:
        for i in range(len(s)):
            out.add(s[:i] + s[i + 1 :])
    return out


layer = colex_ksets(21, 4)[:1497]
check(len(layer) == 1497, "colex initial segment")
shadows = []
cur = set(layer)
for _ in range(4, 0, -1):
    cur = shadow(cur)
    shadows.append(len(cur))
check(shadows == [506, 116, 16, 1], f"KK shadows {shadows}")
kk_omit = 1497 + sum(shadows)
check(kk_omit == 2136, "KK down-set size")
check((1 << 21) - kk_omit == 2095016, "KK family ceiling")
check(2095016 - 2092585 == 2431, "KK gap")

# Uniform profile LP from the covering partitions of a 21-set.
# A No5 family omits a block of every 5-partition, so the present
# fractions x_r satisfy sum_blocks x_{size} <= 4.
# Maximizing with x_r=1 for r>=5 forces:
#   (5,5,5,5,1): x1=0
#   (5,5,5,6,0): x0=0
#   (5,4,4,4,4): x4<=3/4
#   (5,5,5,3,3): x3<=1/2
#   (5,5,5,4,2): x4+x2<=1, hence x2<=1/4 at x4=3/4
tail = sum(comb(21, k) for k in range(5, 22))
check(tail == 2089605, "upper tail")
frac = tail + comb(21, 4) * 3 / 4 + comb(21, 3) * 1 / 2 + comb(21, 2) * 1 / 4
check(frac == 2094811.25, f"profile LP {frac}")
integer_ceiling = tail + 4488 + 665 + 52
check(integer_ceiling == 2094810, "integer profile ceiling")
check(integer_ceiling - 2092585 == 2225, "profile gap")
# packet floor and the profile LP agree on the layer-4 present count
check(comb(21, 4) - 1497 == 4488, "packet does not beat profile x4")

# star negative control at n=6: upset, shares bit 5, not shifted
star = [x for x in range(1 << 6) if (x >> 5) & 1]
check(len(star) == 32, "star size")
check((1 << 5) in star and (1 << 0) not in star, "star singleton not prefix")
check(all(((x >> 5) & 1) == 1 for x in star), "star bit")

print("PASS check_shifted_bound")
