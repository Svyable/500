#!/usr/bin/env python3
"""Independent audit for Spine.lean (Kleitman e(16,5) packet spine).

Recomputes packet counts from factorials, brute-forces candidate P's
omission profile over all 65536 subsets, verifies the averaging
coefficients and the 218-omission / 65318 bound arithmetic, and runs
falsifier controls.  The r=2 matching bound p2<=54 is a named
classical interface in Spine.lean; here we only verify its two
candidate values max(C(9,2), C(16,2)-C(12,2))=54 and that the
hitting family attains 54 with matching number <=4 (brute check of
the attaining family, not a proof of the bound).
"""
from itertools import combinations
from math import comb, factorial


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# Packet counts from factorials.
packets = comb(16, 4) * factorial(12) // (factorial(3) ** 4 * factorial(4))
through4 = factorial(12) // (factorial(3) ** 4 * factorial(4))
through3 = comb(13, 4) * factorial(9) // (factorial(3) ** 3 * factorial(3))
check(packets == 28028000, f"packets {packets}")
check(through4 == 15400, f"through4 {through4}")
check(through3 == 200200, f"through3 {through3}")
# Double-counting consistency: each packet has 1 four-block, 4 triples.
check(1820 * through4 == packets, "4-block double count")
check(560 * through3 == 4 * packets, "triple double count")
# Averaging reduction coefficients.
check(packets // through4 == 1820 and packets % through4 == 0, "1820 coeff")
check(through3 // through4 == 13 and through3 % through4 == 0, "13 coeff")

# Candidate P omission profile by brute force over all subsets.
L = {0, 1, 2}
omissions = {}
for mask in range(1 << 16):
    s = {i for i in range(16) if mask >> i & 1}
    if len(s) + len(s & L) < 4:
        omissions[len(s)] = omissions.get(len(s), 0) + 1
check(omissions == {0: 1, 1: 16, 2: 117, 3: 286}, f"P omissions {omissions}")
check(sum(omissions.values()) == 420, "P omission total")

# Packet inequality at P, boundary, and falsifier.
check(0 + 13 * 286 >= 1820, "P satisfies packet inequality")
check(0 + 13 * 140 == 1820, "boundary saturates")
check(not (0 + 13 * 139 >= 1820), "falsifier o3=139 must violate")

# Layer interfaces and bound arithmetic.
check(max(comb(9, 2), comb(16, 2) - comb(12, 2)) == 54, "r=2 bound value")
hitting = [set(c) for c in combinations(range(16), 2) if set(c) & {0, 1, 2, 3}]
check(len(hitting) == 54, "hitting family size")
# Brute: no 5 pairwise disjoint pairs in the hitting family (only 4
# hitting points, so at most 4 disjoint pairs can each meet the set).
for five in combinations(hitting, 5):
    used = set()
    ok = True
    for pr in five:
        if used & pr:
            ok = False
            break
        used |= pr
    check(not ok, "hitting family contains 5 disjoint pairs")
check(12 + 66 + 140 == 218, "omission floor")
check(65536 - 218 == 65318, "spine bound")
check(65318 - 65116 == 202 and 202 < 207, "gap cut 207->202")

# Falsifier: perturbed packet count must break double-counting.
check(1820 * (through4 + 1) != packets, "perturbed through4 must reject")
check(560 * (through3 - 1) != 4 * packets, "perturbed through3 must reject")

print("check_spine: PASS (packet counts, P profile brute, boundary/"
      "falsifier, bound 65318 gap 202)")
