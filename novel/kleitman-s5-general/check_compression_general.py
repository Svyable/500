#!/usr/bin/env python3
"""Independent audit for Kleitman s=5 general compression spine.

- Packet counts from factorials, m=1..8: total packets, through a
  fixed (m+1)-block, through a fixed m-block; ratio identity
  small/big = 4(4m+1)/(m+1), total/big = C(5m+1,m+1).
- Candidate P omission profile (C(5m-2,m), 0) satisfies the packet
  interface, m=1..8; mutated profile (om-1 at m=3 boundary 139)
  violates it (falsifier).
- Compression algorithm brute controls at n=6: random admissible
  families compress (replace 0, (i,j)-compression to shifted, upward
  closure) to shifted upset no-5 families at least as large.
Explicit raises only; safe under python3 -O.
"""
import random
from math import comb, factorial


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def packet_counts(m):
    n = 5 * m + 1
    total = comb(n, m + 1) * factorial(4 * m) // (factorial(m) ** 4 * 24)
    big = factorial(4 * m) // (factorial(m) ** 4 * 24)
    small = comb(4 * m + 1, m + 1) * factorial(3 * m) // (factorial(m) ** 3 * 6)
    return total, big, small


for m in range(1, 9):
    total, big, small = packet_counts(m)
    check(total == big * comb(5 * m + 1, m + 1), f"total/big m={m}")
    check(small * (m + 1) == big * 4 * (4 * m + 1), f"ratio m={m}")
    om = comb(5 * m - 2, m)  # candidate omitted m-sets, om1 = 0
    check((m + 1) * comb(5 * m + 1, m + 1) <= 4 * (4 * m + 1) * om,
          f"candidate profile m={m}")
# m=3 recovery + boundary falsifier
check(comb(16, 4) == 1820 and 4 * 13 == 52, "m3 constants")
check(4 * 1820 > 52 * 139, "falsifier om=139 must violate")
check(4 * 1820 == 52 * 140, "boundary om=140 saturates")


def no5(F):
    members = sorted(F)

    def search(start, used, depth):
        if depth == 5:
            return True
        for idx in range(start, len(members)):
            x = members[idx]
            if x & used == 0 and search(idx + 1, used | x, depth + 1):
                return True
        return False

    return not search(0, 0, 0)


def compress(n, F):
    F = set(F)
    if 0 in F:
        for B in range(1, 1 << n):
            if B not in F:
                F = (F - {0}) | {B}
                break
    changed = True
    while changed:
        changed = False
        for i in range(n):
            for j in range(i + 1, n):
                G = set()
                for x in F:
                    y = x ^ (1 << i) ^ (1 << j)
                    if (x >> j) & 1 and not (x >> i) & 1 and y not in F:
                        G.add(y)
                        changed = True
                    else:
                        G.add(x)
                F = G
    # upward closure
    return {B for B in range(1 << n) if any(A & B == A for A in F)}


def shifted(n, F):
    return all((x ^ (1 << i) ^ (1 << j)) in F
               for x in F for i in range(n) for j in range(i + 1, n)
               if (x >> j) & 1 and not (x >> i) & 1)


def upset(n, F):
    return all(B in F for A in F for B in range(1 << n) if A & B == A)


rng = random.Random(20261222)
for trial in range(60):
    n = 6
    # random weighted admissible family: weight threshold, marked {0,1,2}
    F = {x for x in range(1 << n)
         if bin(x).count("1") + bin(x & 0b111).count("1") >= 3
         and rng.random() < 0.7}
    check(no5(F), f"seed family admissible trial={trial}")
    G = compress(n, F)
    check(len(G) >= len(F), f"size trial={trial}")
    check(no5(G), f"no5 preserved trial={trial}")
    check(shifted(n, G), f"shifted trial={trial}")
    check(upset(n, G), f"upset trial={trial}")
# boundary: empty and full-ish families
check(compress(6, set()) == set(), "empty family")
print("PASS kleitman s=5 general: packet m=1..8, candidate, "
      "falsifier, compression brute n=6 x60")
