#!/usr/bin/env python3
"""Erdos 241 White-cap checker (exact rationals only).

Green's p: gamma(p) = 2/S^3, S = sum_{r>=1} |amp r|^(4/3).
Upper S: landed finite r<=60 bound 2407577/10^6 (GreenGamma.finite_sum_le)
+ exact term bounds r=61..100 (Aupper^4 <= q^3, q at 10^-7)
+ tail pairs k>=50 <= (105/100)*(3/5)/656 (656^3 <= 49^5).
=> S <= 2.4097135, gamma >= 14293/100000 = 0.14293 > 1429/10000 (#424).
Lower S: exact term bounds r<=60 (q^3 <= Alower^4) sum to 24074458/10^7,
tail nonnegative => gamma <= 1434/10000 = 0.1434 < 0.149272132 (White
threshold) and < 0.15.  So Green's p provably cannot supply the White
ledger via gamma <= gamma(p); a different test function (White 2024,
Canad. Math. Bull. 67, via inf ||f*f||_2^2) is the exact wall.
Direction: gamma lower needs S upper; gamma cap needs S lower.  Decimal
14294/100000 is NOT certified by this S bound (falsifier); cap
1433/10000 is NOT certified by finite-60 lower sum alone (falsifier).
"""
from fractions import Fraction as F

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def Aup(r):
    return (F(774040,100000)/r**3 - F(627410,100000)/r**5) if r % 2 else \
           (F(405285,100000)/r**2 - F(985533,100000)/r**4)
def Alow(r):
    return (F(774036,100000)/r**3 - F(627412,100000)/r**5) if r % 2 else \
           (F(405284,100000)/r**2 - F(985536,100000)/r**4)

UP = {61:12,62:1073,63:10,64:986,65:9,66:908,67:8,68:839,69:7,70:776,
71:7,72:720,73:6,74:670,75:5,76:624,77:5,78:582,79:4,80:544,81:4,82:509,
83:4,84:478,85:3,86:449,87:3,88:422,89:3,90:398,91:3,92:375,93:3,94:354,
95:2,96:335,97:2,98:317,99:2,100:300}
LOW = {1:16657382,2:2920239,3:1666778,4:1286448,5:234449,6:495197,7:62368,
8:239704,9:23026,10:134717,11:10364,12:83688,13:5326,14:55818,15:3009,
16:39249,17:1826,18:28746,19:1171,20:21747,21:785,22:16890,23:546,
24:13407,25:391,26:10839,27:287,28:8901,29:216,30:7409,31:165,32:6240,
33:128,34:5311,35:101,36:4561,37:81,38:3950,39:66,40:3445,41:54,42:3026,
43:44,44:2673,45:37,46:2374,47:31,48:2120,49:26,50:1901,51:22,52:1713,
53:19,54:1549,55:16,56:1406,57:14,58:1280,59:12,60:1170}

# positive controls: every term certificate exact
for r, q in UP.items():
    check(Aup(r) > 0 and Aup(r)**4 <= F(q, 10**7)**3, f"upper term r={r}")
for r, q in LOW.items():
    check(Alow(r) > 0 and F(q, 10**7)**3 <= Alow(r)**4, f"lower term r={r}")
check(sum(UP.values()) == 11761, "upper r61..100 sum")
check(sum(LOW.values()) == 24074458, "lower r<=60 sum")
check(656**3 <= 49**5, "656 <= 49^(5/3) tail integral constant")
S_UP = F(2407577, 10**6) + F(11761, 10**7) + F(105,100)*F(3,5)/656
S_LO = F(24074458, 10**7)
GAMMA = F(14293, 100000); CAP = F(1434, 10000)
WHITE = F(149272132, 10**9)
check(S_UP**3 * GAMMA <= 2, "gamma(p) >= 14293/100000 certified")
check(GAMMA > F(1429, 10000), "strictly improves #424 1429/10000")
check(S_LO**3 * CAP >= 2, "gamma(p) <= 1434/10000 cap certified")
check(CAP < WHITE, "cap below White threshold")
check(WHITE - CAP == F(5872132, 10**9), "exact White-cap gap 0.005872132")
c = (1 + GAMMA) / 2
check(c == F(114293, 200000) and c > F(11429, 20000), "c = 114293/200000 improves")
check(F(4)/(1+GAMMA) == F(400000, 114293) < F(40000, 11429), "cube improves")
# falsifiers: next steps / White / 0.15 not certified; perturbed weights rejected
check(S_UP**3 * F(14294, 100000) > 2, "14294/100000 NOT certified by S_UP")
check(S_LO**3 * F(1433, 10000) < 2, "cap 1433/10000 NOT certified by S_LO")
check(S_LO**3 * F(15, 100) >= 2 and CAP < F(15, 100), "gamma=0.15 exceeds cap")
check(not (F(LOW[1]+10000, 10**7)**3 <= Alow(1)**4), "perturbed lower weight rejected")
check(not (Aup(62)**4 <= F(UP[62]-100, 10**7)**3), "perturbed upper weight rejected")
# boundary controls
check((1 + WHITE)/2 == F(574636066, 10**9), "White gamma boundary gives White c")
check(S_LO < S_UP, "bracket nonempty direction S_LO < S_UP")
check(GAMMA < CAP, "gamma bracket [14293/100000, 1434/10000] nonempty")
print(f"PASS check_white_cap: gamma(p) in [14293/100000, 1434/10000] exact, "
      f"c=114293/200000, cube=400000/114293; cap below White by 0.005872132; "
      f"0.15 falsified for Green p")
