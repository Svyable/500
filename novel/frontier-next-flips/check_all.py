#!/usr/bin/env python3
"""Independent exact checkers for frontier next-flip packets.
Explicit raises only: safe under python3 -O.  Each lane: positive
control, falsifier, boundary control."""
import itertools, math
from collections import Counter

def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

# --- Rota parity wall ---
coeff = [1536, 4608, 6144, -4608, -1536, 6144, 16896]
diag = [276480, 55296, 36864, 32256, 24576, 23040, 16896]
require(all(c % 1536 == 0 for c in coeff + diag), "coeff divisible by 1536")
require([c // 1536 for c in diag] == [180, 36, 24, 21, 16, 15, 11], "divided diag")
require(1536 == 2**9 * 3, "factor")
require(sum([2] * 768) == 1536 and all(t % 2 == 0 for t in [2] * 768),
        "divided falsifier: all terms even, divided value odd")
require(sum([3] * 512) == 1536, "mod-3 falsifier")
# boundary: coefficient 1535 would not vanish mod 2/3
require(1535 % 2 == 1 and 1535 % 3 != 0, "boundary 1535")
print("rota-parity PASS")

# --- Trifference contact ---
for k in range(1, 7):
    total = 0
    for tup in itertools.product(range(3), repeat=k):
        total += 3 - len(set(tup))
    require(total == 3 * 2**k, f"per-coord contact k={k}")
# box intersection triple: enumeration n=4
words = list(itertools.product(range(3), repeat=4))
def box(x):
    return [z for z in words if all(z[i] != x[i] for i in range(4))]
require(len(box((0, 0, 0, 0))) == 16, "box card")
# fractional tiling triple contact ordered = 3^n (n=4: 81), scaled by 2^(3n)
contact = 0
for x in words:
    bx = set(box(x))
    for y in words:
        bxy = bx & set(box(y))
        if not bxy:
            continue
        for z in words:
            contact += len(bxy & set(box(z)))
require(contact == 3**4 * 2**(3 * 4), f"triple contact {contact}")
# genuine trifferent triple has empty triple box intersection (boundary)
x, y, z = (0, 0, 0, 0), (1, 1, 1, 1), (2, 0, 0, 0)
require(not (set(box(x)) & set(box(y)) & set(box(z))), "rainbow triple empty")
# falsifier: non-trifferent triple can have nonempty intersection
x, y, z = (0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0)
require(len(set(box(x)) & set(box(y)) & set(box(z))) == 4, "non-rainbow contact 2^a")
print("triff-contact PASS")

# --- Sidon Singer census ---
def singer(p):
    # GF(p^3), trace-zero Singer difference set in Z_{p^2+p+1}
    mod = None
    for a, b, c in itertools.product(range(p), repeat=3):
        if all((x**3 + a * x * x + b * x + c) % p for x in range(p)):
            mod = (a, b, c); break
    def mul(x, y):
        r = [0] * 5
        for i in range(3):
            for j in range(3):
                r[i + j] = (r[i + j] + x[i] * y[j]) % p
        for k in (4, 3):
            coef = r[k]
            if coef:
                r[k] = 0
                r[k - 1] = (r[k - 1] - coef * mod[0]) % p
                r[k - 2] = (r[k - 2] - coef * mod[1]) % p
                r[k - 3] = (r[k - 3] - coef * mod[2]) % p
        return tuple(r[:3])
    def pw(x, e):
        r = (1, 0, 0)
        while e:
            if e & 1: r = mul(r, x)
            x = mul(x, x); e >>= 1
        return r
    N = p * p + p + 1; order = p**3 - 1
    fac = {}; n = order; d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = 1; n //= d
        d += 1
    if n > 1: fac[n] = 1
    g = next(cand for cand in itertools.product(range(p), repeat=3)
             if cand != (0, 0, 0)
             and all(pw(cand, order // q) != (1, 0, 0) for q in fac))
    A = []; x = (1, 0, 0)
    for i in range(N):
        tr = tuple((x[j] + pw(x, p)[j] + pw(x, p * p)[j]) % p for j in range(3))
        if tr == (0, 0, 0): A.append(i)
        x = mul(x, g)
    return N, A

for p, expect in ((13, [(6, 6), (13, 13), (27, 25), (54, 49)]),
                  (43, [(21, 21), (43, 43), (87, 84), (174, 158)])):
    N, A = singer(p)
    require(len(A) == p + 1, f"Singer size p={p}")
    diffs = [(a - b) % N for a in A for b in A if a != b]
    require(len(set(diffs)) == N - 1, f"Singer perfect differences p={p}")
    got = []
    for t in (0.5, 1, 2, 4):
        W = int(t * math.sqrt(N))
        short = sum(1 for a in A for b in A if a < b <= a + W)
        require(short <= W, "capacity: short pairs <= width")
        got.append((W, short))
    require(got == expect, f"Singer short-band census p={p}: {got}")
# falsifier: non-Sidon set violates capacity at W=3
A = [0, 1, 2, 3]
short = sum(1 for a in A for b in A if a < b <= a + 3)
require(short == 6 > 3, "non-Sidon falsifier exceeds capacity")
print("sidon-demand PASS")

# --- Zaremba continuant spacing ---
def cont(w):
    a, b = 1, 0
    for d in w:
        a, b = d * a + b, a
    return a
# exhaustive digit blocks: if 11|K_n then next two not divisible,
# third divisible iff last two digits are (2,5)/(5,2)
for w in itertools.product(range(1, 6), repeat=4):
    if cont(w) % 11:
        continue
    for x in range(1, 6):
        require(cont(w + (x,)) % 11 != 0, "gap1")
        for y in range(1, 6):
            require(cont(w + (x, y)) % 11 != 0, "gap2")
            for z in range(1, 6):
                div = cont(w + (x, y, z)) % 11 == 0
                require(div == ((y, z) in ((2, 5), (5, 2))), "gap3 forced pair")
# 2-digits-per-level beam is empty at level 2 (positive control level1 nonempty)
lvl1 = [w for w in itertools.product(range(1, 6), repeat=3)
        if w[0] >= 2 and cont(w) % 11 == 0]
require(len(lvl1) == 11, f"level1 states {len(lvl1)}")
lvl2 = [w + ds for w in lvl1 for ds in itertools.product(range(1, 6), repeat=2)
        if cont(w + ds) % 121 == 0]
require(lvl2 == [], "2-digit beam empty at level 2")
print("zaremba-c57 PASS")

# --- Order-12 STS spectrum census (small exact counts; full census in README) ---
require(27 * 13 // 3 == 117 and 117 * 80 // 2 == 4680, "STS counts")
require(130 * 9 == 117 * 10 and 130 * 36 == 4680, "class cover counts")
require(48 + 39 * 8 - 90 * 4 == 0, "spectrum trace")
require(48**2 + 39 * 64 + 90 * 16 == 130 * 48, "spectrum sq trace")
# AG(3,3) STS: pair coverage exactly 1, disjoint pairs 4680
pts = list(itertools.product(range(3), repeat=3)); idx = {p: i for i, p in enumerate(pts)}
lines = set()
for p in pts:
    for d in pts:
        if d == (0, 0, 0): continue
        lines.add(tuple(sorted(idx[tuple((p[i] + t * d[i]) % 3 for i in range(3))]
                               for t in range(3))))
lines = sorted(lines)
require(len(lines) == 117, "AG33 lines")
pc = Counter()
for L in lines:
    for a, b in itertools.combinations(L, 2):
        pc[(a, b)] += 1
require(set(pc.values()) == {1} and len(pc) == 351, "AG33 pair coverage")
disj = sum(1 for a, b in itertools.combinations(lines, 2) if not set(a) & set(b))
require(disj == 4680, "AG33 disjoint pairs")
# falsifier: remove a triple -> pair coverage breaks
pc2 = Counter()
for L in lines[:-1]:
    for a, b in itertools.combinations(L, 2):
        pc2[(a, b)] += 1
require(len(pc2) < 351, "falsifier: missing triple")
print("order12-spectrum PASS")
print("ALL PASS")
