"""Independent exact checkers for the three cook3 packets.
Explicit raises only (survives python3 -O). No Lean code is reused."""
import itertools
import math
import random
from fractions import Fraction


def check(cond, what):
    if not cond:
        raise ValueError(what)


# ---------- Sidon: pair-location reduction ----------
def pair_lags(A):
    return [y - x for i, x in enumerate(A) for y in A[i + 1:]]


def is_sidon(A):
    lags = pair_lags(A)
    return len(lags) == len(set(lags))


def owner_count(A, lo, hi, W):
    return sum(1 for x in A if lo <= x < hi for y in A if x < y <= x + W)


def sidon_checks():
    H1, H2 = [0, 1, 4, 10, 12, 17], [0, 1, 8, 11, 13, 17]
    check(is_sidon(H1) and is_sidon(H2), "homometric pair must be Sidon")
    check(sorted(pair_lags(H1)) == sorted(pair_lags(H2)),
          "homometric lag multisets equal (pooled blind)")
    check(owner_count(H1, 0, 6, 6) == 4, "H1 owner count 4")
    check(owner_count(H2, 0, 6, 6) == 1, "H2 owner count 1 (separated)")
    # Lag-filled control, pooled occupied unchanged, rejected; boundary passes.
    ctrl = [0, 1, 2, 3, 20, 21, 22, 23]
    short = [d for d in pair_lags(ctrl) if d <= 3]
    check(sorted(set(short)) == [1, 2, 3], "control pooled occupied {1,2,3}")
    check(len(short) == 12 and len(short) > 3, "control pairs 12 > W=3 rejected")
    check(not is_sidon(ctrl), "control is non-Sidon (falsifier)")
    bnd = [0, 1, 3]
    check(is_sidon(bnd), "boundary set Sidon")
    check(len([d for d in pair_lags(bnd) if d <= 3]) == 3,
          "boundary equality pairs = W passes")
    # Weight retirement, brute force small excesses/weights.
    for E1, E2 in itertools.product(range(-3, 4), repeat=2):
        weighted = any(t * E1 + p * E2 > 0
                       for t in range(5) for p in range(5))
        check(weighted == (E1 > 0 or E2 > 0),
              f"weight retirement at {(E1, E2)}")
    # Lag-filled iff, brute force.
    for o, e, w in itertools.product(range(8), repeat=3):
        if o <= w:
            check((w < o + e) == (w - o < e), f"lagfilled iff {(o,e,w)}")
    # Greedy Sidon positive control: band capacity holds.
    A, lags = [], set()
    for x in range(500):
        new = [x - a for a in A]
        if all(d not in lags for d in new):
            A.append(x)
            lags.update(new)
    check(is_sidon(A), "greedy Sidon")
    for W in (10, 50, 100):
        pairs = len([d for d in pair_lags(A) if d <= W])
        check(pairs <= W, f"greedy band capacity W={W}: {pairs} <= {W}")
    print(f"sidon: homometric separated 4 vs 1; control 12>3 rejected, "
          f"pooled {{1,2,3}} unchanged; boundary equality passes; "
          f"greedy |A|={len(A)} band capacity holds")


# ---------- Plane 12: residual stability ----------
def plane12_checks():
    # Entrywise stability + sharpness, exhaustive small D.
    for D in range(1, 41):
        for a in range(D + 1):
            check(D * min(a, D - a) <= 2 * a * (D - a),
                  f"entry stability D={D} a={a}")
            if a * (D - a) == 0:
                check(a in (0, D), "collapse endpoint")
    check(10 * 5 == 2 * 5 * 5, "sharp at a=D/2")
    # Falsifier: a > D breaks the statement form (distance negative side).
    check(not (10 * min(11, 10 - 11) <= 2 * 11 * (10 - 11)),
          "a>D falsifier must fail")
    # Uniform fractional control x=1/10 on 130x40: row/col sums right,
    # Gram off-diagonal 13/10 != 1, defect delta = 520 - 52 = 468,
    # rounding distance 520 <= 2*468.
    x = Fraction(1, 10)
    check(40 * x == 4 and 130 * x == 13, "uniform row/col sums")
    check(130 * x * x == Fraction(13, 10) != 1, "uniform Gram fails by 3/10")
    delta = 520 - 5200 * x * x
    check(delta == 468, "uniform defect 468")
    check(5200 * min(x, 1 - x) == 520 <= 2 * delta, "uniform stability")
    # Random scaled matrices: list stability + Markov.
    rng = random.Random(320)
    for D in (2, 3, 10, 97):
        xs = [rng.randrange(D + 1) for _ in range(5200)]
        sd = sum(min(a, D - a) for a in xs)
        sf = sum(a * (D - a) for a in xs)
        check(D * sd <= 2 * sf, f"list stability D={D}")
        for t in (0, 1, D // 3):
            far = sum(1 for a in xs if min(a, D - a) > t)
            check(t * far <= sd, f"Markov D={D} t={t}")
    # Near-integral: defect below threshold rounds row sums exactly.
    # Integral row (four 1s) perturbed by eps=1/100 on two entries:
    row = [Fraction(99, 100), Fraction(1, 100)] + [Fraction(1)] * 3 \
        + [Fraction(0)] * 35
    check(sum(row) == 4, "perturbed row sum 4")
    dist = sum(min(v, 1 - v) for v in row)
    check(dist == Fraction(2, 100) < Fraction(1, 2),
          "row rounding distance < 1/2 forces rounded sum 4")
    print("plane12: entry stability exhaustive D<=40, sharp at D/2; "
          "uniform Gram 13/10!=1 defect 468; list+Markov on 5200 entries")


# ---------- Zaremba: odd reduction + offset + fold wall ----------
def continuant(word):
    a, q = 0, 1
    for d in reversed(word):
        a, q = q, d * q + a
    return a, q


def fold(word):
    return word[:-1] + [word[-1] + 1, word[-1] - 1] + word[-2::-1]


SEEDS = {
    1: [3, 1, 2],
    3: [3, 1, 1, 2, 2, 1, 4, 1, 3],
    5: [3, 2, 3, 1, 3, 5, 4, 1, 1, 3, 2, 3],
    7: [4, 2, 3, 3, 1, 1, 2, 1, 1, 1, 3, 1, 3, 1, 1, 2, 3, 1, 1, 1, 1, 1, 2],
    9: [2, 3, 3, 1, 2, 2, 4, 1, 1, 5, 2, 4, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 5,
        1, 1, 4, 2],
}


def zaremba_checks():
    for c, w in SEEDS.items():
        check(max(w) <= 5 and 2 <= w[0] <= 4 and 2 <= w[-1] <= 4,
              f"seed c={c} digits/endpoints")
        a, q = continuant(w)
        check(q == 11 ** c and math.gcd(a, q) == 1, f"seed c={c} denom")
        w2 = fold(w)
        a2, q2 = continuant(w2)
        check(q2 == 11 ** (2 * c) and max(w2) <= 5,
              f"doubling fold c={c} -> {2*c}")
        check(2 <= w2[0] <= 4 and 2 <= w2[-1] <= 4, "fold endpoints stable")
    # Odd reduction arithmetic: every n = odd * 2^j.
    for n in range(1, 500):
        c, j = n, 0
        while c % 2 == 0:
            c //= 2
            j += 1
        check(c % 2 == 1 and c * 2 ** j == n, f"odd part of {n}")
    # Seed-offset identity: landing on 11^(2n+1) forces offset form.
    for n in range(0, 4):
        for m in range(1, 6):
            for u in range(1, 12):
                if m * u >= 11:
                    continue
                offset = 11 ** n * (11 - m * u)
                total = 11 ** n * (m * u * 11 ** n + offset)
                check(total == 11 ** (2 * n + 1), "offset lands exactly")
                check(offset % 11 ** n == 0, "offset divisible by 11^n")
    # Falsifiers: m*u >= 11 with positive offset overshoots; digit 10.
    check(11 ** 3 * (11 * 11 ** 3 + 1) > 11 ** 7, "overshoot falsifier")
    check(11 - 1 == 10 > 5 and 6 - 1 <= 5 and 7 - 1 > 5,
          "fold wall z=11 digit 10, boundary z=6")
    print("zaremba: seeds c=1,3,5,7,9 verified + doubling fold; "
          "odd-part decomposition n<500; offset identity/overshoot; "
          "fold wall digit 10")


if __name__ == "__main__":
    sidon_checks()
    plane12_checks()
    zaremba_checks()
    print("ALL CHECKS PASSED")
