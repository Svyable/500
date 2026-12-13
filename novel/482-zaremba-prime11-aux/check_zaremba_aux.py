#!/usr/bin/env python3
"""Independent exact checker for the Zaremba prime-11 auxiliary-seed lane.

Labels: computational (exact big-int replay). Guards are explicit raises so
they survive `python3 -O`. Positive controls, falsifiers (digit-10 wall,
broken link, opposite-sign pair), and boundary controls (F6 vs F7) included.
Finite search results are finite: they are not a proof for all n.
"""
import math
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def cf(a, q):
    w = []
    x, y = q, a
    while y:
        d, r = divmod(x, y)
        w.append(d)
        x, y = y, r
    return w


def mat(w):
    m11, m12, m21, m22 = 1, 0, 0, 1
    for d in w:
        m11, m12, m21, m22 = d * m11 + m12, m11, d * m21 + m22, m21
    return m11, m12, m21, m22  # q, r, a, s


def frac_of_word(w):
    x = Fraction(0)
    for d in reversed(w):
        x = Fraction(1, d + x)
    return x


def fold_z(w, z):
    raw = list(w) + [z - 1, 1, w[-1] - 1] + list(reversed(w[:-1]))
    out = []
    for d in raw:
        if d == 0:
            out.append(0)
        elif out and out[-1] == 0:
            out.pop()
            out[-1] += d
        else:
            out.append(d)
    return out


# Prior lane seed table (odd c <= 23), re-verified from scratch here.
SEEDS = {
    1: 3, 3: 566, 5: 70072, 7: 7433906, 9: 507280266,
    11: 77404096771, 13: 7745875387443, 15: 1918533037593609,
    17: 232738512844008143, 19: 23592162667809459473,
    21: 2052016251916116468460, 23: 247740115122537907530814,
}


def main():
    print("== seeds: S1 bound-5 witnesses for 11^c, odd c <= 23 ==")
    words = {}
    for c, a in sorted(SEEDS.items()):
        q = 11 ** c
        check(0 < a < q and math.gcd(a, q) == 1, f"seed c={c} coprime")
        w = cf(a, q)
        words[c] = w
        check(max(w) <= 5, f"seed c={c} bound")
        check(2 <= w[0] <= 4 and 2 <= w[-1] <= 4, f"seed c={c} S1 ends")
        check(mat(w)[0] == q, f"seed c={c} continuant")
        # determinant sign
        qq, r, aa, s = mat(w)
        check(qq * s - r * aa == (-1) ** len(w), f"seed c={c} det")
    print(f"{len(SEEDS)} seeds verified; odd part <= 23 towers via F1 (prior lane)")

    print("== fold wall: boundary F6 ok, F7 digit 6, F11 digit 10 (falsifier) ==")
    w = words[3]
    check(max(fold_z(w, 6)) <= 5, "F6 preserves bound 5")
    check(max(fold_z(w, 7)) == 6, "F7 introduces digit 6")
    fw = fold_z(words[1], 11)
    check(fw[len(words[1])] == 10, "F11 middle digit is 10")
    check(frac_of_word(fw).denominator == 11 * 11 ** 2, "F11 denominator")
    print("wall digit 10 > 5 confirmed; z=6 is the boundary")

    print("== extraction link fires one-off (u,m,sigma), m*u+sigma=11 ==")
    params = [(2, 5, 1), (3, 3, 2), (5, 2, 1), (7, 1, 4), (9, 1, 2), (4, 2, 3)]
    total_links = 0
    for (u, m, sigma) in params:
        check(m * u + sigma == 11, "param equation")
        for n in range(1, 4):
            T = 11 ** n
            pure = []
            for a in range(1, T):
                if math.gcd(a, T) != 1:
                    continue
                wp = cf(a, T)
                if max(wp) <= 5:
                    pure.append((wp, mat(wp)[1]))
            links = 0
            for a in range(1, u * T):
                if math.gcd(a, u * T) != 1:
                    continue
                wa = cf(a, u * T)
                if max(wa) > 5 or wa[0] < 2:
                    continue
                r_aux = mat(wa)[1]
                for (wp, r_pure) in pure:
                    if r_aux + u * r_pure == sigma * T:
                        links += 1
                        concat = wp + [m] + list(reversed(wa))
                        check(max(concat) <= 5, "concat bound 5")
                        check(mat(concat)[0] == 11 * T * T,
                              "concat denominator 11*T^2")
                        check(mat(concat)[0] == 11 ** (2 * n + 1),
                              "concat denominator 11^(2n+1)")
            total_links += links
            print(f"u={u} m={m} sigma={sigma} n={n}: {links} linked pairs, "
                  f"each concatenates to bound-5 word for 11^{2*n+1}")
    check(total_links > 0, "at least one extraction link exists")
    # falsifier: break the link by one digit change -> denominator not pure
    wp, wa = [3, 1, 3, 1, 1, 3], [5, 5, 2, 1, 1, 2]
    good = wp + [3] + list(reversed(wa))
    bad = wp + [3] + list(reversed([5, 5, 2, 1, 1, 3]))
    check(mat(good)[0] == 11 ** 5, "example link denominator 11^5")
    check(mat(bad)[0] != 11 ** 5, "broken link falsifier")
    print("broken-link falsifier correctly rejected")

    print("== pair invariant is empty: exhaustive search n<=3 ==")
    for (u, m, sigma) in params:
        for n in range(1, 4):
            T = 11 ** n
            aux = []
            for a in range(1, u * T):
                if math.gcd(a, u * T) != 1:
                    continue
                wa = cf(a, u * T)
                if max(wa) <= 5 and wa[0] >= 2:
                    q, r, aa, s = mat(wa)
                    aux.append((aa, r, (-1) ** len(wa)))
            pairs = [(A, B) for A in aux for B in aux
                     if A[0] + B[0] == sigma * T and A[1] + B[1] == sigma * T]
            opp = [p for p in pairs if p[0][2] + p[1][2] == 0]
            check(len(opp) == 0, f"opposite-sign pair must not exist u={u} n={n}")
            print(f"u={u} sigma={sigma} n={n}: aux={len(aux)} "
                  f"sum-pairs={len(pairs)} opposite-sign={len(opp)}")

    print("== pair sign obstruction, brute force mod 11 ==")
    # a+a' = r+r' = 0 mod 11, q=q'=0 mod 11, det signs eps,eps':
    # -r*a = eps, -r'*a' = eps' (mod 11) forces eps = eps'.
    seen = 0
    for a in range(11):
        for r in range(11):
            for ap in range(11):
                for rp in range(11):
                    if (a + ap) % 11 or (r + rp) % 11:
                        continue
                    eps = (-r * a) % 11
                    epsp = (-rp * ap) % 11
                    if eps in (1, 10) and epsp in (1, 10):
                        seen += 1
                        check(eps == epsp, "mod-11 sign forcing")
    check(seen > 0, "mod-11 brute force nonempty")
    print(f"mod-11 sign forcing verified on {seen} residue tuples; "
          "opposite signs impossible")

    print("== triple obstruction arithmetic: r' = u*rPure, u | q' = u*T ==")
    for u in range(2, 12):
        for T in (11, 121, 1331):
            for r_pure in (1, 34, 100):
                r_prime = u * r_pure
                check(math.gcd(r_prime, u * T) >= u,
                      "common divisor at least u > 1, contradicting det +-1")
    print("u > 1 divides both r' and q': determinant +-1 impossible")

    print("ALL PASS")


if __name__ == "__main__":
    main()
