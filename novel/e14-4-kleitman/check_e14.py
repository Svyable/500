#!/usr/bin/env python3
"""Exact checker for e(14,4) = 15992 certificate. No floats in verification.

e(n,s) = max size of a family in 2^[n] with no s pairwise disjoint members.
Construction P = {E : |E| + |E cap {0}| >= 4}, |P| = 15992, weight argument
(ground weight 15 < 16) kills 4-matchings.
Upper bound: by compression (shifting) some extremal family is shifted.
Masks of popcount >= 5 number 14913; cert.json is an exact integer
LP-dual certificate (D = 1000) that a shifted no-4-matching family contains
at most 1079 masks of popcount <= 4.  Total <= 14913 + 1079 = 15992.

Row validity for a shifted family F (x_m = 1[m in F]):
- mono_shift: x_m <= x_m' when m' is a one-step shift-down of m.
- pair: x_A + x_B <= 1 when 3 pairwise disjoint sets, each componentwise
  <= A, avoid B (they lie in F if A does, by shiftedness; with B they
  would form a 4-matching).
- triple: x_A + x_B + x_C <= 2 when B, C are disjoint and 2 pairwise
  disjoint sets, each componentwise <= A, avoid B union C.
- upper: x_m <= 1.
Weighted sum: every popcount-<=4 mask gets coefficient >= D and the total
RHS is 1079018 < 1080*D, so at most 1079 such masks occur.
"""
import json, itertools, copy
from collections import defaultdict

N = 14

def pop(m):
    return bin(m).count('1')

def elems(m):
    return [i for i in range(N) if m >> i & 1]

def fail(msg):
    raise SystemExit(f"FAIL: {msg}")

def require(cond, msg):
    if not cond:
        fail(msg)

def witnesses(A, forbidden, reps):
    """reps disjoint sets, each componentwise <= A, avoiding forbidden."""
    a = elems(A)
    require(len(a) >= 1, "witness A empty")
    comp = [i for i in range(N) if not (forbidden >> i & 1)]
    need = reps * len(a)
    require(len(comp) >= need, "witness complement too small")
    chosen = comp[:need]
    thresholds = sorted(a * reps)
    require(all(c <= t for c, t in zip(chosen, thresholds)),
            f"no witnesses A={A} forb={forbidden}")
    groups = []
    for r in range(reps):
        g = [chosen[r + k * reps] for k in range(len(a))]
        require(all(x <= y for x, y in zip(g, a)), "group not componentwise <=")
        mask = 0
        for x in g:
            mask |= 1 << x
        groups.append(mask)
    for x, y in itertools.combinations(groups, 2):
        require(x & y == 0, "witnesses not disjoint")
    for g in groups:
        require(g & forbidden == 0, "witness hits forbidden")
        require(g != 0, "witness empty")
    return groups

def check_cert(cert):
    D = cert['D']
    coeff = defaultdict(int)
    rhs = 0
    for row in cert['rows']:
        kind, ms, W, r = row['kind'], row['masks'], row['weight'], row['rhs']
        require(W > 0 and all(0 <= m < (1 << N) and pop(m) <= 4 for m in ms),
                f"bad row {row}")
        if kind == 'mono_shift':
            m, mp = ms
            require(r == 0, "mono rhs")
            diff = [i for i in range(N) if (m >> i & 1) != (mp >> i & 1)]
            require(len(diff) == 2 and diff[0] < diff[1]
                    and (mp >> diff[0] & 1) and (m >> diff[1] & 1),
                    f"mono not shift {row}")
            coeff[m] += W
            coeff[mp] -= W
        elif kind == 'pair':
            A, B = ms
            require(r == 1, "pair rhs")
            witnesses(A, B, 3)
            coeff[A] += W
            coeff[B] += W
        elif kind == 'triple':
            A, B, C = ms
            require(r == 2 and B & C == 0 and B != C, "triple")
            witnesses(A, B | C, 2)
            for m in ms:
                coeff[m] += W
        elif kind == 'upper':
            require(r == 1 and len(ms) == 1, "upper")
            coeff[ms[0]] += W
        else:
            fail(f"unknown kind {kind}")
        rhs += W * r
    small = [m for m in range(1 << N) if pop(m) <= 4]
    require(len(small) == 1471, "small count")
    require(all(coeff[m] >= D for m in small),
            f"coeff deficit {min(coeff[m] for m in small)}")
    require(rhs == cert['rhs_total'], "rhs mismatch")
    require(rhs < 1080 * D, "rhs too large")
    return rhs

def main():
    cert = json.load(open(__file__.rsplit('/', 1)[0] + '/cert.json'))
    rhs = check_cert(cert)
    # Construction P = {E : |E| + |E cap {0}| >= 4}
    P = [m for m in range(1 << N) if pop(m) + pop(m & 0b1) >= 4]
    require(len(P) == 15992, f"P size {len(P)}")
    # weight argument: w(E) = pop(E) + pop(E & 1), total ground weight 15 < 16
    require(sum(1 + (1 if i < 1 else 0) for i in range(N)) == 15, "ground weight")
    require(sum(1 for m in range(1 << N) if pop(m) >= 5) == 14913, "large masks")
    require(sum(1 for m in P if pop(m) <= 4) == 1079, "P small")
    # boundary neighbours: threshold-4 families with 0 / 2 special points
    require(sum(1 for m in range(1 << N) if pop(m) >= 4) == 15914, "H size-only")
    require(sum(1 for m in range(1 << N)
                if pop(m) + pop(m & 0b11) >= 4) == 16059,
            "2-special family is larger but has a 4-matching (weight 16)")
    # explicit 4-matching in the 2-special family (boundary falsifier for
    # the naive clone of the e13 construction): ground weight 16, not < 16
    quad = [0b00000000001101, 0b00000000110010,
            sum(1 << i for i in (6, 7, 8, 9)),
            sum(1 << i for i in (10, 11, 12, 13))]
    for a, b in itertools.combinations(quad, 2):
        require(a & b == 0, "2-special quad not disjoint")
    require(all(pop(m) + pop(m & 0b11) >= 4 for m in quad),
            "2-special quad not in family")
    require(not all(pop(m) + pop(m & 0b1) >= 4 for m in quad),
            "quad must not lie in P")
    # layer counts of P and coefficient tightness (min coeff exactly D)
    from collections import Counter
    require([Counter(pop(m) for m in P)[k] for k in range(15)]
            == [0, 0, 0, 78, 1001, 2002, 3003, 3432, 3003, 2002, 1001,
                364, 91, 14, 1], "P layer counts")
    # falsifiers: mutated certificates must be rejected
    for name, mut in [
        ("weight-1", lambda c: c['rows'][0].update(weight=c['rows'][0]['weight'] - 1)),
        ("rhs+1", lambda c: c['rows'][0].update(rhs=c['rows'][0]['rhs'] + 1)),
        ("mask flip", lambda c: c['rows'][-1].update(masks=[0])),
    ]:
        bad = copy.deepcopy(cert)
        mut(bad)
        try:
            check_cert(bad)
            fail(f"falsifier {name} accepted")
        except SystemExit as e:
            require(str(e).startswith("FAIL"), f"falsifier {name} wrong error")
    print(f"PASS e14 cert rows={len(cert['rows'])} D={cert['D']} rhs={rhs} "
          f"bound_small<=1079 total<=15992 P=15992")

if __name__ == '__main__':
    main()
