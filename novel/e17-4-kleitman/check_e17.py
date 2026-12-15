#!/usr/bin/env python3
"""Exact checker for e(17,4) = 128888 certificate. No floats in verification.

e(n,s) = max size of a family in 2^[n] with no s pairwise disjoint members.
Construction P = {E : |E| + |E cap {0,1}| >= 5}, |P| = 128888, weight
argument (ground weight 19 < 20) kills 4-matchings.
Upper bound: by compression (shifting) some extremal family is shifted.
Masks of popcount >= 6 number 121670; cert.json is an exact integer
LP-dual certificate (D = 1000) that a shifted no-4-matching family contains
at most 7218 masks of popcount <= 5.  Total <= 121670 + 7218 = 128888.

Row validity for a shifted family F (x_m = 1[m in F]):
- mono_shift: x_m <= x_m' when m' is a one-step shift-down of m.
- pair: x_A + x_B <= 1 when 3 pairwise disjoint sets, each componentwise
  <= A, avoid B (they lie in F if A does, by shiftedness; with B they
  would form a 4-matching).
- pair22: x_A + x_B <= 1 when 2 disjoint componentwise shadows of A and
  2 of B are pairwise disjoint.
- triple: x_A + x_B + x_C <= 2 when B, C are disjoint and 2 pairwise
  disjoint sets, each componentwise <= A, avoid B union C.
- quad: sum of 4 pairwise disjoint masks <= 3.
- zero: x_A <= 0 when A = {a_0<...} has a_j >= 4j+3 for all j
  (4 disjoint shadows {4j+r : j} componentwise <= A).
- upper: x_m <= 1.
Weighted sum: every popcount-<=5 mask gets coefficient >= D and the total
RHS is 7218676 < 7219*D, so at most 7218 such masks occur.
"""
import json, itertools, copy
from collections import defaultdict, Counter

N = 17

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

def witnesses22(A, B):
    """2 shadows of A and 2 of B, pairwise disjoint, via slot assignment."""
    a, b = elems(A), elems(B)
    require(a and b, "pair22 empty trigger")
    slots = []
    for trig, el in ((0, a), (1, b)):
        for copy_ in range(2):
            for j, t in enumerate(el):
                slots.append((t, trig, copy_, j))
    slots.sort()
    require(len(slots) <= N, "pair22 too many slots")
    shadows = [[[], []], [[], []]]
    for i, (t, trig, copy_, j) in enumerate(slots):
        require(i <= t, f"pair22 slot condition fails A={A} B={B}")
        shadows[trig][copy_].append(i)
    out = []
    for trig, el in ((0, a), (1, b)):
        for copy_ in range(2):
            g = sorted(shadows[trig][copy_])
            require(len(g) == len(el) and all(x <= y for x, y in zip(g, el)),
                    "pair22 shadow not componentwise <=")
            mask = 0
            for x in g:
                mask |= 1 << x
            require(mask != 0, "pair22 shadow empty")
            out.append(mask)
    for x, y in itertools.combinations(out, 2):
        require(x & y == 0, "pair22 shadows not disjoint")
    return out

def check_cert(cert):
    D = cert['D']
    coeff = defaultdict(int)
    rhs = 0
    for row in cert['rows']:
        kind, ms, W, r = row['kind'], row['masks'], row['weight'], row['rhs']
        require(W > 0 and all(0 <= m < (1 << N) and pop(m) <= 5 for m in ms),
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
            require(r == 1 and A != B, "pair rhs/distinct")
            witnesses(A, B, 3)
            coeff[A] += W
            coeff[B] += W
        elif kind == 'pair22':
            A, B = ms
            require(r == 1 and A != B, "pair22 rhs/distinct")
            witnesses22(A, B)
            coeff[A] += W
            coeff[B] += W
        elif kind == 'triple':
            A, B, C = ms
            require(r == 2 and B & C == 0 and len({A, B, C}) == 3, "triple")
            witnesses(A, B | C, 2)
            for m in ms:
                coeff[m] += W
        elif kind == 'quad':
            require(r == 3 and len(set(ms)) == 4, "quad")
            for x, y in itertools.combinations(ms, 2):
                require(x & y == 0, "quad not disjoint")
            for m in ms:
                coeff[m] += W
        elif kind == 'zero':
            A, = ms
            require(r == 0 and A != 0, "zero rhs")
            require(all(t >= 4 * j + 3 for j, t in enumerate(elems(A))),
                    f"zero condition fails {row}")
            # explicit shadows
            for rr in range(4):
                sh = [4 * j + rr for j in range(pop(A))]
                require(all(x <= y for x, y in zip(sh, elems(A))),
                        "zero shadow not componentwise <=")
            coeff[A] += W
        elif kind == 'upper':
            require(r == 1 and len(ms) == 1, "upper")
            coeff[ms[0]] += W
        else:
            fail(f"unknown kind {kind}")
        rhs += W * r
    small = [m for m in range(1 << N) if pop(m) <= 5]
    require(len(small) == 9402, "small count")
    require(all(coeff[m] >= D for m in small),
            f"coeff deficit {min(coeff[m] for m in small)}")
    require(rhs == cert['rhs_total'], "rhs mismatch")
    require(rhs < 7219 * D, "rhs too large")
    return rhs

def main():
    cert = json.load(open(__file__.rsplit('/', 1)[0] + '/cert.json'))
    rhs = check_cert(cert)
    # Construction P = {E : |E| + |E cap {0,1}| >= 5}
    P = [m for m in range(1 << N) if pop(m) + pop(m & 0b11) >= 5]
    require(len(P) == 128888, f"P size {len(P)}")
    require(sum(1 + (1 if i < 2 else 0) for i in range(N)) == 19,
            "ground weight")
    require(sum(1 for m in range(1 << N) if pop(m) >= 6) == 121670,
            "large masks")
    require(sum(1 for m in P if pop(m) <= 5) == 7218, "P small")
    # candidate neighbours H^k (k=0..4) and P: P wins by 120
    H = []
    for k in range(5):
        a = 15 - k
        A = (1 << a) - 1
        H.append(sum(1 for m in range(1 << N)
                     if k * pop(m) + pop(m & A) >= 4 * (k + 1)))
    require(H == [128768, 128768, 128560, 128352, 128188], f"H sizes {H}")
    require(len(P) - max(H) == 120, "P margin over H")
    # boundary falsifier: B={0,1,2}, threshold 5 family is larger (129280)
    # but ground weight 20 = 4*5 and it contains a 4-matching.
    require(sum(1 for m in range(1 << N) if pop(m) + pop(m & 0b111) >= 5)
            == 129280, "3-special family size")
    quad = [sum(1 << i for i in s) for s in
            [(0, 3, 4, 5), (1, 6, 7, 8), (2, 9, 10, 11), (12, 13, 14, 15, 16)]]
    for x, y in itertools.combinations(quad, 2):
        require(x & y == 0, "3-special quad not disjoint")
    require(all(pop(m) + pop(m & 0b111) >= 5 for m in quad),
            "3-special quad not in family")
    require(not all(pop(m) + pop(m & 0b11) >= 5 for m in quad),
            "quad must not lie in P")
    # layer counts of P
    require([Counter(pop(m) for m in P)[k] for k in range(18)]
            == [0, 0, 0, 15, 1015, 6188, 12376, 19448, 24310, 24310,
                19448, 12376, 6188, 2380, 680, 136, 17, 1],
            "P layer counts")
    # falsifiers: mutated certificates must be rejected
    for name, mut in [
        ("weight-1", lambda c: c['rows'][0].update(
            weight=c['rows'][0]['weight'] - 1)),
        ("rhs+1", lambda c: c['rows'][0].update(rhs=c['rows'][0]['rhs'] + 1)),
        ("mask flip", lambda c: c['rows'][-1].update(masks=[0])),
        ("drop row", lambda c: c['rows'].pop(100)),
    ]:
        bad = copy.deepcopy(cert)
        mut(bad)
        try:
            check_cert(bad)
            fail(f"falsifier {name} accepted")
        except SystemExit as e:
            require(str(e).startswith("FAIL"), f"falsifier {name} wrong error")
    kinds = Counter(r['kind'] for r in cert['rows'])
    print(f"PASS e17 cert rows={len(cert['rows'])} kinds={dict(kinds)} "
          f"D={cert['D']} rhs={rhs} bound_small<=7218 total<=128888 P=128888")

if __name__ == '__main__':
    main()
