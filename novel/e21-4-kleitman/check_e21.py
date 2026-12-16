#!/usr/bin/env python3
"""Exact checker for the e(21,4) shifted-LP dual certificate.

EXACT label for what this verifies, and no more: cert.json is an
integer (D = 1000) LP-dual certificate that a shifted no-4-matching
family on [21] contains at most 63,156 masks of popcount <= 6.
No floats anywhere in the verification; every row is re-validated
by explicit shadow witnesses and every coefficient is recomputed
in integer arithmetic.

This is NOT yet a Lean proof and NOT a claim that e(21,4) is
solved in this repo: e(21,4) = 2,078,148 remains CANDIDATE until
the Lean bridge (compression + this certificate kernel-checked,
cloning novel/e17-4-kleitman) lands.  What changed: the shifted-LP
optimum is no longer merely COMPUTATIONAL (float IPM, t5_triple.py
in novel/kleitman-general-m); it is certified exactly by the
integer dual below.  No novelty/priority claim (specialist audit
for e(13,4)/e(17,4)/e(21,4) still owed).

e(n,s) = max size of a family in 2^[n] with no s pairwise disjoint
members.  Construction P = {E : |E| + |E cap {0,1}| >= 6},
|P| = 2,078,148, weight argument (ground weight 23 < 24) kills
4-matchings.  Masks of popcount >= 7 number 2,014,992; the cert
bounds popcount-<=6 masks in a shifted family by 63,156, and
2,014,992 + 63,156 = 2,078,148 = |P| (P-small = 63,156).

Row validity for a shifted family F (x_m = 1[m in F]):
- mono_shift: x_m <= x_m' when m' is a one-step shift-down of m.
- pair: x_A + x_B <= 1 when 3 pairwise disjoint sets, each
  componentwise <= A, avoid B (they lie in F if A does, by
  shiftedness; with B they would form a 4-matching).
- pair22: x_A + x_B <= 1 when 2 disjoint componentwise shadows
  of A and 2 of B are pairwise disjoint.
- triple: x_A + x_B + x_C <= 2 when B, C are disjoint and 2
  pairwise disjoint sets, each componentwise <= A, avoid B | C.
- zero: x_A <= 0 when A = {a_0<...} has a_j >= 4j+3 for all j
  (4 disjoint shadows {4j+r : j} componentwise <= A).
- upper: x_m <= 1.
Weighted sum: every popcount-<=6 mask gets coefficient >= D and
the total RHS is 63,156,031 < 63,157*D, so at most 63,156 such
masks occur in any shifted no-4-matching family.

Controls: positive (cert verifies; P counts; ground weight),
falsifier (mutated certs rejected: weight-1, rhs+1, mask flip,
dropped row, D+1, invalid triple row), boundary (coeff minimum
exactly D; rhs excess over 63156*D is 31, i.e. 969 units of
slack under the 63157*D ceiling; one extra special point breaks
the weight bound).  Explicit raises only; safe under python3 -O.
"""
import json, itertools, copy, os
from collections import defaultdict, Counter
from math import comb

N = 21
KMAX = 6
P_SMALL = 63156


def pop(m):
    return bin(m).count("1")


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
    D = cert["D"]
    coeff = defaultdict(int)
    rhs = 0
    for row in cert["rows"]:
        kind, ms, W, r = row["kind"], row["masks"], row["weight"], row["rhs"]
        require(W > 0 and all(0 <= m < (1 << N) and pop(m) <= KMAX for m in ms),
                f"bad row {row}")
        if kind == "mono_shift":
            m, mp = ms
            require(r == 0, "mono rhs")
            diff = [i for i in range(N) if (m >> i & 1) != (mp >> i & 1)]
            require(len(diff) == 2 and diff[0] < diff[1]
                    and (mp >> diff[0] & 1) and (m >> diff[1] & 1),
                    f"mono not shift {row}")
            coeff[m] += W
            coeff[mp] -= W
        elif kind == "pair":
            A, B = ms
            require(r == 1 and A != B, "pair rhs/distinct")
            witnesses(A, B, 3)
            coeff[A] += W
            coeff[B] += W
        elif kind == "pair22":
            A, B = ms
            require(r == 1 and A != B, "pair22 rhs/distinct")
            witnesses22(A, B)
            coeff[A] += W
            coeff[B] += W
        elif kind == "triple":
            A, B, C = ms
            require(r == 2 and B & C == 0 and len({A, B, C}) == 3, "triple")
            witnesses(A, B | C, 2)
            for m in ms:
                coeff[m] += W
        elif kind == "zero":
            A, = ms
            require(r == 0 and A != 0, "zero rhs")
            require(all(t >= 4 * j + 3 for j, t in enumerate(elems(A))),
                    f"zero condition fails {row}")
            for rr in range(4):
                sh = [4 * j + rr for j in range(pop(A))]
                require(all(x <= y for x, y in zip(sh, elems(A))),
                        "zero shadow not componentwise <=")
            coeff[A] += W
        elif kind == "upper":
            require(r == 1 and len(ms) == 1, "upper")
            coeff[ms[0]] += W
        else:
            fail(f"unknown kind {kind}")
        rhs += W * r
    small = [m for m in range(1 << N) if pop(m) <= KMAX]
    require(len(small) == 82160, "small count")
    require(len(small) == sum(comb(N, k) for k in range(KMAX + 1)),
            "small count binomial")
    cmin = min(coeff[m] for m in small)
    require(cmin >= D, f"coeff deficit min={cmin} D={D}")
    require(rhs == cert["rhs_total"], "rhs mismatch")
    require(rhs < (P_SMALL + 1) * D, "rhs too large")
    return rhs, cmin


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert = json.load(open(os.path.join(here, "cert.json")))
    rhs, cmin = check_cert(cert)
    D = cert["D"]
    require(D == 1000, "D pin")
    require(rhs == 63156031, f"rhs pin {rhs}")
    require(rhs - P_SMALL * D == 31, "rhs excess pin")
    require(cmin == D, f"coeff min pin {cmin}")
    # Construction P = {E : |E| + |E cap {0,1}| >= 6}
    P = [m for m in range(1 << N) if pop(m) + pop(m & 0b11) >= 6]
    require(len(P) == 2078148, f"P size {len(P)}")
    require(sum(1 + (1 if i < 2 else 0) for i in range(N)) == 23,
            "ground weight")
    large = sum(comb(N, k) for k in range(7, N + 1))
    require(large == 2014992, "large masks")
    require(large + P_SMALL == len(P), "large + P-small = |P|")
    require(sum(1 for m in P if pop(m) <= KMAX) == P_SMALL, "P small")
    # Boundary falsifier: 3 special points break the weight bound
    # (ground weight 24 = 4*6) and the enlarged family, though
    # larger, contains an explicit 4-matching.
    require(sum(1 for m in range(1 << N) if pop(m) + pop(m & 0b111) >= 6)
            > len(P), "3-special family larger")
    quad = [sum(1 << i for i in s) for s in
            [(0, 3, 4, 5, 6), (1, 7, 8, 9, 10), (2, 11, 12, 13, 14),
             (15, 16, 17, 18, 19, 20)]]
    for x, y in itertools.combinations(quad, 2):
        require(x & y == 0, "3-special quad not disjoint")
    require(all(pop(m) + pop(m & 0b111) >= 6 for m in quad),
            "3-special quad not in enlarged family")
    require(not all(pop(m) + pop(m & 0b11) >= 6 for m in quad),
            "quad must not lie in P")
    # Falsifiers: mutated certificates must be rejected.  Each
    # mutation is chosen to break a named check (rhs accounting,
    # coefficient floor, or row validity), not merely relabel.
    def first_rhs_row(c):
        return next(r for r in c["rows"] if r["rhs"] > 0)

    def first_triple(c):
        return next(r for r in c["rows"] if r["kind"] == "triple")

    for name, mut in [
        ("weight-1", lambda c: first_rhs_row(c).update(
            weight=first_rhs_row(c)["weight"] - 1)),
        ("rhs+1", lambda c: first_rhs_row(c).update(
            rhs=first_rhs_row(c)["rhs"] + 1)),
        ("mask flip", lambda c: c["rows"][-1].update(masks=[0])),
        ("drop row", lambda c: c["rows"].remove(first_rhs_row(c))),
        ("D+1", lambda c: c.update(D=c["D"] + 1)),
        ("invalid triple", lambda c: first_triple(c).update(
            masks=[0b1111, 0b1111, 0b11110000])),
    ]:
        bad = copy.deepcopy(cert)
        mut(bad)
        try:
            check_cert(bad)
            fail(f"falsifier {name} accepted")
        except SystemExit as e:
            require(str(e).startswith("FAIL"), f"falsifier {name} wrong error")
    kinds = Counter(r["kind"] for r in cert["rows"])
    print(f"PASS e21 exact dual cert rows={len(cert['rows'])} "
          f"kinds={dict(sorted(kinds.items()))} D={D} rhs={rhs} "
          f"excess={rhs - P_SMALL * D} coeff_min={cmin} "
          f"bound_small<={P_SMALL} large={large} total<={large + P_SMALL} "
          f"P={len(P)}; Lean bridge still open, e(21,4) CANDIDATE")


if __name__ == "__main__":
    main()
