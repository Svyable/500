"""Exact checker: first-H-coordinate pattern LP at (r,n,k)=(8,25,3), H in {5,6}.

Verifies, in exact integers, that every fractional pattern x_e = f(e_0..e_{H-1})
satisfying
  (S) f nonincreasing in each head coordinate,
  (P) canonical pair rows f(head c) + f(head beta(c)) <= 1
      (beta from the complement of c, Bence-Muk arXiv:2612.17085 Lemma 4.2),
  (M) matching rows f(head a)+f(head b)+f(head c) <= 2 for three pairwise
      disjoint 8-sets a,b,c,
  (T) f(p) = 0 when p dominates the threshold head (2,5,8,...),
  0 <= f <= 1,
has sum_e x_e = sum_p cnt(p) f(p) <= 591261 = C(25,8)-C(23,8), the 2-star
bound.  The star pattern f(p)=1 iff p_0<=1 attains it.

Each certificate row carries its own witness (P: the set c; M: three explicit
disjoint 8-sets extending the heads), so row validity is checked directly,
with no LP solver and no enumeration of all rows.  Dual weights are positive
integers scaled by D; the checker verifies
  R(w) + sum_{p non-threshold} max(0, D*cnt(p) - A_p(w)) <= D*591261
in exact integers, where A(w) is the weighted row-coefficient vector
(S rows contribute -w at the smaller head, +w at the larger head).

This certifies the pattern relaxation only.  It does NOT prove
f(25;8,3) <= 591261 for arbitrary families: a beating fractional witness
for the full pair-inequality LP, if one exists, must depend on coordinates
beyond the first H (for H=6: on e_6 or e_7).

Run: python3 -O check.py [cert_H5.json.gz ...]
Explicit guards throughout; no bare asserts.
"""
import copy
import gzip
import itertools
import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction

N, R, TARGET = 25, 8, 591261
TAU = tuple(3 * i + 2 for i in range(R))


def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def is_threshold_head(p):
    return all(p[k] >= TAU[k] for k in range(len(p)))


def beta_of(c):
    comp = [x for x in range(N) if x not in set(c)]
    return tuple(comp[2 * i + 1] for i in range(R))


def verify(cert, target=TARGET):
    H = cert["H"]
    D = cert["D"]
    check(type(H) is int and 1 <= H <= R, "bad H")
    check(type(D) is int and D > 0, "bad denominator")
    check(cert["target"] == TARGET, "bad target field")
    pats = list(itertools.combinations(range(N - R + H), H))
    idx = {p: i for i, p in enumerate(pats)}
    cnt = [math.comb(N - 1 - p[-1], R - H) for p in pats]
    # milestone counts, by enumeration
    check(sum(cnt) == math.comb(N, R) == 1081575, "pattern counts")
    star = sum(cnt[i] for i, p in enumerate(pats) if p[0] <= 1)
    check(star == TARGET == math.comb(25, 8) - math.comb(23, 8), "star count")
    check(math.comb(23, 8) == 490314 < TARGET, "clique count")

    A = [0] * len(pats)
    rhs_total = 0
    kinds = Counter()
    for row in cert["rows"]:
        kind = row["kind"]
        w = row["weight"]
        ps = [tuple(p) for p in row["pats"]]
        check(type(w) is int and w > 0, "weight must be positive int")
        check(all(p in idx for p in ps), f"bad pattern {ps}")
        check(all(not is_threshold_head(p) for p in ps),
              f"threshold head in row {ps}")
        kinds[kind] += 1
        if kind == "S":
            check(len(ps) == 2, "S row arity")
            lo, hi = ps  # f(hi) - f(lo) <= 0
            check(lo != hi and all(hi[k] >= lo[k] for k in range(H)),
                  f"S row not dominating {ps}")
            A[idx[hi]] += w
            A[idx[lo]] -= w
        elif kind == "P":
            check(len(ps) == 2, "P row arity")
            c = tuple(row["witness"])
            check(len(c) == R and len(set(c)) == R
                  and all(0 <= v < N for v in c)
                  and list(c) == sorted(c), f"P witness not an 8-set {c}")
            check(not all(c[i] >= TAU[i] for i in range(R)),
                  "P witness c is threshold")
            beta = beta_of(c)
            check(not all(beta[i] >= TAU[i] for i in range(R)),
                  "P witness beta(c) is threshold")
            check(sorted(ps) == sorted([c[:H], beta[:H]]),
                  f"P heads do not match witness {ps} vs {c} {beta}")
            for p in ps:
                A[idx[p]] += w
            rhs_total += w
        elif kind == "M":
            check(len(ps) == 3, "M row arity")
            edges = [tuple(e) for e in row["edges"]]
            check(len(edges) == 3, "M edges arity")
            seen = set()
            for e, p in zip(edges, ps):
                check(len(e) == R and len(set(e)) == R
                      and all(0 <= v < N for v in e)
                      and list(e) == sorted(e), f"M edge not an 8-set {e}")
                check(e[:H] == p, f"M edge head mismatch {e} vs {p}")
                check(not (set(e) & seen), f"M edges not disjoint {edges}")
                seen |= set(e)
            for p in ps:
                A[idx[p]] += w
            rhs_total += 2 * w
        else:
            raise ArithmeticError(f"unknown kind {kind}")
    bound = rhs_total + sum(
        max(0, D * cnt[i] - A[i])
        for i, p in enumerate(pats) if not is_threshold_head(p))
    check(bound <= D * target,
          f"dual bound {bound}/{D} = {bound / D} > {target}")
    return bound, D, kinds, len(pats)


def falsifiers(cert):
    """Each mutation must be rejected."""
    def expect_reject(name, mutate, target=TARGET):
        bad = copy.deepcopy(cert)
        mutate(bad)
        try:
            verify(bad, target=target)
        except ArithmeticError:
            print(f"  falsifier rejected: {name}")
            return
        raise ArithmeticError(f"falsifier ACCEPTED: {name}")

    expect_reject("target-1", lambda c: None, target=TARGET - 1)
    expect_reject("negative weight",
                  lambda c: c["rows"][0].update(weight=-1))
    expect_reject("zero weight", lambda c: c["rows"][0].update(weight=0))

    def reverse_shift(c):
        for r in c["rows"]:
            if r["kind"] == "S":
                r["pats"] = r["pats"][::-1]
                return
    expect_reject("reversed S row", reverse_shift)

    def bad_matching(c):
        for r in c["rows"]:
            if r["kind"] == "M":
                r["edges"][1] = r["edges"][0]
                r["pats"][1] = r["pats"][0]
                return
    expect_reject("overlapping M edges", bad_matching)

    def bad_pair_witness(c):
        H = c["H"]
        for r in c["rows"]:
            if r["kind"] == "P":
                # replace the witness by an 8-set whose canonical heads
                # differ from the row heads: the row is then invalid
                for cand in [(0, 1, 2, 3, 4, 5, 6, 7),
                             (0, 1, 2, 3, 4, 5, 6, 24),
                             (0, 2, 4, 6, 8, 10, 12, 14)]:
                    if sorted([cand[:H], beta_of(cand)[:H]]) != \
                            sorted(tuple(p) for p in r["pats"]):
                        r["witness"] = list(cand)
                        return
                raise ArithmeticError("no corrupting witness found")
    expect_reject("corrupted P witness", bad_pair_witness)

    def drop_heaviest(c):
        i = max(range(len(c["rows"])), key=lambda j: c["rows"][j]["weight"])
        del c["rows"][i]
    expect_reject("dropped heaviest row", drop_heaviest)

    def inflate_heaviest(c):
        i = max(range(len(c["rows"])), key=lambda j: c["rows"][j]["weight"])
        c["rows"][i]["weight"] += 1
    # Inflating a weight can only help the bound if the row is S with
    # rhs 0 and slack absorbs it; require rejection only when it breaks
    # the bound, which the exact bound (== target) forces for P/M rows.
    # Pick the heaviest P/M row instead.
    def inflate_heaviest_pm(c):
        cand = [j for j, r in enumerate(c["rows"]) if r["kind"] in "PM"]
        i = max(cand, key=lambda j: c["rows"][j]["weight"])
        c["rows"][i]["weight"] += c["D"]
    expect_reject("inflated P/M weight", inflate_heaviest_pm)


def load(path):
    if path.endswith(".gz"):
        with gzip.open(path, "rt") as fh:
            return json.load(fh)
    with open(path) as fh:
        return json.load(fh)


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    paths = argv[1:] or [os.path.join(here, f"cert_H{h}.json.gz")
                         for h in (5,)]
    for path in paths:
        cert = load(path)
        bound, D, kinds, npats = verify(cert)
        print(f"H={cert['H']} patterns={npats} dual certificate ACCEPT: "
              f"bound {bound}/{D} = {Fraction(bound, D)} <= target {TARGET}, "
              f"rows {dict(kinds)}")
        falsifiers(cert)
    # boundary controls: threshold head definition and beta
    check(is_threshold_head((2, 5, 8, 11, 14)), "threshold head")
    check(not is_threshold_head((2, 5, 8, 11, 13)), "non-threshold head")
    check(not is_threshold_head((0, 5, 8, 11, 14)), "star head non-threshold")
    c = (0, 1, 2, 3, 4, 5, 6, 7)
    check(beta_of(c) == (9, 11, 13, 15, 17, 19, 21, 23), "beta boundary")
    print("ALL PASS")


if __name__ == "__main__":
    main(sys.argv)
