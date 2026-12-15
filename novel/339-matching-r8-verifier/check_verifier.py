#!/usr/bin/env python3
"""Exact-integer mirror of the Lean checker in Verifier.lean.

Positive / falsifier / boundary controls for the certificate-lemma
arithmetic `B = R + sum_{non-threshold} max(0, D - A_e)`, accept iff
`B < D * target`, plus validators for witness-carrying shift / pair /
matching rows and threshold labels at (r, n) = (8, 25). Guards are
explicit (survive `python3 -O`).
"""
import sys

TAU = tuple(3 * k + 2 for k in range(8))


def guard(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def valid_edge(e):
    return len(e) == 8 and all(0 <= x < 25 for x in e) and all(
        e[k] < e[k + 1] for k in range(7))


def le(a, b):
    return all(x <= y for x, y in zip(a, b))


def apart(a, b):
    return not (set(a) & set(b))


def validate_row(row):
    """Witness-carrying row validity, mirroring CertRow constructors."""
    kind = row["kind"]
    if row["w"] < 0:
        return False
    if kind == "shift":
        u, v = row["u"], row["v"]
        return valid_edge(u) and valid_edge(v) and le(u, v)
    if kind == "pair":
        e, c, a, b = row["e"], row["c"], row["a"], row["b"]
        return (valid_edge(a) and valid_edge(b) and le(a, e) and le(b, e)
                and apart(a, b) and apart(a, c) and apart(b, c))
    if kind == "matching":
        a, b, c = row["a"], row["b"], row["c"]
        return apart(a, b) and apart(a, c) and apart(b, c)
    return False


def row_terms(row):
    """Sparse (edge, coeff) terms and rhs, mirroring CertRow.toRow."""
    kind = row["kind"]
    if kind == "shift":
        return [(row["v"], 1), (row["u"], -1)], 0
    if kind == "pair":
        return [(row["e"], 1), (row["c"], 1)], 1
    if kind == "matching":
        return [(row["a"], 1), (row["b"], 1), (row["c"], 1)], 2
    raise ValueError(kind)


def bound_b(vars_, thr, rows, D):
    """Exact B; rejects invalid rows and unsound threshold labels."""
    for e, t in zip(vars_, thr):
        if t and not le(TAU, e):
            return None  # threshold label unsound: falsifier
    A = {e: 0 for e in vars_}
    R = 0
    for row in rows:
        if not validate_row(row):
            return None
        terms, rhs = row_terms(row)
        R += row["w"] * rhs
        for e, coeff in terms:
            if e not in A:
                return None  # endpoint outside variable enumeration
            A[e] += row["w"] * coeff
    slack = sum(max(0, D - A[e]) for e, t in zip(vars_, thr) if not t)
    return R + slack


def accepts(vars_, thr, rows, D, target):
    B = bound_b(vars_, thr, rows, D)
    return B is not None and B < D * target


def main():
    r0 = tuple(3 * k for k in range(8))        # residue 0
    r1 = tuple(3 * k + 1 for k in range(8))    # residue 1
    a = tuple(range(0, 8))
    b = tuple(range(8, 16))
    c = tuple(range(16, 24))
    vars_ = [a, b, c, TAU]
    thr = [False, False, False, True]           # only tau is >= tau

    # Positive: matching row (a,b,c) weight 2 at D=2.
    # A = {a:2, b:2, c:2, tau:0}, R = 4, slack = 0, B = 4 < 2*3:
    # sum <= 2 accepted, and the row is load-bearing (empty cert: B=6).
    rows = [{"kind": "matching", "a": a, "b": b, "c": c, "w": 2}]
    guard(bound_b(vars_, thr, rows, 2) == 4, "positive B != 4")
    guard(accepts(vars_, thr, rows, 2, 3), "positive certificate rejected")
    guard(not accepts(vars_, thr, rows, 2, 2),
          "target-1 (sum <= 1) accepted")

    # Boundary: B = D*target - 1 accepts, B = D*target rejects.
    # Weight 1: A=1 each, R=2, slack=3, B=5 < 6 accepts at target 3.
    rows_w1 = [{"kind": "matching", "a": a, "b": b, "c": c, "w": 1}]
    guard(bound_b(vars_, thr, rows_w1, 2) == 5, "boundary B != 5")
    guard(accepts(vars_, thr, rows_w1, 2, 3), "B = D*target-1 rejected")
    # Inflated weight 3: A=3 each, R=6, slack=0, B=6 = D*target rejects.
    rows_w3 = [{"kind": "matching", "a": a, "b": b, "c": c, "w": 3}]
    guard(bound_b(vars_, thr, rows_w3, 2) == 6, "inflated B != 6")
    guard(not accepts(vars_, thr, rows_w3, 2, 3),
          "boundary B = D*target accepted")

    # Falsifier: dropped row -> B = slack only = 3*2 = 6, rejects.
    guard(bound_b(vars_, thr, [], 2) == 6, "empty B != 6")
    guard(not accepts(vars_, thr, [], 2, 3), "empty certificate accepted")

    # Falsifier: reversed shift row (u not <= v) rejected by validator.
    bad = [{"kind": "shift", "u": b, "v": a, "w": 2}]
    guard(bound_b(vars_, thr, bad, 2) is None, "reversed shift accepted")
    # Positive shift row: a <= tau componentwise.
    good_shift = [{"kind": "shift", "u": a, "v": TAU, "w": 1}]
    guard(validate_row(good_shift[0]), "valid shift row rejected")

    # Falsifier: pair row whose witness a meets c.
    bad_pair = [{"kind": "pair", "e": TAU, "c": r0, "a": r0, "b": r1,
                 "w": 1}]
    guard(bound_b(vars_, thr, bad_pair, 2) is None,
          "pair row with a meeting c accepted")
    # Positive pair row: e = c = tau dominates r0, r1, both apart
    # from tau. (x_tau + x_tau <= 1 is the correct pair conclusion.)
    good_pair = [{"kind": "pair", "e": TAU, "c": TAU, "a": r0, "b": r1,
                  "w": 1}]
    guard(validate_row(good_pair[0]), "valid pair row rejected")

    # Falsifier: threshold mislabel (b labelled threshold) rejected.
    guard(bound_b(vars_, [False, True, False, True], rows, 2) is None,
          "threshold mislabel accepted")

    # Falsifier: negative weight rejected.
    neg = [{"kind": "matching", "a": a, "b": b, "c": c, "w": -1}]
    guard(bound_b(vars_, thr, neg, 2) is None, "negative weight accepted")

    # Falsifier: row endpoint outside the variable enumeration.
    outside = [{"kind": "shift", "u": a, "v": (0, 1, 2, 3, 4, 5, 6, 8),
                "w": 1}]
    guard(bound_b(vars_, thr, outside, 2) is None,
          "endpoint outside vars accepted")

    # Exact scale of the stored full certificate (r8-tail lane).
    guard(1197723 + 670303 + 47544 == 1915570, "row count")
    guard(1081575 - 961400 == 120175, "threshold var count")
    guard(2 * (1197723 + 670303) + 3 * 47544 == 3878684, "sparse terms")
    guard(961400 * 1915570 == 1841628998000, "naive vars x rows")
    guard(2048 * 591261 < 1210903022 < 2048 * 591262, "numeric margin")
    guard(2048 * 591262 - 1210903022 == 1554, "margin units")
    guard(not 1210903022 < 2048 * 591261, "target-1 falsifier")
    # Witness-carrying re-encode cost for pair rows: 2 witnesses each.
    guard(670303 * 2 * 5 == 6703030, "packed witness bytes (5B/edge)")
    guard(670303 * 2 * 3 == 4021818, "index witness bytes (3B/index)")

    print("ALL CHECKS PASS (positive/boundary/falsifier/scale)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
