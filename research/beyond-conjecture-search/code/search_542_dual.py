#!/usr/bin/env python3
"""Exact packing-dual certificates for Erdős 542.

For a fixed n, nonnegative weights w(1),...,w(n) with

    sum_{k=1}^{floor(n/a)} w(k*a) >= 1/a    for every a = 2,...,n

imply that every LCM-free A subset of {2,...,n} satisfies
sum_{a in A} 1/a <= sum_m w(m), because the sets of multiples are disjoint.

If a rational certificate has total mass <= 1, then no LCM-free set for that n
has reciprocal sum > 1. The certificate is verified in integer arithmetic.
A floating LP is used only to propose weights.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


EXCEPTIONS = {
    5: [2, 3, 5],
    11: [3, 4, 5, 7, 11],
}


def propose_weights(n: int):
    """Return a floating weight vector of length n+1 (index 0 unused), or None."""
    # variables w[1..n]
    c = np.ones(n)
    # constraints: -coverage <= -1/a
    rows = []
    rhs = []
    for a in range(2, n + 1):
        row = np.zeros(n)
        k = 1
        while k * a <= n:
            row[k * a - 1] = -1.0
            k += 1
        rows.append(row)
        rhs.append(-1.0 / a)
    A_ub = np.vstack(rows)
    b_ub = np.array(rhs)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
    if not res.success:
        return None, None
    w = np.zeros(n + 1)
    w[1:] = np.maximum(res.x, 0.0)
    return w, float(res.fun)


def rationalize_and_verify(n: int, w_float, denom: int = 10**9):
    """Round weights up, repair coverage, and verify exactly.

    Returns (ok, total_mass, weights) where weights are Fractions and
    total_mass is a Fraction. ok means every coverage constraint holds.
    """
    W = [0] * (n + 1)
    for m in range(1, n + 1):
        # round up so the proposal stays feasible after discretization
        W[m] = int(math.ceil(w_float[m] * denom - 1e-12))
        if W[m] < 0:
            W[m] = 0

    def coverage(a: int) -> int:
        s = 0
        k = 1
        while k * a <= n:
            s += W[k * a]
            k += 1
        return s

    # Repair: if a * coverage < denom, add the deficit to W[a] itself.
    # Increasing W[a] only helps constraints of divisors of a, and the
    # constraint for a itself, because a is a multiple of a.
    # It can only increase coverage of every divisor of a. Safe.
    changed = True
    guard = 0
    while changed and guard < n + 5:
        changed = False
        guard += 1
        for a in range(2, n + 1):
            need = denom  # require a * coverage >= denom, i.e. coverage >= denom/a
            # exact integer form of coverage >= denom/a is a * coverage >= denom
            cov = coverage(a)
            if a * cov < denom:
                # add ceil((denom - a*cov) / a) to W[a]
                deficit = denom - a * cov
                add = (deficit + a - 1) // a
                W[a] += add
                changed = True

    # Exact verification
    for a in range(2, n + 1):
        if a * coverage(a) < denom:
            return False, None, None
    total = Fraction(sum(W[1:]), denom)
    return True, total, (W, denom)


def certify_n(n: int):
    if n in EXCEPTIONS:
        A = EXCEPTIONS[n]
        s = sum((Fraction(1, a) for a in A), Fraction(0))
        return {
            "n": n,
            "status": "exception",
            "A": A,
            "sum": f"{s.numerator}/{s.denominator}",
            "sum_gt_1": s > 1,
        }
    w, opt = propose_weights(n)
    if w is None:
        return {"n": n, "status": "lp_failed"}
    ok, total, payload = rationalize_and_verify(n, w)
    if not ok:
        return {"n": n, "status": "verify_failed", "lp_opt": opt}
    W, denom = payload
    return {
        "n": n,
        "status": "certified_le_1" if total <= 1 else "mass_gt_1",
        "lp_opt": opt,
        "mass": f"{total.numerator}/{total.denominator}",
        "mass_float": float(total),
        "mass_le_1": total <= 1,
        "weight_numerators": W[1:],
        "weight_denominator": denom,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=2)
    ap.add_argument("--n-max", type=int, default=250)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    t0 = time.time()
    rows = []
    failures = []
    certified_through = args.n_min - 1
    for n in range(args.n_min, args.n_max + 1):
        row = certify_n(n)
        rows.append(row)
        if row["status"] == "exception":
            if not row["sum_gt_1"]:
                failures.append(row)
        elif row["status"] != "certified_le_1":
            failures.append(row)
        if row["status"] in ("certified_le_1", "exception") and not failures:
            certified_through = n
        if n % 25 == 0 or row["status"] not in ("certified_le_1", "exception"):
            print(json.dumps(row), flush=True)
    receipt = {
        "n_min": args.n_min,
        "n_max": args.n_max,
        "certified_through_if_prefix_ok": certified_through,
        "failure_count": len(failures),
        "failures": failures,
        "elapsed_sec": round(time.time() - t0, 3),
        "rows": rows,
        "soundness": (
            "Each certified n has an explicit rational weight vector, verified "
            "exactly, whose multiple-coverage is at least 1/a for every a and "
            "whose total mass is <= 1. Disjointness of multiple-sets then forces "
            "every LCM-free reciprocal sum to be <= 1."
        ),
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f)
    print(json.dumps({
        "certified_through_if_prefix_ok": certified_through,
        "failure_count": len(failures),
        "elapsed_sec": receipt["elapsed_sec"],
        "failures": failures[:10],
    }, indent=2))


if __name__ == "__main__":
    main()
