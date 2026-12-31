#!/usr/bin/env python3
"""Independent exact verifier for Erdős 542 packing-dual certificates.

Reads a receipt produced by search_542_dual.py and rechecks every certified n
from the stored integer weights. Does not call the LP solver.
"""
from __future__ import annotations

import argparse
import json
import sys


def check_row(row):
    n = row["n"]
    if row["status"] == "exception":
        A = row["A"]
        # recompute the sum exactly and the LCM condition for the recorded n
        num = 0
        den = 1
        for a in A:
            den *= a
        for a in A:
            num += den // a
        if not (num > den):
            return False, "exception sum is not > 1"
        for i, a in enumerate(A):
            if not (1 <= a <= n):
                return False, "exception element out of range"
            for b in A[i + 1 :]:
                lcm = a // __import__("math").gcd(a, b) * b
                if not (lcm > n):
                    return False, "exception fails LCM condition"
        return True, "exception ok"
    if row["status"] != "certified_le_1":
        return False, "row is not a successful certificate"
    nums = row["weight_numerators"]
    denom = row["weight_denominator"]
    if len(nums) != n or denom <= 0 or any(x < 0 for x in nums):
        return False, "malformed weights"
    W = [0] + nums
    for a in range(2, n + 1):
        cov = 0
        m = a
        while m <= n:
            cov += W[m]
            m += a
        if a * cov < denom:
            return False, f"coverage fails at a={a}"
    if sum(nums) > denom:
        return False, "total mass exceeds 1"
    return True, "certified"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("receipt")
    args = ap.parse_args()
    data = json.load(open(args.receipt))
    bad = []
    checked = 0
    for row in data["rows"]:
        ok, msg = check_row(row)
        checked += 1
        if not ok:
            bad.append({"n": row["n"], "msg": msg, "status": row["status"]})
    out = {"checked": checked, "bad": bad, "ok": not bad}
    print(json.dumps(out, indent=2))
    sys.exit(0 if not bad else 1)


if __name__ == "__main__":
    main()
