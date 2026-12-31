#!/usr/bin/env python3
"""Constructive search for an LCM-free set with reciprocal sum > 1.

Builds near-extremal sets by the Schinzel--Szekeres replacement process and
by greedy insertion of small remaining elements. Every set with sum > 1 is
rechecked exactly for the LCM condition. Failure to find a hit is not a
decision.
"""
from __future__ import annotations

import argparse
import json
import math
import random
import time
from fractions import Fraction


def lcm(a, b):
    return a // math.gcd(a, b) * b


def is_lcm_free(n, A):
    A = list(A)
    if any(a < 1 or a > n for a in A):
        return False
    for i, a in enumerate(A):
        for b in A[i + 1 :]:
            if lcm(a, b) <= n:
                return False
    return True


def recip(A):
    return sum((Fraction(1, a) for a in A), Fraction(0))


def rough_block(y):
    """Primitive integers m with F(m) > y, the Schinzel--Szekeres block."""
    # F(m) = max_{d|m, d>1} d * lpf(d), with lpf the least prime factor.
    # A direct scan is fine for the y used here.
    block = []
    for m in range(2, y + 1):
        # compute F(m)
        best = 1
        d = 1
        while d * d <= m:
            if m % d == 0:
                for cand in (d, m // d):
                    if cand > 1:
                        x = cand
                        lpf = None
                        t = x
                        p = 2
                        while p * p <= t:
                            if t % p == 0:
                                lpf = p
                                break
                            p += 1
                        if lpf is None:
                            lpf = t
                        best = max(best, cand * lpf)
            d += 1
        if best <= y:
            continue
        # primitive: every proper divisor d has F(d) <= y
        primitive = True
        d = 1
        while d * d <= m:
            if m % d == 0:
                for cand in (d, m // d):
                    if 1 < cand < m:
                        # F(cand) <= y ?
                        fb = 1
                        e = 1
                        while e * e <= cand:
                            if cand % e == 0:
                                for c2 in (e, cand // e):
                                    if c2 > 1:
                                        t = c2
                                        lpf = None
                                        p = 2
                                        while p * p <= t:
                                            if t % p == 0:
                                                lpf = p
                                                break
                                            p += 1
                                        if lpf is None:
                                            lpf = t
                                        fb = max(fb, c2 * lpf)
                            e += 1
                        if fb > y:
                            primitive = False
                            break
                if not primitive:
                    break
            d += 1
        if primitive:
            block.append(m)
    return block


def expand(n, A):
    """Replace a by a*B(n/a) while n/a is large enough."""
    A = set(A)
    changed = True
    guard = 0
    while changed and guard < 10000:
        changed = False
        guard += 1
        for a in list(A):
            y = n // a
            if y < 2:
                continue
            block = rough_block(y)
            if not block:
                continue
            A.remove(a)
            for m in block:
                A.add(a * m)
            changed = True
            break
    return sorted(A)


def greedy_fill(n, A, min_element):
    chosen = list(A)
    for a in range(min_element, n + 1):
        if a in chosen:
            continue
        if all(lcm(a, b) > n for b in chosen):
            chosen.append(a)
    return chosen


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=12)
    ap.add_argument("--n-max", type=int, default=4000)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--seconds", type=float, default=120)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    t0 = time.time()
    hits = []
    best = {"n": None, "sum_float": 0.0, "A": [], "sum": "0/1"}
    checked = 0
    last_n = args.n_min - 1
    for n in range(args.n_min, args.n_max + 1, args.step):
        if time.time() - t0 > args.seconds:
            break
        seeds = [[], [2], [3], [4], [5], [6], [7], [2, 3], [3, 4, 5]]
        for seed in seeds:
            if any(a > n for a in seed):
                continue
            if seed and not is_lcm_free(n, seed):
                continue
            A = expand(n, seed) if seed else expand(n, [1])
            A = [a for a in A if a != 1 and a <= n]
            A = greedy_fill(n, A, 2)
            checked += 1
            if not is_lcm_free(n, A):
                continue
            s = recip(A)
            if float(s) > best["sum_float"]:
                best = {
                    "n": n,
                    "sum_float": float(s),
                    "sum": f"{s.numerator}/{s.denominator}",
                    "A": A,
                }
            if s > 1:
                hits.append({"n": n, "A": A, "sum": f"{s.numerator}/{s.denominator}"})
        last_n = n
        if n % 50 == 0:
            print(json.dumps({"n": n, "best": best["sum_float"], "hits": len(hits)}), flush=True)
    receipt = {
        "n_min": args.n_min,
        "last_n": last_n,
        "checked_sets": checked,
        "elapsed_sec": round(time.time() - t0, 3),
        "hits": hits,
        "best": best,
        "note": "Constructive search only. No hit is not an exhaustive exclusion.",
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f)
    print(json.dumps({"hits": hits, "best_sum": best["sum_float"], "best_n": best["n"], "last_n": last_n}, indent=2))


if __name__ == "__main__":
    main()
