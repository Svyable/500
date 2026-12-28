#!/usr/bin/env python3
"""Non-exhaustive local search for an LCM-free set with reciprocal sum > 1.

Starts from random feasible sets with minimum element at least 7 and tries
additions, deletions and swaps. A hit would be a counterexample candidate and
is rechecked exactly. Failure to find a hit is not a decision.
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


def compatible(a, chosen, n):
    return all(lcm(a, b) > n for b in chosen)


def recip_sum(A):
    return sum((Fraction(1, a) for a in A), Fraction(0))


def improve(n, rng, steps):
    # seed with a random subset of a greedy order biased to small elements
    pool = list(range(7, n + 1))
    rng.shuffle(pool)
    pool.sort(key=lambda a: (a > n // 3, rng.random()))
    chosen = []
    for a in pool:
        if compatible(a, chosen, n):
            chosen.append(a)
    best = chosen[:]
    best_sum = recip_sum(best)
    for _ in range(steps):
        if not chosen:
            break
        # try to add a random feasible element, otherwise drop one and retry
        cand = rng.randint(7, n)
        if cand not in chosen and compatible(cand, chosen, n):
            chosen.append(cand)
        else:
            drop = rng.choice(chosen)
            chosen.remove(drop)
            for a in rng.sample(range(7, n + 1), k=min(12, n - 6)):
                if a not in chosen and compatible(a, chosen, n):
                    chosen.append(a)
                    break
        s = recip_sum(chosen)
        if s > best_sum:
            best_sum = s
            best = chosen[:]
    return best, best_sum


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=201)
    ap.add_argument("--n-max", type=int, default=4000)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--trials", type=int, default=8)
    ap.add_argument("--steps", type=int, default=80)
    ap.add_argument("--seed", type=int, default=2)
    ap.add_argument("--seconds", type=float, default=180)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    t0 = time.time()
    hits = []
    best = {"n": None, "sum": "0/1", "sum_float": 0.0, "A": []}
    last_n = args.n_min - 1
    for n in range(args.n_min, args.n_max + 1, args.step):
        if time.time() - t0 > args.seconds:
            break
        for _ in range(args.trials):
            A, s = improve(n, rng, args.steps)
            if float(s) > best["sum_float"]:
                best = {
                    "n": n,
                    "sum": f"{s.numerator}/{s.denominator}",
                    "sum_float": float(s),
                    "A": sorted(A),
                }
            if s > 1:
                hits.append({"n": n, "A": sorted(A), "sum": f"{s.numerator}/{s.denominator}"})
        last_n = n
        if n % 200 == 0:
            print(f"n={n} best={best['sum_float']:.6f} hits={len(hits)}", flush=True)
    receipt = {
        "n_min": args.n_min,
        "n_max_requested": args.n_max,
        "last_n": last_n,
        "elapsed_sec": round(time.time() - t0, 3),
        "hits": hits,
        "best": best,
        "note": "Local search is not exhaustive.",
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)
    print(json.dumps({"last_n": last_n, "hits": hits, "best": best, "elapsed_sec": receipt["elapsed_sec"]}, indent=2))


if __name__ == "__main__":
    main()
