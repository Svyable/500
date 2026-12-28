#!/usr/bin/env python3
"""Randomized search for an LCM-free set with reciprocal sum > 1, for larger n."""
import argparse
import json
import math
import random
import time
from fractions import Fraction


def lcm_ok(A, n):
    A = list(A)
    for i, a in enumerate(A):
        for b in A[i + 1:]:
            if a // math.gcd(a, b) * b <= n:
                return False
    return True


def greedy(n, rng, order):
    chosen = []
    for a in order:
        if a < 2 or a > n:
            continue
        if all(a // math.gcd(a, b) * b > n for b in chosen):
            chosen.append(a)
    return chosen


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=12)
    ap.add_argument("--n-max", type=int, default=2000)
    ap.add_argument("--trials", type=int, default=40)
    ap.add_argument("--seconds", type=float, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    t0 = time.time()
    deadline = t0 + args.seconds
    hits = []
    best = {"n": None, "sum": 0.0, "A": []}
    checked_n = 0
    last_n = args.n_min - 1
    for n in range(args.n_min, args.n_max + 1):
        if time.time() > deadline:
            break
        local_best = Fraction(0)
        local_set = []
        for t in range(args.trials):
            vals = list(range(2, n + 1))
            if t == 0:
                order = sorted(vals, key=lambda a: Fraction(1, a), reverse=True)
            elif t == 1:
                order = sorted(vals)  # small first, same as reciprocal
            else:
                # bias toward small elements, then shuffle a prefix
                order = vals[:]
                rng.shuffle(order)
                order.sort(key=lambda a: (a > n // 3, rng.random()))
            A = greedy(n, rng, order)
            s = sum((Fraction(1, a) for a in A), Fraction(0))
            if s > local_best:
                local_best, local_set = s, A
            if s > 1 and A not in ([2, 3, 5], [3, 4, 5, 7, 11]):
                hits.append({"n": n, "A": A, "sum": f"{s.numerator}/{s.denominator}"})
        checked_n += 1
        last_n = n
        if float(local_best) > best["sum"]:
            best = {"n": n, "sum": float(local_best), "exact": f"{local_best.numerator}/{local_best.denominator}", "A": local_set}
        if n % 100 == 0:
            print(f"n={n} local_best={float(local_best):.6f} hits={len(hits)}", flush=True)
    receipt = {
        "n_min": args.n_min,
        "n_max_requested": args.n_max,
        "last_n": last_n,
        "trials_per_n": args.trials,
        "elapsed_sec": round(time.time() - t0, 3),
        "hits": hits,
        "best": best,
        "note": "Randomized greedy search is not exhaustive.",
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)
    print(json.dumps({"last_n": last_n, "hits": hits, "best": best, "elapsed_sec": receipt["elapsed_sec"]}, indent=2))


if __name__ == "__main__":
    main()
