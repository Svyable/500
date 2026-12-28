#!/usr/bin/env python3
"""Exact search for N = prod_{i=1}^k (m+i) / prod_{i=1}^k (n+i), m >= n+k, k >= 2."""
import argparse
import json
import time


def search(N, k_max, n_max, deadline):
    hits = []
    checked = 0
    reached = {}
    timed_out = False
    last_full_k = 1
    for k in range(2, k_max + 1):
        # sliding products
        # P_n = prod_{i=1}^k (n+i)
        Pn = 1
        for i in range(1, k + 1):
            Pn *= i  # n = 0
        m = k  # smallest admissible m for n = 0 is k? m >= n+k = k, product starts at m+1
        # For n=0, m >= k, product (m+1)...(m+k)
        Pm = 1
        for i in range(1, k + 1):
            Pm *= m + i
        n_done = -1
        for n in range(0, n_max + 1):
            if time.time() > deadline:
                timed_out = True
                break
            if n > 0:
                # Pn(n) = Pn(n-1) * (n+k) / n
                Pn = Pn * (n + k) // n
            target = N * Pn
            min_m = n + k
            if m < min_m:
                # rebuild Pm at min_m
                m = min_m
                Pm = 1
                for i in range(1, k + 1):
                    Pm *= m + i
            while Pm < target:
                # Pm(m+1) = Pm(m) * (m+1+k) / (m+1)
                Pm = Pm * (m + 1 + k) // (m + 1)
                m += 1
            checked += 1
            if Pm == target and m >= min_m:
                hits.append({"N": N, "k": k, "n": n, "m": m})
            n_done = n
        reached[str(k)] = n_done
        if timed_out:
            break
        last_full_k = k
    return {
        "N": N,
        "k_max_requested": k_max,
        "n_max_requested": n_max,
        "last_fully_exhausted_k": last_full_k,
        "n_reached_by_k": reached,
        "checked_pairs": checked,
        "hits": hits,
        "timed_out": timed_out,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--k-max", type=int, default=60)
    ap.add_argument("--n-max", type=int, default=1000000)
    ap.add_argument("--seconds", type=float, default=900)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    t0 = time.time()
    receipt = search(args.N, args.k_max, args.n_max, t0 + args.seconds)
    receipt["elapsed_sec"] = round(time.time() - t0, 3)
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)
    summary = {k: receipt[k] for k in (
        "N", "hits", "checked_pairs", "elapsed_sec", "timed_out",
        "last_fully_exhausted_k")}
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
