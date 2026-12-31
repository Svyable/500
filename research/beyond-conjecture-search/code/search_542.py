#!/usr/bin/env python3
"""Branch-and-bound search for LCM-free sets with reciprocal sum > 1.

A subset of {1,...,n} is LCM-free when lcm(a,b) > n for every distinct pair.
The open Erdős–Schinzel–Szekeres conjecture says the only such sets with
reciprocal sum > 1 are {2,3,5} and {3,4,5,7,11}.
"""
import argparse
import json
import math
import time
from fractions import Fraction


def conflicts(a, b, n):
    return a // math.gcd(a, b) * b <= n


def search_n(n, deadline, node_counter):
    # {1} is the only LCM-free set containing 1, and its sum is 1, not > 1.
    cands = list(range(2, n + 1))
    m = len(cands)
    conflict = [0] * m
    for i in range(m):
        mask = 0
        for j in range(m):
            if i != j and conflicts(cands[i], cands[j], n):
                mask |= 1 << j
        conflict[i] = mask

    hits = []
    best_sum = Fraction(0)
    best_set = []
    timed_out = False

    def rec(start, chosen_mask, chosen, chosen_sum):
        nonlocal best_sum, best_set, timed_out
        node_counter[0] += 1
        if node_counter[0] & 2047 == 0 and time.time() > deadline:
            timed_out = True
            return
        if chosen_sum > best_sum:
            best_sum = chosen_sum
            best_set = chosen[:]
        if chosen_sum > 1:
            hits.append(chosen[:])
        # upper bound: every later candidate compatible with the chosen set
        ub = chosen_sum
        for i in range(start, m):
            if conflict[i] & chosen_mask:
                continue
            ub += Fraction(1, cands[i])
        if ub <= 1:
            return
        for i in range(start, m):
            if timed_out:
                return
            if conflict[i] & chosen_mask:
                continue
            a = cands[i]
            chosen.append(a)
            rec(i + 1, chosen_mask | (1 << i), chosen, chosen_sum + Fraction(1, a))
            chosen.pop()

    rec(0, 0, [], Fraction(0))
    uniq = []
    seen = set()
    for h in hits:
        t = tuple(h)
        if t not in seen:
            seen.add(t)
            uniq.append(list(t))
    return {
        "n": n,
        "hits": uniq,
        "best_sum": float(best_sum),
        "best_sum_exact": f"{best_sum.numerator}/{best_sum.denominator}",
        "best_set": best_set,
        "timed_out": timed_out,
        "nodes": node_counter[0],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=2)
    ap.add_argument("--n-max", type=int, default=80)
    ap.add_argument("--seconds", type=float, default=600)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    t0 = time.time()
    deadline = t0 + args.seconds
    per_n = []
    all_hits = []
    last_complete = args.n_min - 1
    timed_out = False
    for n in range(args.n_min, args.n_max + 1):
        if time.time() > deadline:
            timed_out = True
            break
        rec = search_n(n, deadline, [0])
        per_n.append({
            "n": n,
            "hit_count": len(rec["hits"]),
            "best_sum_exact": rec["best_sum_exact"],
            "best_set": rec["best_set"],
            "timed_out": rec["timed_out"],
            "nodes": rec["nodes"],
        })
        for h in rec["hits"]:
            s = sum((Fraction(1, a) for a in h), Fraction(0))
            all_hits.append({"n": n, "A": h, "sum": f"{s.numerator}/{s.denominator}"})
        if rec["timed_out"]:
            timed_out = True
            break
        last_complete = n
        if n % 10 == 0 or rec["hits"]:
            print(
                f"n={n} best={rec['best_sum_exact']} hits={rec['hits']} nodes={rec['nodes']}",
                flush=True,
            )
    receipt = {
        "n_min": args.n_min,
        "n_max_requested": args.n_max,
        "last_complete_n": last_complete,
        "timed_out": timed_out,
        "elapsed_sec": round(time.time() - t0, 3),
        "hits": all_hits,
        "per_n": per_n,
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)
    print(json.dumps({
        "last_complete_n": last_complete,
        "timed_out": timed_out,
        "elapsed_sec": receipt["elapsed_sec"],
        "hit_count": len(all_hits),
        "hits": all_hits,
    }, indent=2))


if __name__ == "__main__":
    main()
