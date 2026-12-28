#!/usr/bin/env python3
"""Independent exhaustive enumeration of LCM-free sets with reciprocal sum > 1.

Used as a control against the dual certificates on a modest range.
Candidates are chosen in increasing order. Feasibility is the disjoint-multiples
test. The upper bound is the exact sum of reciprocals of currently feasible
remaining candidates, which is sound and independent of the dual method.
"""
from __future__ import annotations

import argparse
import json
import time
from fractions import Fraction


def search_n(n, min_element=2):
    cands = list(range(max(2, min_element), n + 1))
    multiples = {a: list(range(a, n + 1, a)) for a in cands}
    uncovered = [True] * (n + 1)
    hits = []
    nodes = 0

    def feasible(a):
        return all(uncovered[m] for m in multiples[a])

    def rec(start, chosen, chosen_sum):
        nonlocal nodes
        nodes += 1
        if chosen_sum > 1:
            hits.append(chosen[:])
        ub = chosen_sum
        feas = []
        for a in cands[start:]:
            if feasible(a):
                feas.append(a)
                ub += Fraction(1, a)
        if ub <= 1:
            return
        for i, a in enumerate(feas):
            # next start index in cands
            idx = cands.index(a, start)
            for m in multiples[a]:
                uncovered[m] = False
            chosen.append(a)
            rec(idx + 1, chosen, chosen_sum + Fraction(1, a))
            chosen.pop()
            for m in multiples[a]:
                uncovered[m] = True

    rec(0, [], Fraction(0))
    # unique
    uniq = []
    seen = set()
    for h in hits:
        t = tuple(h)
        if t not in seen:
            seen.add(t)
            uniq.append(h)
    return uniq, nodes


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=2)
    ap.add_argument("--n-max", type=int, default=30)
    ap.add_argument("--min-element", type=int, default=2)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    t0 = time.time()
    rows = []
    all_hits = []
    for n in range(args.n_min, args.n_max + 1):
        hits, nodes = search_n(n, args.min_element)
        rows.append({"n": n, "hits": hits, "nodes": nodes})
        for h in hits:
            s = sum((Fraction(1, a) for a in h), Fraction(0))
            all_hits.append({"n": n, "A": h, "sum": f"{s.numerator}/{s.denominator}"})
        print(f"n={n} hits={hits} nodes={nodes}", flush=True)
    receipt = {
        "n_min": args.n_min,
        "n_max": args.n_max,
        "min_element": args.min_element,
        "elapsed_sec": round(time.time() - t0, 3),
        "hits": all_hits,
        "rows": rows,
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)
    print(json.dumps({"hit_count": len(all_hits), "hits": all_hits, "elapsed_sec": receipt["elapsed_sec"]}, indent=2))


if __name__ == "__main__":
    main()
