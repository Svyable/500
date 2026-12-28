#!/usr/bin/env python3
"""Search for a set Asubseteq{1..n} above the Erdős 883 threshold missing an odd cycle.

Threshold T(n) = floor(n/2)+floor(n/3)-floor(n/6). The statement asks for every odd length
from 3 through floor(n/3+1) when |A| > T(n).
"""
import argparse
import json
import math
import random
import time
from collections import defaultdict


def threshold(n):
    return n // 2 + n // 3 - n // 6


def max_odd_len(n):
    # l <= n/3 + 1, l odd, l >= 3. Use real division as in the informal statement,
    # matching FC's (n / 3 + 1) on naturals? FC says l ≤ n / 3 + 1 with ℕ division.
    return n // 3 + 1


def odd_lengths_needed(n):
    L = max_odd_len(n)
    return [l for l in range(3, L + 1) if l % 2 == 1]


def coprime_graph(A):
    A = sorted(A)
    adj = {a: [] for a in A}
    for i, a in enumerate(A):
        for b in A[i + 1:]:
            if math.gcd(a, b) == 1:
                adj[a].append(b)
                adj[b].append(a)
    return adj


def has_cycle_len(adj, L, deadline):
    """DFS cycle detection for exact length L. Returns True/False/None on timeout."""
    nodes = list(adj)
    # canonical: start at the smallest vertex of the cycle
    for s in nodes:
        stack = [(s, [s], {s})]
        while stack:
            if time.time() > deadline:
                return None
            v, path, seen = stack.pop()
            if len(path) == L:
                if s in adj[v] and path[1] < path[-1]:
                    return True
                continue
            for w in adj[v]:
                if w == s:
                    continue
                if w in seen:
                    continue
                if w < s:
                    continue
                stack.append((w, path + [w], seen | {w}))
    return False


def missing_lengths(A, n, deadline):
    adj = coprime_graph(A)
    missing = []
    unknown = []
    for L in odd_lengths_needed(n):
        # a cycle of length L needs at least L vertices
        if len(A) < L:
            missing.append(L)
            continue
        got = has_cycle_len(adj, L, deadline)
        if got is None:
            unknown.append(L)
            break
        if not got:
            missing.append(L)
    return missing, unknown


def extremal(n):
    return [x for x in range(1, n + 1) if x % 2 == 0 or x % 3 == 0]


def check_set(A, n, deadline):
    T = threshold(n)
    if len(A) <= T:
        return {"ok_hypothesis": False}
    missing, unknown = missing_lengths(A, n, deadline)
    return {
        "ok_hypothesis": True,
        "card": len(A),
        "threshold": T,
        "missing": missing,
        "unknown": unknown,
        "counterexample": bool(missing) and not unknown,
    }


def search_n(n, seconds, rng):
    deadline = time.time() + seconds
    T = threshold(n)
    target = T + 1
    base = extremal(n)
    # |base| should equal T
    results = {
        "n": n,
        "threshold": T,
        "extremal_card": len(base),
        "needed_odd_lengths": odd_lengths_needed(n),
        "checked": 0,
        "counterexample": None,
        "timed_out": False,
    }
    # 1. every one-element extension of the extremal set, plus optional swaps of limited size
    outsiders = [x for x in range(1, n + 1) if x not in set(base)]
    candidates = []
    for x in outsiders:
        candidates.append(sorted(base + [x]))
    # 2. replace one base element by two outsiders, keeping size T+1
    if len(outsiders) >= 2:
        for b in base:
            for i, x in enumerate(outsiders):
                for y in outsiders[i + 1:]:
                    candidates.append(sorted([z for z in base if z != b] + [x, y]))
                    if len(candidates) > 4000:
                        break
                if len(candidates) > 4000:
                    break
            if len(candidates) > 4000:
                break
    # 3. random sets of size target
    universe = list(range(1, n + 1))
    for _ in range(200):
        candidates.append(sorted(rng.sample(universe, target)))

    seen = set()
    for A in candidates:
        key = tuple(A)
        if key in seen:
            continue
        seen.add(key)
        if time.time() > deadline:
            results["timed_out"] = True
            break
        rec = check_set(A, n, deadline)
        results["checked"] += 1
        if rec.get("counterexample"):
            results["counterexample"] = {"A": A, "missing": rec["missing"]}
            break
        if rec.get("unknown"):
            results["timed_out"] = True
            break
    results["candidates_considered"] = len(seen)
    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=6)
    ap.add_argument("--n-max", type=int, default=36)
    ap.add_argument("--seconds-per-n", type=float, default=20)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    t0 = time.time()
    rows = []
    hit = None
    for n in range(args.n_min, args.n_max + 1):
        print("n", n, flush=True)
        row = search_n(n, args.seconds_per_n, rng)
        rows.append(row)
        print({k: row[k] for k in row if k != "needed_odd_lengths"}, flush=True)
        if row["counterexample"]:
            hit = row
            break
    receipt = {
        "n_min": args.n_min,
        "n_max": args.n_max,
        "elapsed_sec": round(time.time() - t0, 3),
        "hit": hit,
        "rows": rows,
        "note": "This is a structured sample, not an exhaustive subset enumeration, except insofar as every one-point extension of the 2-or-3 extremal set is included.",
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)


if __name__ == "__main__":
    main()
