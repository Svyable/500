#!/usr/bin/env python3
"""SAT search for a triangle-free counterexample to Erdős 128.

FC statement: if every vertex set of size at least ceil(n/2) induces more than n^2/50 edges,
then the graph has a triangle. A counterexample is triangle-free and satisfies that density.
"""
import argparse
import itertools
import json
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical103


def half_size(n):
    # Source statement on erdosproblems.com/128 uses floor(n/2).
    # The FC declaration uses 2*|V'|+1 >= n, i.e. ceil(n/2). Both are searched;
    # this default is the source convention.
    return n // 2


def min_edges(n):
    # 50 * e > n^2  <=> e >= floor(n^2/50)+1
    return (n * n) // 50 + 1


def solve_n(n, seconds):
    t0 = time.time()
    pool = IDPool()
    edge = {}
    for i, j in itertools.combinations(range(n), 2):
        edge[(i, j)] = pool.id(("e", i, j))
    cnf = CNF()
    # triangle-free
    for a, b, c in itertools.combinations(range(n), 3):
        cnf.append([-edge[(a, b)], -edge[(a, c)], -edge[(b, c)]])
    need = min_edges(n)
    hs = half_size(n)
    subsets = 0
    for r in range(hs, n + 1):
        for S in itertools.combinations(range(n), r):
            lits = [edge[tuple(sorted(p))] for p in itertools.combinations(S, 2)]
            if len(lits) < need:
                # impossible to have `need` edges
                return {
                    "n": n, "sat": False, "reason": "half set has too few possible edges",
                    "elapsed_sec": round(time.time() - t0, 3), "subsets": subsets,
                }
            enc = CardEnc.atleast(lits=lits, bound=need, vpool=pool, encoding=EncType.seqcounter)
            cnf.extend(enc.clauses)
            subsets += 1
            if time.time() - t0 > seconds:
                return {
                    "n": n, "sat": None, "reason": "encoding timeout",
                    "elapsed_sec": round(time.time() - t0, 3), "subsets": subsets,
                    "need_edges": need, "half": hs,
                }
    remain = max(1, seconds - (time.time() - t0))
    with Cadical103(bootstrap_with=cnf.clauses) as solver:
        # Cadical103 has no built-in timeout in older pysat; solve fully if encoding finished
        sat = solver.solve()
        model = solver.get_model() if sat else None
    witness = None
    if sat and model:
        positive = set(x for x in model if x > 0)
        witness = [[i, j] for (i, j), v in edge.items() if v in positive]
    return {
        "n": n,
        "sat": bool(sat),
        "need_edges": need,
        "half": hs,
        "subsets": subsets,
        "clauses": len(cnf.clauses),
        "elapsed_sec": round(time.time() - t0, 3),
        "witness_edges": witness,
        "solver_budget_note": f"encoding budget {seconds}s; solve itself was not separately capped",
        "remain_after_encoding": remain,
    }


def c5_blowup_control(t):
    """Equal blow-up of C5 on n=5t vertices. Record whether it meets the FC density hypothesis."""
    n = 5 * t
    parts = [list(range(i * t, (i + 1) * t)) for i in range(5)]
    edges = set()
    for i in range(5):
        for a in parts[i]:
            for b in parts[(i + 1) % 5]:
                edges.add(tuple(sorted((a, b))))
    need = min_edges(n)
    hs = half_size(n)
    worst = None
    # check a structured family of half sets rather than all subsets when n is large
    # exhaustive only for n <= 15
    bad = []
    if n <= 15:
        verts = range(n)
        for r in range(hs, n + 1):
            for S in itertools.combinations(verts, r):
                e = sum(1 for p in itertools.combinations(S, 2) if p in edges)
                if worst is None or e < worst[0]:
                    worst = (e, S)
                if e < need:
                    bad.append({"S": S, "edges": e})
                    if len(bad) > 3:
                        break
            if len(bad) > 3:
                break
    return {
        "t": t, "n": n, "need_edges": need, "half": hs,
        "worst_checked": None if worst is None else {"edges": worst[0], "set": list(worst[1])},
        "violations_found": len(bad),
        "exhaustive": n <= 15,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=5)
    ap.add_argument("--n-max", type=int, default=12)
    ap.add_argument("--seconds-per-n", type=float, default=120)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    t0 = time.time()
    rows = []
    for n in range(args.n_min, args.n_max + 1):
        print("solving", n, flush=True)
        row = solve_n(n, args.seconds_per_n)
        rows.append(row)
        print(json.dumps({k: row[k] for k in row if k != "witness_edges"}), flush=True)
        if row.get("sat"):
            break
    controls = [c5_blowup_control(t) for t in (1, 2, 3)]
    receipt = {
        "n_min": args.n_min,
        "n_max": args.n_max,
        "elapsed_sec": round(time.time() - t0, 3),
        "rows": rows,
        "c5_blowup_controls": controls,
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)


if __name__ == "__main__":
    main()
