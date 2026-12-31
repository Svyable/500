#!/usr/bin/env python3
"""SAT search for a triangle-free Erdős 128 counterexample.

Only sets of size floor(n/2) are constrained. Induced edge counts are monotone,
so larger sets are then automatic. Each solve is conflict-budgeted.
"""
from __future__ import annotations

import argparse
import itertools
import json
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195


def half_size(n: int) -> int:
    return n // 2


def min_edges(n: int) -> int:
    return (n * n) // 50 + 1


def solve_n(n: int, conf_budget: int):
    t0 = time.time()
    pool = IDPool()
    edge = {}
    for i, j in itertools.combinations(range(n), 2):
        edge[(i, j)] = pool.id(("e", i, j))
    cnf = CNF()
    for a, b, c in itertools.combinations(range(n), 3):
        cnf.append([-edge[(a, b)], -edge[(a, c)], -edge[(b, c)]])
    # Symmetry: vertex 0 has degree at least the degree of vertex 1.
    # Degree comparison via sequential counters is optional; a lighter break
    # fixes the neighbours of vertex 0 to be an initial segment only after
    # degree is chosen. Skip heavy symmetry constraints in this encoding.
    need = min_edges(n)
    hs = half_size(n)
    subsets = 0
    for S in itertools.combinations(range(n), hs):
        lits = [edge[tuple(sorted(p))] for p in itertools.combinations(S, 2)]
        if len(lits) < need:
            return {
                "n": n, "status": "UNSAT", "reason": "half set has too few possible edges",
                "elapsed_sec": round(time.time() - t0, 3),
            }
        enc = CardEnc.atleast(lits=lits, bound=need, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(enc.clauses)
        subsets += 1
    encode_sec = time.time() - t0
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        solver.conf_budget(conf_budget)
        sat = solver.solve_limited()
        model = solver.get_model() if sat else None
    status = "SAT" if sat is True else ("UNSAT" if sat is False else "BUDGET")
    witness = None
    if sat and model:
        positive = set(x for x in model if x > 0)
        witness = [[i, j] for (i, j), v in edge.items() if v in positive]
    return {
        "n": n,
        "status": status,
        "need_edges": need,
        "half_floor": hs,
        "subsets": subsets,
        "clauses": len(cnf.clauses),
        "conf_budget": conf_budget,
        "encode_sec": round(encode_sec, 3),
        "elapsed_sec": round(time.time() - t0, 3),
        "witness_edges": witness,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=12)
    ap.add_argument("--n-max", type=int, default=14)
    ap.add_argument("--conf-budget", type=int, default=5_000_000)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rows = []
    t0 = time.time()
    for n in range(args.n_min, args.n_max + 1):
        print("solving", n, flush=True)
        row = solve_n(n, args.conf_budget)
        rows.append(row)
        print(json.dumps({k: row[k] for k in row if k != "witness_edges"}), flush=True)
        if row["status"] == "SAT":
            break
    receipt = {
        "convention": "floor(n/2); only half-size sets constrained",
        "rows": rows,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)


if __name__ == "__main__":
    main()
