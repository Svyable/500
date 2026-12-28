#!/usr/bin/env python3
"""Source-convention Erdős 128 search with a solver conflict budget."""
import itertools
import json
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical103


def half_size(n):
    return n // 2  # floor, as on erdosproblems.com/128


def min_edges(n):
    return (n * n) // 50 + 1


def solve_n(n, conf_budget):
    t0 = time.time()
    pool = IDPool()
    edge = {}
    for i, j in itertools.combinations(range(n), 2):
        edge[(i, j)] = pool.id(("e", i, j))
    cnf = CNF()
    for a, b, c in itertools.combinations(range(n), 3):
        cnf.append([-edge[(a, b)], -edge[(a, c)], -edge[(b, c)]])
    need = min_edges(n)
    hs = half_size(n)
    subsets = 0
    for r in range(hs, n + 1):
        for S in itertools.combinations(range(n), r):
            lits = [edge[tuple(sorted(p))] for p in itertools.combinations(S, 2)]
            if len(lits) < need:
                return {"n": n, "status": "UNSAT", "reason": "too few possible edges",
                        "elapsed_sec": round(time.time() - t0, 3)}
            enc = CardEnc.atleast(lits=lits, bound=need, vpool=pool, encoding=EncType.seqcounter)
            cnf.extend(enc.clauses)
            subsets += 1
    with Cadical103(bootstrap_with=cnf.clauses) as solver:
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
        "elapsed_sec": round(time.time() - t0, 3),
        "witness_edges": witness,
    }


def main():
    rows = []
    for n, budget in ((12, 2_000_000), (13, 2_000_000), (14, 1_000_000)):
        print("solving", n, flush=True)
        row = solve_n(n, budget)
        rows.append(row)
        print({k: row[k] for k in row if k != "witness_edges"}, flush=True)
        if row["status"] == "SAT":
            break
    receipt = {
        "convention": "source floor(n/2), more than n^2/50 edges, triangle-free counterexample",
        "rows": rows,
    }
    with open("/tmp/bc-search/receipts/128-bounded.json", "w") as f:
        json.dump(receipt, f, indent=2)


if __name__ == "__main__":
    main()
