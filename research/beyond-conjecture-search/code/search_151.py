#!/usr/bin/env python3
"""Search for a counterexample to Erdős 151.

tau(G) is the clique transversal number for maximal cliques of size at least 2.
H(n) is the minimum independence number of a triangle-free graph on n vertices.
A counterexample has tau(G) > n - H(n).

H(n) is computed by SAT for the requested n, using the definition directly:
there exists a triangle-free graph with independence number < k, minimized.
"""
import argparse
import itertools
import json
import random
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical103


def edge_vars(n, pool):
    edge = {}
    for i, j in itertools.combinations(range(n), 2):
        edge[(i, j)] = pool.id(("e", i, j))
    return edge


def triangle_free_clauses(n, edge):
    clauses = []
    for a, b, c in itertools.combinations(range(n), 3):
        clauses.append([-edge[(a, b)], -edge[(a, c)], -edge[(b, c)]])
    return clauses


def independence_at_most_clauses(n, edge, alpha, pool):
    """Every (alpha+1)-set has at least one edge."""
    clauses = []
    k = alpha + 1
    if k > n:
        return clauses
    for S in itertools.combinations(range(n), k):
        clauses.append([edge[tuple(sorted(p))] for p in itertools.combinations(S, 2)])
    return clauses


def exists_triangle_free_alpha_le(n, alpha, seconds):
    t0 = time.time()
    pool = IDPool()
    edge = edge_vars(n, pool)
    cnf = CNF()
    cnf.extend(triangle_free_clauses(n, edge))
    # encoding the independent-set constraints can be huge
    k = alpha + 1
    count = 0
    if k <= n:
        for S in itertools.combinations(range(n), k):
            cnf.append([edge[tuple(sorted(p))] for p in itertools.combinations(S, 2)])
            count += 1
            if time.time() - t0 > seconds:
                return None, {"reason": "encode timeout", "clauses_partial": count}
    with Cadical103(bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve()
    return bool(sat), {"elapsed_sec": round(time.time() - t0, 3), "indep_clauses": count, "sat": bool(sat)}


def compute_H(n, seconds):
    """H(n) = min alpha(G) over triangle-free G on n vertices.
    Binary search the smallest alpha such that some triangle-free graph has alpha <= that value.
    """
    t0 = time.time()
    # lower bound 1, upper bound n
    lo, hi = 1, n
    log = []
    # find minimal a such that exists triangle-free with alpha <= a
    # first ensure hi works
    while lo < hi:
        if time.time() - t0 > seconds:
            return None, log, True
        mid = (lo + hi) // 2
        sat, info = exists_triangle_free_alpha_le(n, mid, max(1, seconds - (time.time() - t0)))
        log.append({"alpha_cap": mid, "sat": sat, "info": info})
        if sat is None:
            return None, log, True
        if sat:
            hi = mid
        else:
            lo = mid + 1
    return lo, log, False


def maximal_cliques_big(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    # Bron-Kerbosch
    cliques = []

    def bk(R, P, X):
        if not P and not X:
            if len(R) >= 2:
                cliques.append(frozenset(R))
            return
        for v in list(P):
            bk(R | {v}, P & adj[v], X & adj[v])
            P.remove(v)
            X.add(v)

    bk(set(), set(range(n)), set())
    return cliques


def clique_transversal_number(n, edges, deadline):
    cliques = maximal_cliques_big(n, edges)
    if not cliques:
        return 0, 0
    # exact hitting set by dancing / branch
    cliques = sorted(cliques, key=len)
    best = n

    def search(remaining, used):
        nonlocal best
        if time.time() > deadline:
            raise TimeoutError
        if used >= best:
            return
        if not remaining:
            best = used
            return
        # pick a clique, branch on its vertices
        c = min(remaining, key=len)
        for v in c:
            new_rem = [d for d in remaining if v not in d]
            search(new_rem, used + 1)

    try:
        search(cliques, 0)
        return best, len(cliques)
    except TimeoutError:
        return None, len(cliques)


def random_graph(n, p, rng):
    edges = []
    for i, j in itertools.combinations(range(n), 2):
        if rng.random() < p:
            edges.append((i, j))
    return edges


def local_search(n, H, seconds, rng):
    deadline = time.time() + seconds
    target = n - H  # counterexample needs tau > target
    best = {"tau": -1, "edges": None, "cliques": None}
    trials = 0
    while time.time() < deadline:
        p = rng.choice([0.2, 0.35, 0.5, 0.65, 0.8])
        edges = random_graph(n, p, rng)
        # mild local improvement: flip edges to increase tau, with a cap
        tau, ncliq = clique_transversal_number(n, edges, min(deadline, time.time() + 2))
        trials += 1
        if tau is None:
            continue
        if tau > best["tau"]:
            best = {"tau": tau, "edges": edges, "cliques": ncliq, "p": p}
        if tau > target:
            return {
                "counterexample": True,
                "n": n,
                "H": H,
                "tau": tau,
                "threshold": target,
                "edges": edges,
                "trials": trials,
            }
        # try a few random flips from this graph
        for _ in range(8):
            if time.time() > deadline:
                break
            i, j = sorted(rng.sample(range(n), 2))
            if (i, j) in edges:
                edges2 = [e for e in edges if e != (i, j)]
            else:
                edges2 = edges + [(i, j)]
            tau2, ncliq2 = clique_transversal_number(n, edges2, min(deadline, time.time() + 1.5))
            trials += 1
            if tau2 is None:
                continue
            if tau2 >= tau:
                edges, tau = edges2, tau2
                if tau > best["tau"]:
                    best = {"tau": tau, "edges": edges, "cliques": ncliq2}
                if tau > target:
                    return {
                        "counterexample": True,
                        "n": n,
                        "H": H,
                        "tau": tau,
                        "threshold": target,
                        "edges": edges,
                        "trials": trials,
                    }
    return {
        "counterexample": False,
        "n": n,
        "H": H,
        "best_tau": best["tau"],
        "threshold": target,
        "trials": trials,
        "best_edges": best["edges"],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n-min", type=int, default=6)
    ap.add_argument("--n-max", type=int, default=16)
    ap.add_argument("--seconds-H", type=float, default=30)
    ap.add_argument("--seconds-search", type=float, default=20)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    t0 = time.time()
    rows = []
    hit = None
    for n in range(args.n_min, args.n_max + 1):
        print("H for", n, flush=True)
        H, log, timed = compute_H(n, args.seconds_H)
        row = {"n": n, "H": H, "H_timed_out": timed, "H_log": log}
        if H is None:
            rows.append(row)
            print(row, flush=True)
            continue
        print("search n", n, "H", H, "need tau >", n - H, flush=True)
        search = local_search(n, H, args.seconds_search, rng)
        row["search"] = {k: search[k] for k in search if k not in ("edges", "best_edges")}
        if search.get("counterexample"):
            row["search"]["edges"] = search["edges"]
            hit = row
            rows.append(row)
            break
        rows.append(row)
        print(row["search"], flush=True)
    receipt = {
        "n_min": args.n_min,
        "n_max": args.n_max,
        "elapsed_sec": round(time.time() - t0, 3),
        "hit": None if hit is None else {"n": hit["n"], "H": hit["H"], "search": hit["search"]},
        "rows": rows,
        "note": "Local search is not exhaustive. H(n) is computed from the definition by SAT when the solver finishes.",
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)


if __name__ == "__main__":
    main()
