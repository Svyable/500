#!/usr/bin/env python3
"""DRAT-feasibility / row-type cube probe for orbit-45 (Atlas #498).

Requires python-sat; NOT part of CI.  A timeout is UNKNOWN, never
UNSAT.  No result here closes R(5,5) or any Goodman branch unless
every cube of a branch is UNSAT with a retained, checked proof.

Row-type split (internal witness branch): gauge forces the orbit-0
row patterns e_{0j} into {000,001,011,111} (weights 0,1,2,3).
With a=#weight3, b=#weight2, c=#weight1, d=#weight0 over the 14
other orbits, z_0=1 gives
    a+b+c+d = 14,   deg_0 = 2 + 3a+2b+c,
    internal codegree = 1 + 3a + b
(pairCount of a weight-w pattern is 0,0,1,3 for w=0,1,2,3).
Hence each (codegree, deg_0) pair splits into the exact finite
type list enumerated in check_drat_wall.py; e.g. internal-13
deg_0=23 is exactly (4,0,9,1),(3,3,6,2),(2,6,3,3),(1,9,0,4).
Type cubes are imposed under distinct assumption literals on one
shared encoding, so learned clauses carry across cubes.

Usage:
  python3 drat_probe.py calib   # internal-13 deg0=20 + DRUP proof stats
  python3 drat_probe.py types   # internal-13 deg0=23/24 type cubes, 30k-conflict budget each
"""
import hashlib
import json
import sys
import threading
import time

from pysat.solvers import Cadical153

import goodman_sat as G

TYPES = {
    23: [(4, 0, 9, 1), (3, 3, 6, 2), (2, 6, 3, 3), (1, 9, 0, 4)],
    24: [(4, 0, 10, 0), (3, 3, 7, 1), (2, 6, 4, 2), (1, 9, 1, 3)],
}


def type_lits(enc):
    inds = {0: [], 1: [], 2: [], 3: []}
    for j in range(1, 15):
        e = [G.evar(0, j, t) for t in range(3)]
        inds[3].append(e[0])
        inds[2].append(enc.and_var(e[1], -e[0]))
        inds[1].append(enc.and_var(e[2], -e[1]))
        inds[0].append(-e[2])
    return inds


def solve_limited(s, limit, assumptions=()):
    timer = threading.Timer(limit, s.interrupt)
    t0 = time.time()
    timer.start()
    res = s.solve_limited(assumptions=list(assumptions),
                          expect_interrupt=True)
    timer.cancel()
    return res, time.time() - t0


def calib():
    enc = G.build("internal-13", codeg13=True, deg0=20)
    s = Cadical153(with_proof=True)
    for cl in enc.clauses:
        s.add_clause(cl)
    res, dt = solve_limited(s, 300)
    out = {"label": "calib-internal13-deg20-proof", "vars": enc.top,
           "clauses": len(enc.clauses), "solve_s": round(dt, 1),
           "result": "SAT" if res else "UNSAT" if res is False
           else "UNKNOWN", "stats": s.accum_stats()}
    if res is False:
        proof = s.get_proof()
        txt = "\n".join(proof) + "\n"
        out.update(
            proof_lines=len(proof), proof_bytes=len(txt.encode()),
            proof_sha256=hashlib.sha256(txt.encode()).hexdigest(),
            proof_adds=sum(1 for l in proof if not l.startswith("d ")),
            proof_dels=sum(1 for l in proof if l.startswith("d ")),
            proof_last=proof[-1] if proof else None,
            proof_max_width=max(len(l.split()) - 1 for l in proof
                                if not l.startswith("d ")))
    print(json.dumps(out), flush=True)
    s.delete()


def types(budget=30000):
    for deg, rows in TYPES.items():
        t0 = time.time()
        enc = G.build("internal-13", codeg13=True, deg0=deg)
        inds = type_lits(enc)
        assumps = []
        for rt in rows:
            a = enc.new()
            assumps.append(a)
            for w, cnt in zip((3, 2, 1, 0), rt):
                enc.card(inds[w], lo=cnt, hi=cnt, cond=a)
        print(json.dumps({"deg": deg, "vars": enc.top,
                          "clauses": len(enc.clauses),
                          "build_s": round(time.time() - t0, 1)}),
              flush=True)
        s = Cadical153()
        for cl in enc.clauses:
            s.add_clause(cl)
        for rt, a in zip(rows, assumps):
            prev = s.accum_stats()
            # deterministic conflict budget: wall-clock interrupt
            # did not fire inside solve_limited in the Dec 22 probe
            s.conf_budget(budget)
            t0 = time.time()
            res = s.solve_limited(assumptions=[a],
                                  expect_interrupt=True)
            dt = time.time() - t0
            st = s.accum_stats()
            print(json.dumps({
                "label": f"internal13-deg{deg}-type{rt}",
                "result": "SAT" if res else "UNSAT" if res is False
                else "UNKNOWN",
                "conf_budget": budget, "solve_s": round(dt, 1),
                "stats_delta": {k: st[k] - prev.get(k, 0)
                                for k in st}}), flush=True)
        s.delete()


if __name__ == "__main__":
    if sys.argv[1] == "calib":
        calib()
    elif sys.argv[1] == "types":
        types()
    else:
        raise SystemExit(__doc__)
