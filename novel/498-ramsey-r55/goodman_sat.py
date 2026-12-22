#!/usr/bin/env python3
"""Goodman dichotomy split SAT search for the order-3 orbit family
at 45 vertices (Atlas #498).  Requires python-sat; NOT part of CI.

Usage: python3 goodman_sat.py BRANCH [SOLVER] [--codeg13] [--deg-sort]
       [--zcount=T] [--deg0=D] [--deg1=D] [--proof=PATH]  (cube splits; DRUP proof on UNSAT)
  BRANCH = internal-11|internal-12|internal-13 |
           cross-11|cross-12|cross-13 | conf | base
  SOLVER = cadical (default) | glucose | maple | minisat

Split (Goodman identity + dichotomy, proved arithmetically in
Goodman45.lean; dichotomy formulation credited to
spectral_interlacer, rStation 2026, Prop. 3.1): a (5,5)-good
coloring of K45 either has a pair of monochromatic codegree
11, 12 or 13 (witness branch; <= 13 by the imported R(3,5) = 14),
or is a conference graph srg(45,22,10,11) (all degrees 22, all
mono codegrees 10).  In the free C3 orbit family (15 orbits,
330 variables) a witness pair is, up to orbit permutation,
per-orbit rephasing and complement, internal ((0,0),(0,1)) or
cross ((0,0),(1,0)) with red witness edge -- verified in
check_goodman.py.  The seven branches above therefore cover the
orbit family; `base` is the unsplit encoding of PR #178.

Clauses: no monochromatic K5 on any 5-subset (814,296 clauses
after orbit-variable deduplication), degree window [20,24] per
orbit (imported R(4,5) = 25, search pruning only), z-sorted and
phase-gauge symmetry breaking compatible with the branch, and the
branch constraint (witness common-red count, or conference
degrees/codegrees).

Options (redundant constraints, all labelled pruning):
  --codeg13   every pair type has mono codegree <= 13
              (conditional cardinality via clause augmentation)
  --deg-sort  degrees nonincreasing within equal-z runs
              (totalizer outputs; WLOG by orbit permutation)

A timeout is UNKNOWN, never UNSAT.  Recorded runs are in
cert_goodman.json / README.md.
"""
import itertools
import json
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153, Glucose3, MapleCM, Minisat22

K = 15
N = 45
VERTS = [(i, p) for i in range(K) for p in range(3)]


def zvar(i):
    return i + 1


def evar(i, j, d):
    assert i < j
    return 16 + 3 * (j * (j - 1) // 2 + i) + (d % 3)


def edge_var(u, v):
    i, p = u
    j, q = v
    if i == j:
        return zvar(i)
    if i < j:
        return evar(i, j, q - p)
    return evar(j, i, p - q)


def k5_clauses():
    clauses = set()
    for S in itertools.combinations(range(N), 5):
        vs = tuple(sorted({edge_var(VERTS[a], VERTS[b])
                           for a, b in itertools.combinations(S, 2)}))
        clauses.add(tuple(-v for v in vs))
        clauses.add(vs)
    return [list(c) for c in clauses]


class Enc:
    def __init__(self):
        self.clauses = k5_clauses()
        self.top = 330
        print(f"k5 clauses {len(self.clauses)}", flush=True)

    def new(self):
        self.top += 1
        return self.top

    def add(self, c):
        self.clauses.append(list(c))

    def card(self, lits, lo=None, hi=None, cond=None):
        """Cardinality bounds on lits; if cond is a literal, the
        bounds are enforced only when cond is true (every encoding
        clause is augmented with -cond)."""
        for bound, fn in ((hi, CardEnc.atmost), (lo, CardEnc.atleast)):
            if bound is None:
                continue
            enc = fn(lits=lits, bound=bound, top_id=self.top,
                     encoding=EncType.seqcounter)
            # bound=0 encodings report nv=0; never let top regress,
            # or later auxiliary variables collide with existing ones
            # (caught by the row-type cube probe, Dec 22 2026).
            self.top = max(self.top, enc.nv)
            if cond is None:
                self.clauses += enc.clauses
            else:
                self.clauses += [c + [-cond] for c in enc.clauses]

    def copy(self, v):
        c = self.new()
        self.add([-c, v])
        self.add([c, -v])
        return c

    def and_var(self, a, b):
        c = self.new()
        self.add([-c, a])
        self.add([-c, b])
        self.add([c, -a, -b])
        return c

    def degree_lits(self, i):
        lits = [zvar(i), self.copy(zvar(i))]
        for j in range(K):
            if j == i:
                continue
            for d in range(3):
                lits.append(evar(min(i, j), max(i, j), d))
        assert len(lits) == 44
        return lits

    def common_lits(self, u, v, red=True):
        lits = []
        for w in VERTS:
            if w == u or w == v:
                continue
            a = edge_var(u, w)
            b = edge_var(v, w)
            if not red:
                a, b = -a, -b
            if a == b:
                lits.append(a)
            else:
                lits.append(self.and_var(a, b))
        return lits

    def gauge(self, skip=()):
        # canonical patterns 000,001,011,111 for e_{0i,*} (rephasing orbit i)
        for i in range(1, K):
            if i in skip:
                continue
            e = [evar(0, i, d) for d in range(3)]
            for pat in [(0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0)]:
                self.add([(-e[t] if pat[t] else e[t]) for t in range(3)])

    def codeg13_all(self):
        pairs = [((i, 0), (i, 1)) for i in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                for d in range(3):
                    pairs.append(((i, 0), (j, d)))
        assert len(pairs) == 330
        for u, v in pairs:
            ev = edge_var(u, v)
            self.card(self.common_lits(u, v, red=True), hi=13, cond=ev)
            self.card(self.common_lits(u, v, red=False), hi=13, cond=-ev)

    def deg_sort(self, lo):
        # Threshold vars g[i][t] <=> deg_i >= 21 + t, both directions
        # via conditional cardinality.  (ITotalizer rhs literals are
        # only implied by the sum, not equivalent -- verified by
        # brute force -- so they cannot be used here.)  Expensive:
        # 8 seqcounter encodings per orbit.
        ge = {}
        for i in range(K):
            lits = self.degree_lits(i)
            ge[i] = []
            for t in range(21, 25):
                g = self.new()
                self.card(lits, lo=t, cond=g)
                self.card(lits, hi=t - 1, cond=-g)
                ge[i].append(g)
        for i in range(lo, K - 1):
            for t in range(4):
                # if z_i = z_{i+1} then deg_i >= deg_{i+1} thresholdwise
                self.add([-ge[i][t], ge[i + 1][t], -zvar(i), -zvar(i + 1)])
                self.add([-ge[i][t], ge[i + 1][t], zvar(i), zvar(i + 1)])

def build(branch, codeg13=False, deg_sort=False, zcount=None,
          deg0=None, deg1=None):
    enc = Enc()
    for i in range(K):
        enc.card(enc.degree_lits(i), lo=20, hi=24)
    if branch.startswith("internal"):
        c = int(branch.split("-")[1])
        enc.add([zvar(0)])
        for i in range(K - 1):
            enc.add([-zvar(i + 1), zvar(i)])
        enc.gauge()
        enc.card(enc.common_lits((0, 0), (0, 1)), lo=c, hi=c)
        sort_lo = 0
    elif branch.startswith("cross"):
        c = int(branch.split("-")[1])
        enc.add([evar(0, 1, 0)])
        enc.add([-zvar(1), zvar(0)])
        for i in range(2, K - 1):
            enc.add([-zvar(i + 1), zvar(i)])
        enc.gauge(skip=(1,))
        enc.card(enc.common_lits((0, 0), (1, 0)), lo=c, hi=c)
        sort_lo = 2
    elif branch == "conf":
        for i in range(K - 1):
            enc.add([-zvar(i + 1), zvar(i)])
        enc.gauge()
        for i in range(K):
            enc.card(enc.degree_lits(i), lo=22, hi=22)
        pairs = [((i, 0), (i, 1)) for i in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                for d in range(3):
                    pairs.append(((i, 0), (j, d)))
        assert len(pairs) == 330
        for u, v in pairs:
            # mono codegree 10 <=> common red + edge bit = 11
            enc.card(enc.common_lits(u, v) + [edge_var(u, v)], lo=11, hi=11)
        sort_lo = 0
    elif branch == "base":
        enc.add([zvar(0)])
        for i in range(K - 1):
            enc.add([-zvar(i + 1), zvar(i)])
        enc.gauge()
        sort_lo = 0
    else:
        raise ValueError(branch)
    if zcount is not None:
        enc.card([zvar(i) for i in range(K)], lo=zcount, hi=zcount)
    if deg0 is not None:
        enc.card(enc.degree_lits(0), lo=deg0, hi=deg0)
    if deg1 is not None:
        enc.card(enc.degree_lits(1), lo=deg1, hi=deg1)
    if codeg13:
        enc.codeg13_all()
    if deg_sort:
        enc.deg_sort(sort_lo)
    print(f"{branch} codeg13={codeg13} deg_sort={deg_sort} "
          f"zcount={zcount} deg0={deg0} deg1={deg1} "
          f"vars {enc.top} clauses {len(enc.clauses)}", flush=True)
    return enc


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    opts = [a for a in sys.argv[1:] if a.startswith("--")]
    branch = args[0]
    solver_name = args[1] if len(args) > 1 else "cadical"
    def optval(name):
        for o in opts:
            if o.startswith(name + "="):
                return int(o.split("=")[1])
        return None
    enc = build(branch, codeg13="--codeg13" in opts,
                deg_sort="--deg-sort" in opts,
                zcount=optval("--zcount"), deg0=optval("--deg0"),
                deg1=optval("--deg1"))
    Solver = {"cadical": Cadical153, "glucose": Glucose3,
              "minisat": Minisat22, "maple": MapleCM}[solver_name]
    proof_path = None
    for o in opts:
        if o.startswith("--proof="):
            proof_path = o.split("=", 1)[1]
    s = Solver(with_proof=proof_path is not None)
    for c in enc.clauses:
        s.add_clause(c)
    t0 = time.time()
    res = s.solve()
    print(f"RESULT {branch} {solver_name} sat={res} "
          f"time={time.time() - t0:.1f}s stats={s.accum_stats()}", flush=True)
    if res is False and proof_path:
        proof = s.get_proof()
        with open(proof_path, "w") as f:
            for line in proof:
                f.write(line + "\n")
        print(f"proof written {proof_path} lines={len(proof)}", flush=True)
    if res:
        model = set(s.get_model())
        rows = []
        for a in range(N):
            mask = 0
            for b in range(N):
                if a != b and edge_var(VERTS[a], VERTS[b]) in model:
                    mask |= 1 << b
            rows.append(mask)
        mono = [S for S in itertools.combinations(range(N), 5)
                if len({(rows[a] >> b) & 1
                        for a, b in itertools.combinations(S, 2)}) == 1]
        print("mono", len(mono))
        print(json.dumps(rows))
        with open(f"/tmp/goodman_sol_{branch}.json", "w") as f:
            f.write(json.dumps({"branch": branch, "rows": rows}))


if __name__ == "__main__":
    main()
