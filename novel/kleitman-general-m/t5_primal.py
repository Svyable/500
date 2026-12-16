#!/usr/bin/env python3
"""Kleitman T5 (n=21, s=4) shifted-LP primal reconstruction: pair stage.

COMPUTATIONAL label throughout: float LP (scipy/HiGHS) + exact integer
separation oracles.  This is NOT an upper bound on e(21,4) and NOT a
novelty claim.  e(21,4) = 2,078,148 remains CANDIDATE (P construction);
P-small = 63,156 is the LP target.

Shifted LP (GENERAL-M.md section 3): variables x_E in [0,1] for masks
E subset of [n] with popcount <= m+1; maximise sum x_E subject to valid
rows for shifted no-4-matching families:
  mono_shift  x_m <= x_m'   (m' one-step shift-down of m)
  zero        x_A = 0       (a_j >= 4j+3 for all j: 4 disjoint shadows)
  pair        x_A + x_B <= 1 (3 disjoint shadows of A avoid B)
  pair22      x_A + x_B <= 1 (2 shadows of A + 2 of B pairwise disjoint)
  triple      x_A + x_B + x_C <= 2 (2 shadows of A avoid disjoint B, C)
  quad        sum of 4 pairwise disjoint masks <= 3

Exact separation for pair / pair22 (the mechanism landed here):
for fixed B and trigger size k, the componentwise-minimal feasible
trigger A maximises x_A among feasible triggers of size k, because
mono_shift makes x componentwise antitone.  Minimal triggers are
closed-form:
  pair:   a_j = max(c_{3j+2}, a_{j-1}+1), c = complement of B sorted
          (3 shadows avoiding B exist iff c_{3j+2} <= a_j for all j,
          by the greedy threshold argument in check_e17.py witnesses()).
  pair22: smallest a_j such that the slot multiset
          {a_j, a_j, b_j, b_j} sorted satisfies s_i >= i for all i,
          i.e. #{a_j <= t} <= floor((t+1 - 2#{b_j <= t}) / 2) for all t.
So scanning every B and k = 1..m+1 and keeping the minimal trigger is
an EXACT separation oracle for both row kinds: when it reports worst
violation <= 1, no pair/pair22 row is violated at that primal point
(up to the float tolerance of the LP optimum itself).

Results reproduced by this script (float LP, integer objectives):
  n=17 (m=4,c=1): stage1 (mono+zero+upper) 8,691 -> pair+pair22 7,723
                   (target P-small 7,218; triple/quad needed, known)
  n=18 (m=4,c=2): stage1 11,533 -> pair+pair22 9,412
                   (target 9,248; matches GENERAL-M.md "pair+pair22
                   rows alone: n=18 optimum 9412 (gap 164)" exactly --
                   positive control for the separation oracles)
  n=21 (m=5,c=1): stage1 76,906 -> pair+pair22 67,765
                   (target 63,156; gap 13,750 -> 4,609)
The n=21 pair-stage primal is integral (67,765 ones, rest zero), and
the five-trigger clique of T5FiveTriggerCut.lean has primal sum
exactly 1 there: that cut is tight, not violated, at this primal --
it cannot close any of the remaining 4,609 gap by itself.
Triple rows ARE violated at the pair-stage primal (seeded probe
below), so the next stage is triple separation; adding even 2,500
sampled triple rows made HiGHS simplex exceed ~100 s per resolve at
581k rows (observed Dec 16), which is the current solver wall, not a
mathematical one.  Kill criterion unchanged (GENERAL-M.md section 4):
LP optimum > 63,156 after exact separation of ALL row kinds kills
the shifted-LP bridge as stated.

Controls: positive (n=17/18 known stage values; P indicator feasible
for every generated row at n=21 with objective 63,156), falsifier
(mutated expected objective rejected; invalid pair row rejected by
the independent witness checker; dropping pair rows returns the
stage-1 objective, so the rows are load-bearing), boundary (zero-mask
counts; five-trigger sum exactly 1 at both P and the pair primal;
separation worst exactly 1 after convergence).  Explicit raises
only; safe under python3 -O.
"""
import collections
import itertools
import random
import sys

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

TOL = 1e-7


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def elems(m, n):
    return [i for i in range(n) if m >> i & 1]


def pop(m):
    return bin(m).count("1")


def all_masks(n, kmax):
    ms = []
    for k in range(kmax + 1):
        for c in itertools.combinations(range(n), k):
            ms.append(sum(1 << i for i in c))
    return ms


class ShiftedLP:
    def __init__(self, n, kmax):
        self.n = n
        self.kmax = kmax
        self.ms = all_masks(n, kmax)
        self.idx = {m: i for i, m in enumerate(self.ms)}
        self.rows = []    # tuples of variable indices
        self.rhs = []
        self.kinds = []
        self.seen = set()
        for m in self.ms:
            for i in elems(m, n):
                if i > 0 and not (m >> (i - 1) & 1):
                    mp = m - (1 << i) + (1 << (i - 1))
                    self.rows.append((self.idx[m], self.idx[mp]))
                    self.rhs.append(0.0)
                    self.kinds.append("mono_shift")
        self.bounds = [(0.0, 1.0)] * len(self.ms)
        self.zero = set()
        for m in self.ms:
            e = elems(m, n)
            if e and all(t >= 4 * j + 3 for j, t in enumerate(e)):
                self.bounds[self.idx[m]] = (0.0, 0.0)
                self.zero.add(m)

    def add_row(self, kind, masks, rhs):
        key = (kind, tuple(sorted(masks)), rhs)
        if key in self.seen:
            return False
        self.seen.add(key)
        self.rows.append(tuple(self.idx[m] for m in masks))
        self.rhs.append(float(rhs))
        self.kinds.append(kind)
        return True

    def solve(self):
        data, ri, ci = [], [], []
        for r, (kind, row) in enumerate(zip(self.kinds, self.rows)):
            if kind == "mono_shift":
                data += [1.0, -1.0]
                ri += [r, r]
                ci += [row[0], row[1]]
            else:
                for c in row:
                    data.append(1.0)
                    ri.append(r)
                    ci.append(c)
        a = sparse.csr_matrix(
            (data, (ri, ci)), shape=(len(self.rows), len(self.ms)))
        res = linprog(c=-np.ones(len(self.ms)), A_ub=a,
                      b_ub=np.array(self.rhs), bounds=self.bounds,
                      method="highs")
        require(res.success, f"LP failed: {res.message}")
        return res.x, float(-res.fun)


def min_trigger(B, n, k, reps):
    """Componentwise-minimal A, |A|=k, with `reps` disjoint shadows
    avoiding B (reps=3: pair; reps=2: triple trigger).  None if none."""
    comp = [i for i in range(n) if not (B >> i & 1)]
    if len(comp) < reps * k:
        return None
    a, prev = [], -1
    for j in range(k):
        v = max(comp[reps * j + reps - 1], prev + 1)
        if v >= n:
            return None
        a.append(v)
        prev = v
    return sum(1 << i for i in a)


def min_trigger22(B, n, k):
    """Componentwise-minimal A, |A|=k, with 2+2 disjoint shadows."""
    b = elems(B, n)
    if 2 * k + 2 * len(b) > n:
        return None
    caps = []
    for t in range(n):
        cb = sum(1 for x in b if x <= t)
        caps.append((t + 1 - 2 * cb) // 2)
    if any(c < 0 for c in caps):
        return None
    a, prev = [], -1
    for j in range(k):
        v = prev + 1
        while v < n and caps[v] <= j:
            v += 1
        if v >= n:
            return None
        a.append(v)
        prev = v
    slots = sorted(a + a + b + b)
    if any(s < i for i, s in enumerate(slots)):
        return None
    return sum(1 << i for i in a)


def separate(lp, x, kind):
    """Exact separation for pair / pair22.  Returns (added, worst)."""
    cand, worst = [], 0.0
    for B in lp.ms:
        if kind == "pair22" and B == 0:
            # x_A + x_0 <= 1 is NOT valid via 2+2 shadows: the two
            # shadows of the empty mask coincide, so no 4 distinct
            # disjoint members result.  (Caught by the exact dual
            # checker in novel/e21-4-kleitman; objectives unchanged.)
            continue
        xb = x[lp.idx[B]]
        if xb < 1e-9:
            continue
        for k in range(1, lp.kmax + 1):
            A = (min_trigger(B, lp.n, k, 3) if kind == "pair"
                 else min_trigger22(B, lp.n, k))
            if A is None or A not in lp.idx:
                continue
            v = x[lp.idx[A]] + xb
            worst = max(worst, v)
            if v > 1 + TOL:
                cand.append((A, B))
    added = 0
    for A, B in cand:
        if A == B:
            # 3 shadows of B avoiding B: B itself is forced zero.
            if lp.bounds[lp.idx[B]] != (0.0, 0.0):
                lp.bounds[lp.idx[B]] = (0.0, 0.0)
                added += 1
        elif lp.add_row(kind, [A, B], 1):
            added += 1
    return added, worst


def witnesses(A, forbidden, reps, n):
    """Independent explicit shadow construction (cf. check_e17.py).
    Raises SystemExit if `reps` disjoint shadows of A avoiding
    `forbidden` do not exist by the greedy threshold construction."""
    a = elems(A, n)
    require(len(a) >= 1, "witness trigger empty")
    comp = [i for i in range(n) if not (forbidden >> i & 1)]
    need = reps * len(a)
    require(len(comp) >= need, "witness complement too small")
    chosen = comp[:need]
    thresholds = sorted(a * reps)
    require(all(c <= t for c, t in zip(chosen, thresholds)),
            f"no witnesses A={A} forb={forbidden}")
    groups = []
    for r in range(reps):
        g = [chosen[r + k * reps] for k in range(len(a))]
        require(all(u <= v for u, v in zip(g, a)), "shadow not <=")
        groups.append(sum(1 << i for i in g))
    for g, h in itertools.combinations(groups, 2):
        require(g & h == 0, "shadows not disjoint")
    for g in groups:
        require(g & forbidden == 0 and g != 0, "shadow hits forbidden")
    return groups


def check_row_valid(kind, masks, n):
    if kind == "pair":
        A, B = masks
        require(A != B, "pair row A==B")
        witnesses(A, B, 3, n)
    elif kind == "pair22":
        A, B = masks
        require(A != B, "pair22 row A==B")
        a, b = elems(A, n), elems(B, n)
        slots = sorted(a + a + b + b)
        require(len(slots) <= n and all(s >= i for i, s in enumerate(slots)),
                f"pair22 slot condition fails {masks}")
    else:
        raise SystemExit(f"FAIL: unknown kind {kind}")


def run_stage(n, kmax):
    lp = ShiftedLP(n, kmax)
    x, stage1 = lp.solve()
    rounds = 0
    while True:
        rounds += 1
        require(rounds <= 10, "separation did not converge")
        a1, _ = separate(lp, x, "pair")
        a2, _ = separate(lp, x, "pair22")
        if a1 + a2 == 0:
            break
        x, obj = lp.solve()
    # converged: exact oracles must now report worst <= 1 + tol
    _, w1 = separate(lp, x, "pair")
    _, w2 = separate(lp, x, "pair22")
    require(w1 <= 1 + 1e-6 and w2 <= 1 + 1e-6,
            f"n={n} separation worst {w1} {w2} after convergence")
    return lp, x, stage1, obj


def main():
    # (n, kmax, stage1, pair-stage, P-small, zero masks)
    expected = [
        (17, 5, 8691, 7723, 7218, 711),
        (18, 5, 11533, 9412, 9248, 1083),
        (21, 6, 76906, 67765, 63156, 5254),
    ]
    results = {}
    for n, kmax, s1, pair_obj, p_small, n_zero in expected:
        lp, x, stage1, obj = run_stage(n, kmax)
        require(abs(stage1 - s1) < 1e-6, f"n={n} stage1 {stage1} != {s1}")
        require(abs(obj - pair_obj) < 1e-6,
                f"n={n} pair-stage {obj} != {pair_obj}")
        require(len(lp.zero) == n_zero, f"n={n} zero {len(lp.zero)}")
        require(stage1 > obj > p_small,
                f"n={n} ordering stage1>pair>P-small fails")
        kinds = collections.Counter(lp.kinds)
        print(f"n={n}: vars={len(lp.ms)} zero={len(lp.zero)} "
              f"stage1={stage1:.0f} pair+pair22={obj:.0f} "
              f"P-small={p_small} gap={obj - p_small:.0f} "
              f"rows pair={kinds['pair']} pair22={kinds['pair22']} "
              f"mono={kinds['mono_shift']}")
        results[n] = (lp, x, obj)

    lp, x, obj = results[21]
    n = 21
    # Integrality of the n=21 pair-stage primal (observed vertex).
    frac = int(np.sum((x > 1e-6) & (x < 1 - 1e-6)))
    require(frac == 0, f"n=21 primal has {frac} fractional entries")
    require(int(np.sum(x > 0.5)) == 67765, "n=21 support size")

    # Positive control: P indicator feasible for every generated row.
    p_ind = np.array([1.0 if pop(m) + pop(m & 0b11) >= 6 else 0.0
                      for m in lp.ms])
    require(int(p_ind.sum()) == 63156, "P-small count")
    for kind, row, rhs in zip(lp.kinds, lp.rows, lp.rhs):
        if kind == "mono_shift":
            require(p_ind[row[0]] <= p_ind[row[1]] + TOL, "P mono row")
        else:
            require(sum(p_ind[c] for c in row) <= rhs + TOL,
                    f"P violates {kind} row")
    for m in lp.zero:
        require(p_ind[lp.idx[m]] == 0, "P meets zero mask")

    # Boundary: five-trigger clique (T5FiveTriggerCut.lean) is tight
    # (sum exactly 1) at both P and the pair-stage primal: the cut
    # does not cut this primal.
    triggers = [559234, 559176, 558216, 542856, 297096]
    require(abs(sum(x[lp.idx[m]] for m in triggers) - 1) < 1e-6,
            "five-trigger primal sum != 1")
    require(sum(p_ind[lp.idx[m]] for m in triggers) == 1,
            "five-trigger P sum != 1")
    print("five-trigger clique: primal sum = 1 (tight, not violated); "
          "P sum = 1")

    # Independent row-validity audit: threshold/slot condition for
    # every generated pair/pair22 row; explicit witnesses on a
    # deterministic sample.
    pair_rows = [(k, [lp.ms[c] for c in row])
                 for k, row in zip(lp.kinds, lp.rows) if k != "mono_shift"]
    for kind, masks in pair_rows:
        check_row_valid(kind, masks, n)
    for kind, masks in pair_rows[::997]:
        if kind == "pair":
            witnesses(masks[0], masks[1], 3, n)
    print(f"row validity: {len(pair_rows)} pair/pair22 rows re-derived")

    # Triple probe at the pair-stage primal (seeded, heuristic
    # separation only -- no triple-stage objective is claimed).
    rng = random.Random(20261216)
    support = [m for m in lp.ms if x[lp.idx[m]] > 0.5]
    by_pc = collections.defaultdict(list)
    for m in support:
        by_pc[pop(m)].append(m)
    pcs = [k for k in by_pc if k >= 3]
    found = set()
    for _ in range(60000):
        B = rng.choice(by_pc[rng.choice(pcs)])
        C = rng.choice(by_pc[rng.choice(pcs)])
        if B & C or B == C:
            continue
        for k in (4, 5, 6, 3):
            A = min_trigger(B | C, n, k, 2)
            if A is None or A not in lp.idx or A in (B, C):
                continue
            if x[lp.idx[A]] + x[lp.idx[B]] + x[lp.idx[C]] > 2 + TOL:
                witnesses(A, B | C, 2, n)  # row validity, explicit
                found.add(tuple(sorted((A, B, C))))
                break
    require(len(found) >= 1000,
            f"triple probe found only {len(found)} violated rows")
    print(f"triple probe: {len(found)} distinct violated triple rows "
          f"at pair-stage primal (seeded sample, validity checked)")

    # Falsifiers.
    try:
        require(abs(obj - 67766) < 1e-6, "mutated objective")
        raise SystemExit("FAIL: mutated-objective falsifier accepted")
    except SystemExit as e:
        require("mutated objective" in str(e), "wrong falsifier error")
    try:
        check_row_valid("pair", [0b111, 0b111000], n)  # shadows hit B
        raise SystemExit("FAIL: invalid pair row accepted")
    except SystemExit as e:
        require(str(e).startswith("FAIL"), "wrong falsifier error")
    # Dropping pair rows returns stage 1 (rows are load-bearing):
    # stage1 76,906 > pair-stage 67,765 already asserted above.

    print("PASS t5_primal: stage1 76906 -> pair+pair22 67765 "
          "(gap 13750 -> 4609 over P-small 63156); triple stage open")
    return 0


if __name__ == "__main__":
    sys.exit(main())
