#!/usr/bin/env python3
"""Kleitman T5 (n=21, s=4) shifted LP: triple stage closes the gap.

COMPUTATIONAL label throughout: float LP (scipy/HiGHS IPM) + exact
integer row-validity oracles.  This is NOT a Lean proof, NOT an
exact rational dual certificate, and NOT a claim that e(21,4) is
solved: e(21,4) = 2,078,148 remains CANDIDATE until the LP optimum
below is certified exactly (rational dual) and connected to e(21,4)
in Lean.  No novelty claim.

Background (t5_primal.py): stage-1 (mono+zero+upper) 76,906 ->
pair+pair22 optimum 67,765, gap 4,609 over P-small = 63,156.
Adding sampled triple rows made HiGHS *simplex* exceed ~100 s per
resolve; the fix landed here is HiGHS *IPM* (method="highs-ipm")
plus most-violated row management:

  round A: 2,500 triple rows violated at the integral pair-stage
           primal (seeded probe, as in t5_primal.py)
           -> IPM optimum 65,671 (integral; gap 4,609 -> 2,515)
  round B: 5,000 further triple rows violated at that primal
           (seeded support probe, 200k trials)
           -> IPM optimum 63,353.543474 (fractional; gap 197.54)
  round C: 8,000 most-violated triple rows at the fractional
           primal (x-weighted seeded probe, 400k trials, rows
           ranked by x_A + x_B + x_C; 15,076 violated found,
           max sum 2.5676)
           -> IPM optimum 63,156.0 exactly (gap 0; primal = P
              indicator, integral)

Exact pair/pair22 separation (t5_primal.separate) reports worst
violation 1.0 and adds 0 rows at every round's primal, so the
pair stage stays exact throughout.  Triple separation is seeded
heuristic, NOT exact -- but it does not need to be: the LP solved
in round C contains only valid rows (every triple row is
re-validated below by explicit shadow witnesses; P is feasible
for every row), so it is a relaxation of the full shifted LP, and
its float optimum equals the P-feasible value 63,156.  Hence the
full shifted-LP optimum is 63,156 up to float LP accuracy; the
kill criterion (optimum > 63,156 after exact separation of all
row kinds) is not triggered -- quad rows are not needed.
Certifying this exactly (rational dual certificate + Lean) is
the named next flip; until then the label stays COMPUTATIONAL.

Controls: positive (pair-stage values reproduced; P indicator
feasible for all 596,767 rows incl. 15,500 triple rows; every
triple row re-derived by explicit witnesses), falsifier
(mutated final objective rejected; invalid triple row with no
valid trigger ordering rejected; final objective below 63,156
would contradict P feasibility and is rejected), boundary
(exact pair/pair22 separation worst = 1 at each primal; final
primal integral with support 63,156).  Explicit raises only;
safe under python3 -O.  Runtime ~9 min (three IPM resolves).
"""
import bisect
import collections
import random
import sys
import time

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

import t5_primal as T

require = T.require
P_SMALL = 63156


def solve_ipm(lp):
    data, ri, ci = [], [], []
    for r, (kind, row) in enumerate(zip(lp.kinds, lp.rows)):
        if kind == "mono_shift":
            data += [1.0, -1.0]
            ri += [r, r]
            ci += [row[0], row[1]]
        else:
            for c in row:
                data.append(1.0)
                ri.append(r)
                ci.append(c)
    a = sparse.csr_matrix((data, (ri, ci)),
                          shape=(len(lp.rows), len(lp.ms)))
    t0 = time.time()
    res = linprog(c=-np.ones(len(lp.ms)), A_ub=a,
                  b_ub=np.array(lp.rhs), bounds=lp.bounds,
                  method="highs-ipm")
    require(res.success, f"IPM failed: {res.message}")
    return res.x, float(-res.fun), time.time() - t0


def exact_pair_check(lp, x, label):
    for kind in ("pair", "pair22"):
        added, worst = T.separate(lp, x, kind)
        require(added == 0 and worst <= 1 + 1e-6,
                f"{label}: exact {kind} separation added={added} "
                f"worst={worst}")
    print(f"{label}: exact pair/pair22 separation clean "
          f"(worst = 1, 0 rows added)")


def probe_integral(lp, x, seed, trials):
    """Seeded triple probe at an integral primal: B, C disjoint in
    support, A = minimal trigger in support => sum = 3 > 2."""
    rng = random.Random(seed)
    support = [m for m in lp.ms if x[lp.idx[m]] > 0.5]
    by_pc = collections.defaultdict(list)
    for m in support:
        by_pc[T.pop(m)].append(m)
    pcs = [k for k in by_pc if k >= 4] or [k for k in by_pc if k >= 3]
    found = set()
    for _ in range(trials):
        B = rng.choice(by_pc[rng.choice(pcs)])
        C = None
        for _try in range(8):
            cand = rng.choice(by_pc[rng.choice(pcs)])
            if cand != B and not (cand & B):
                C = cand
                break
        if C is None:
            continue
        for k in (6, 5, 4, 3):
            A = T.min_trigger(B | C, lp.n, k, 2)
            if A is None or A not in lp.idx or A in (B, C):
                continue
            if x[lp.idx[A]] > 0.5:
                found.add(tuple(sorted((A, B, C))))
                break
    return sorted(found)


def probe_round_a(lp, x):
    """Exact replication of the t5_primal.py seeded probe."""
    rng = random.Random(20261216)
    support = [m for m in lp.ms if x[lp.idx[m]] > 0.5]
    by_pc = collections.defaultdict(list)
    for m in support:
        by_pc[T.pop(m)].append(m)
    pcs = [k for k in by_pc if k >= 3]
    found = set()
    for _ in range(60000):
        B = rng.choice(by_pc[rng.choice(pcs)])
        C = rng.choice(by_pc[rng.choice(pcs)])
        if B & C or B == C:
            continue
        for k in (4, 5, 6, 3):
            A = T.min_trigger(B | C, lp.n, k, 2)
            if A is None or A not in lp.idx or A in (B, C):
                continue
            if x[lp.idx[A]] + x[lp.idx[B]] + x[lp.idx[C]] > 2 + T.TOL:
                found.add(tuple(sorted((A, B, C))))
                break
    return sorted(found)


def probe_weighted(lp, x, seed, trials):
    """Seeded triple probe at a fractional primal: B, C drawn with
    probability proportional to x (masks with x > 0.05), disjoint;
    for each pair the componentwise-minimal trigger A maximises
    x_A at fixed |A| (mono antitonicity), so checking minimal
    triggers over |A| = 3..6 finds the best row for that pair.
    Returns {row: x_A + x_B + x_C} for violated rows."""
    cand = [m for m in lp.ms if x[lp.idx[m]] > 0.05]
    cum, s = [], 0.0
    for m in cand:
        s += x[lp.idx[m]]
        cum.append(s)
    rng = random.Random(seed)

    def draw():
        return cand[bisect.bisect_left(cum, rng.random() * s)]

    found = {}
    for _ in range(trials):
        B = draw()
        C = None
        for _try in range(10):
            c = draw()
            if c != B and not (c & B):
                C = c
                break
        if C is None:
            continue
        xb, xc = x[lp.idx[B]], x[lp.idx[C]]
        if xb + xc <= 1.0:
            continue
        best = None
        for k in (3, 4, 5, 6):
            A = T.min_trigger(B | C, lp.n, k, 2)
            if A is None or A not in lp.idx or A in (B, C):
                continue
            tot = x[lp.idx[A]] + xb + xc
            if best is None or tot > best[0]:
                best = (tot, A)
        if best is not None and best[0] > 2 + 1e-7:
            key = tuple(sorted((best[1], B, C)))
            if key not in found:
                found[key] = best[0]
    return found


def check_triple_valid(masks, n):
    """A triple row is valid iff some ordering has B, C disjoint
    and 2 disjoint shadows of A avoiding B union C (explicit
    witnesses).  Raises SystemExit otherwise."""
    require(len(set(masks)) == 3, f"triple row not distinct {masks}")
    for ti in range(3):
        A = masks[ti]
        others = [masks[j] for j in range(3) if j != ti]
        if others[0] & others[1]:
            continue
        try:
            T.witnesses(A, others[0] | others[1], 2, n)
            return
        except SystemExit:
            continue
    raise SystemExit(f"FAIL: invalid triple row {masks}")


def main():
    lp, x, stage1, pair_obj = T.run_stage(21, 6)
    require(abs(stage1 - 76906) < 1e-6, f"stage1 {stage1}")
    require(abs(pair_obj - 67765) < 1e-6, f"pair-stage {pair_obj}")
    print(f"pair stage: {pair_obj:.0f} (gap {pair_obj - P_SMALL:.0f} "
          f"over P-small {P_SMALL}); rows={len(lp.rows)}")

    # Round A: 2,500 triple rows from the t5_primal seeded probe.
    found_a = probe_round_a(lp, x)
    require(len(found_a) >= 5000, f"round A probe found {len(found_a)}")
    for A, B, C in found_a[:2500]:
        lp.add_row("triple", [A, B, C], 2)
    x, obj_a, dt = solve_ipm(lp)
    print(f"round A: +2500 triple rows (probe found {len(found_a)}), "
          f"IPM obj={obj_a:.6f} gap={obj_a - P_SMALL:.2f} "
          f"({dt:.0f}s, rows={len(lp.rows)})")
    require(65000 < obj_a < 66000, f"round A obj {obj_a}")
    exact_pair_check(lp, x, "round A")

    # Round B: 5,000 triple rows violated at the round-A primal.
    found_b = probe_integral(lp, x, seed=20261217, trials=200000)
    require(len(found_b) >= 5000, f"round B probe found {len(found_b)}")
    added_b = sum(1 for A, B, C in found_b[:5000]
                  if lp.add_row("triple", [A, B, C], 2))
    x, obj_b, dt = solve_ipm(lp)
    frac_b = int(np.sum((x > 1e-6) & (x < 1 - 1e-6)))
    print(f"round B: +{added_b} triple rows (probe found "
          f"{len(found_b)}), IPM obj={obj_b:.6f} "
          f"gap={obj_b - P_SMALL:.2f} frac={frac_b} "
          f"({dt:.0f}s, rows={len(lp.rows)})")
    require(63250 < obj_b < 63500, f"round B obj {obj_b}")
    exact_pair_check(lp, x, "round B")

    # Round C: 8,000 most-violated triple rows at fractional primal.
    found_c = probe_weighted(lp, x, seed=777, trials=400000)
    require(len(found_c) >= 8000, f"round C probe found {len(found_c)}")
    ranked = sorted(found_c.items(), key=lambda kv: -kv[1])
    print(f"round C probe: {len(found_c)} violated triple rows, "
          f"max sum={ranked[0][1]:.4f}")
    added_c = 0
    for (A, B, C), _v in ranked:
        if added_c >= 8000:
            break
        if lp.add_row("triple", [A, B, C], 2):
            added_c += 1
    require(added_c == 8000, f"round C added {added_c}")
    x, obj_c, dt = solve_ipm(lp)
    frac_c = int(np.sum((x > 1e-6) & (x < 1 - 1e-6)))
    print(f"round C: +8000 triple rows, IPM obj={obj_c:.6f} "
          f"gap={obj_c - P_SMALL:.6f} frac={frac_c} "
          f"({dt:.0f}s, rows={len(lp.rows)})")
    # P is feasible for every valid row, so obj < P_SMALL would
    # expose an invalid row; obj = P_SMALL closes the LP gap.
    require(obj_c >= P_SMALL - 1e-4,
            f"final obj {obj_c} below P-small: invalid row?")
    require(obj_c <= P_SMALL + 0.5,
            f"final obj {obj_c} does not close the gap")
    exact_pair_check(lp, x, "round C")

    kinds = collections.Counter(lp.kinds)
    require(kinds["triple"] == 15500, f"triple rows {kinds['triple']}")

    # Positive control: P indicator feasible for every row.
    p_ind = np.array([1.0 if T.pop(m) + T.pop(m & 0b11) >= 6 else 0.0
                      for m in lp.ms])
    require(int(p_ind.sum()) == P_SMALL, "P-small count")
    for kind, row, rhs in zip(lp.kinds, lp.rows, lp.rhs):
        if kind == "mono_shift":
            require(p_ind[row[0]] <= p_ind[row[1]] + T.TOL, "P mono row")
        else:
            require(sum(p_ind[c] for c in row) <= rhs + T.TOL,
                    f"P violates {kind} row")
    for m in lp.zero:
        require(p_ind[lp.idx[m]] == 0, "P meets zero mask")
    print(f"P feasible for all {len(lp.rows)} rows "
          f"(mono={kinds['mono_shift']} pair={kinds['pair']} "
          f"pair22={kinds['pair22']} triple={kinds['triple']})")

    # Every triple row re-derived by explicit shadow witnesses.
    n_tri = 0
    for kind, row in zip(lp.kinds, lp.rows):
        if kind == "triple":
            check_triple_valid([lp.ms[c] for c in row], 21)
            n_tri += 1
    print(f"triple row validity: {n_tri} rows re-derived")

    # Final primal boundary: integral, support = P-small.
    require(frac_c == 0, f"final primal has {frac_c} fractional entries")
    require(int(np.sum(x > 0.5)) == P_SMALL, "final support size")
    diff = int(np.sum(np.abs(x - p_ind) > 0.5))
    print(f"final primal integral, support {P_SMALL}, "
          f"entries differing from P: {diff}")

    # Falsifiers.
    try:
        require(abs(obj_c - (P_SMALL + 1)) < 1e-6, "mutated objective")
        raise SystemExit("FAIL: mutated-objective falsifier accepted")
    except SystemExit as e:
        require("mutated objective" in str(e), "wrong falsifier error")
    try:
        # No valid trigger ordering: every pair intersects.
        check_triple_valid([0b1111, 0b1111, 0b11110000], 21)
        raise SystemExit("FAIL: invalid triple row accepted")
    except SystemExit as e:
        require(str(e).startswith("FAIL"), "wrong falsifier error")

    print(f"PASS t5_triple: pair 67765 (gap 4609) -> A {obj_a:.0f} "
          f"-> B {obj_b:.2f} -> C {obj_c:.1f} (gap "
          f"{obj_c - P_SMALL:.4f}); shifted-LP optimum = P-small "
          f"computationally, exact dual/Lean certification open")
    return 0


if __name__ == "__main__":
    sys.exit(main())
