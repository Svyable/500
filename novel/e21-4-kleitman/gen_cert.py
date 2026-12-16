#!/usr/bin/env python3
"""Generate cert.json: exact integer dual for the e(21,4) shifted LP.

Generation is COMPUTATIONAL (float LP, scipy/HiGHS IPM + crossover);
the output is EXACT: check_e21.py verifies cert.json in integer
arithmetic with no floats and no solver.  Generation provenance
does not enter the verification.

Procedure (deterministic given scipy==1.14.1, numpy<2.2, the pins
in .github/workflows/kleitman-general-m.yml):
  1. Rebuild the t5_triple.py LP exactly (pair stage, then triple
     rounds A/B/C with the same seeds): 596,761 rows, float optimum
     63,156.0 = P-small.
  2. Assert no pair22 row contains the empty mask (t5_primal
     separation now skips B = 0 for pair22; the guard below drops
     any such row defensively).  Those rows
     (x_A + x_0 <= 1 via "2+2 shadows") are NOT valid for shifted
     no-4-matching families: the two shadows of the empty mask
     coincide, so they do not yield 4 distinct disjoint members
     (counterexample shape: {0, {0}, {1}} for A = {1}).  The exact
     checker caught one such row (A = 2730, weight 1000) in the
     first rounded dual; re-solving without the 6 rows keeps the
     float optimum at 63,156.0.  Every row that reaches cert.json
     is re-validated by explicit witnesses in check_e21.py, so the
     certificate does not depend on the LP row pool being valid.
  3. Extract the crossover (basic) dual: row weights y >= 0 and
     bound weights u >= 0 (upper rows; zero rows for the 5,254
     zero masks, whose bound is 0).  Support: 75,467 rows +
     5,646 bound weights.  Mono weights reach ~8,212 (degenerate
     flow-like cancellation; harmless for exact checking, noted
     for the Lean packing: max integer weight 8,212,603 at D=1000,
     so a base-2^24 packing suffices, masks being < 2^21).
  4. Round to integers at D = 1000: W = round(1000*y),
     U = round(1000*u).  Coefficient of mask m is
     sum_{rows} coeff(row, m) * W + U_m (mono: +W at m, -W at the
     shift-down target).  28 masks land at 999; repair each deficit
     by increasing its upper/zero weight (cost: deficit in RHS for
     upper, free for zero).  Result: every popcount-<=6 mask has
     coefficient >= 1000 (minimum exactly 1000) and total RHS
     63,156,031 = 63156*1000 + 31 < 63157*1000.  Hence a shifted
     no-4-matching family has at most 63,156 small masks.
  5. Triple rows are reordered trigger-first (the ordering whose
     2 shadows avoid the other two masks) and pair rows
     trigger-first, matching check_e21.py / the e17 cert format.

Runtime ~11 min (three IPM resolves + final resolve).  Not run in
CI: CI runs the exact checker only.  Explicit raises; python3 -O
safe.  No novelty claim; e(21,4) stays CANDIDATE until the Lean
bridge lands (see README.md).
"""
import collections
import json
import os
import sys

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "kleitman-general-m"))
import t5_primal as T
import t5_triple as TT

require = T.require
D = 1000
P_SMALL = 63156


def build_lp():
    """t5_triple.py rounds A/B/C, verbatim seeds and row counts."""
    lp, x, stage1, pair_obj = T.run_stage(21, 6)
    require(abs(pair_obj - 67765) < 1e-6, f"pair-stage {pair_obj}")
    found_a = TT.probe_round_a(lp, x)
    for A, B, C in found_a[:2500]:
        lp.add_row("triple", [A, B, C], 2)
    x, obj_a, _ = TT.solve_ipm(lp)
    require(abs(obj_a - 65671) < 1e-4, f"round A {obj_a}")
    found_b = TT.probe_integral(lp, x, seed=20261217, trials=200000)
    for A, B, C in found_b[:5000]:
        lp.add_row("triple", [A, B, C], 2)
    x, obj_b, _ = TT.solve_ipm(lp)
    require(abs(obj_b - 63353.543474) < 1e-4, f"round B {obj_b}")
    found_c = TT.probe_weighted(lp, x, seed=777, trials=400000)
    ranked = sorted(found_c.items(), key=lambda kv: -kv[1])
    added = 0
    for (A, B, C), _v in ranked:
        if added >= 8000:
            break
        if lp.add_row("triple", [A, B, C], 2):
            added += 1
    require(added == 8000, f"round C added {added}")
    require(len(lp.rows) == 596761, f"rows {len(lp.rows)}")
    return lp


def solve_dual(lp):
    """Final IPM+crossover solve with invalid pair22-empty rows dropped."""
    keep = [i for i, (k, r) in enumerate(zip(lp.kinds, lp.rows))
            if not (k == "pair22" and (lp.ms[r[0]] == 0 or lp.ms[r[1]] == 0))]
    require(len(lp.rows) - len(keep) == 0,
            f"dropped {len(lp.rows) - len(keep)} pair22-empty rows")
    rows = [lp.rows[i] for i in keep]
    kinds = [lp.kinds[i] for i in keep]
    rhs = [lp.rhs[i] for i in keep]
    data, ri, ci = [], [], []
    for r, (kind, row) in enumerate(zip(kinds, rows)):
        if kind == "mono_shift":
            data += [1.0, -1.0]
            ri += [r, r]
            ci += [row[0], row[1]]
        else:
            for c in row:
                data.append(1.0)
                ri.append(r)
                ci.append(c)
    a = sparse.csr_matrix((data, (ri, ci)), shape=(len(rows), len(lp.ms)))
    res = linprog(c=-np.ones(len(lp.ms)), A_ub=a, b_ub=np.array(rhs),
                  bounds=lp.bounds, method="highs-ipm")
    require(res.success, f"IPM failed: {res.message}")
    require(abs(-res.fun - P_SMALL) < 1e-6, f"final obj {-res.fun}")
    # scipy marginals are d(obj)/d(rhs) for the minimisation form;
    # dual weights for the maximisation are their negatives.
    y = -res.ineqlin.marginals
    u = -res.upper.marginals
    require(y.min() >= -1e-9 and u.min() >= -1e-9, "negative dual weight")
    return rows, kinds, rhs, np.maximum(y, 0.0), np.maximum(u, 0.0)


def triple_order(masks):
    for ti in range(3):
        A = masks[ti]
        others = [masks[j] for j in range(3) if j != ti]
        if others[0] & others[1]:
            continue
        try:
            T.witnesses(A, others[0] | others[1], 2, 21)
            return [A] + others
        except SystemExit:
            continue
    raise SystemExit(f"FAIL: no triple ordering {masks}")


def round_dual(lp, rows, kinds, rhs, y, u):
    W = np.rint(y * D).astype(np.int64)
    U = np.rint(u * D).astype(np.int64)
    coeff = np.zeros(len(lp.ms), dtype=np.int64)
    for r in np.nonzero(W)[0]:
        w = int(W[r])
        row = rows[r]
        if kinds[r] == "mono_shift":
            coeff[row[0]] += w
            coeff[row[1]] -= w
        else:
            for c in row:
                coeff[c] += w
    coeff += U
    deficit = np.maximum(0, D - coeff)
    U2 = U + deficit  # repair via upper/zero weight
    out = []
    for r in np.nonzero(W)[0]:
        kind = kinds[r]
        masks = [lp.ms[c] for c in rows[r]]
        if kind == "triple":
            masks = triple_order(masks)
        elif kind == "pair":
            try:
                T.witnesses(masks[0], masks[1], 3, 21)
            except SystemExit:
                T.witnesses(masks[1], masks[0], 3, 21)
                masks = masks[::-1]
        elif kind == "pair22":
            require(all(masks), f"pair22 empty mask survived {masks}")
        out.append({"kind": kind, "masks": masks,
                    "rhs": int(rhs[r]), "weight": int(W[r])})
    for i, m in enumerate(lp.ms):
        if U2[i] > 0:
            is_zero = m in lp.zero
            out.append({"kind": "zero" if is_zero else "upper",
                        "masks": [m], "rhs": 0 if is_zero else 1,
                        "weight": int(U2[i])})
    rhs_total = sum(r["weight"] * r["rhs"] for r in out)
    require(rhs_total < (P_SMALL + 1) * D, f"rhs {rhs_total} too large")
    return out, rhs_total, int(deficit.sum())


def main():
    lp = build_lp()
    rows, kinds, rhs, y, u = solve_dual(lp)
    out, rhs_total, deficit = round_dual(lp, rows, kinds, rhs, y, u)
    cert = {"D": D, "rhs_total": rhs_total, "rows": out}
    path = os.path.join(HERE, "cert.json")
    with open(path, "w") as f:
        json.dump(cert, f, separators=(",", ":"))
    kinds_out = collections.Counter(r["kind"] for r in out)
    print(f"wrote {path}: rows={len(out)} kinds={dict(sorted(kinds_out.items()))} "
          f"D={D} rhs={rhs_total} excess={rhs_total - P_SMALL * D} "
          f"repair_deficit={deficit} max_weight={max(r['weight'] for r in out)}")
    print("verify with: python3 check_e21.py")


if __name__ == "__main__":
    main()
