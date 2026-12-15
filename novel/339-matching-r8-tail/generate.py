"""Generator (heuristic; check.py is authoritative).

Solves the first-H-coordinate pattern LP at (8,25,3) with HiGHS simplex,
lazy matching-partition cuts (sep_part.cpp), minimal canonical pair rows
(pairs_min.cpp), threshold-head variables eliminated, then rounds the
optimal dual to exact integers at the smallest denominator in
[1,2,4,...,512] whose exact bound equals the target, and writes
cert_H{H}.json.gz with witness-carrying rows.

Requires: numpy, highspy, g++.  Usage: python3 generate.py H [cap]
"""
import gzip
import itertools
import json
import math
import os
import subprocess
import sys
import time

import highspy
import numpy as np

N, R, TARGET = 25, 8, 591261
TAU = tuple(3 * i + 2 for i in range(R))
HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    H = int(sys.argv[1])
    cap = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    for src, exe in [("pairs_min.cpp", "pairs_min"),
                     ("sep_part.cpp", "sep_part")]:
        if not os.path.exists(os.path.join(HERE, exe)):
            subprocess.run(["g++", "-O3", "-o", os.path.join(HERE, exe),
                            os.path.join(HERE, src)], check=True)
    P = list(itertools.combinations(range(N - R + H), H))
    I = {p: i for i, p in enumerate(P)}

    def is_thr(p):
        return all(p[k] >= TAU[k] for k in range(H))

    vars_ = [i for i, p in enumerate(P) if not is_thr(p)]
    vidx = {old: new for new, old in enumerate(vars_)}
    cnt = np.array([math.comb(N - 1 - P[i][-1], R - H) for i in vars_],
                   dtype=float)
    print(f"H={H} patterns={len(P)} vars={len(vars_)}", flush=True)
    kinds, inds, vals, rhs = [], [], [], []

    def add(kind, ids, coeff, b):
        kinds.append(kind)
        inds.append(tuple(ids))
        vals.append(tuple(coeff))
        rhs.append(float(b))

    for old in vars_:
        p = P[old]
        for k in range(H):
            q = list(p)
            q[k] += 1
            q = tuple(q)
            if q in I and not is_thr(q):
                add('S', (vidx[old], vidx[I[q]]), (-1, 1), 0)
    out = subprocess.run([os.path.join(HERE, "pairs_min"), str(H)],
                         capture_output=True, text=True, check=True)
    print(out.stderr.strip(), flush=True)
    for line in out.stdout.splitlines():
        a, b = map(int, line.split())
        add('P', (vidx[a], vidx[b]), (1, 1), 1)
    print(f"base rows={len(rhs)}", flush=True)

    h = highspy.Highs()
    h.silent()
    h.setOptionValue('solver', 'simplex')
    h.setOptionValue('threads', 4)
    h.setOptionValue('primal_feasibility_tolerance', 1e-9)
    h.setOptionValue('dual_feasibility_tolerance', 1e-9)
    lp = highspy.HighsLp()
    lp.num_col_ = len(vars_)
    lp.num_row_ = len(rhs)
    lp.col_cost_ = list(-cnt)
    lp.col_lower_ = [0.0] * len(vars_)
    lp.col_upper_ = [1.0] * len(vars_)
    lp.row_lower_ = [-highspy.kHighsInf] * len(rhs)
    lp.row_upper_ = list(rhs)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    start, index, value = [0], [], []
    for ix, vv in zip(inds, vals):
        index.extend(ix)
        value.extend(float(v) for v in vv)
        start.append(len(index))
    lp.a_matrix_.start_ = start
    lp.a_matrix_.index_ = index
    lp.a_matrix_.value_ = value
    lp.sense_ = highspy.ObjSense.kMinimize
    h.passModel(lp)

    seen = set()
    for step in range(60):
        t0 = time.time()
        h.run()
        info = h.getInfo()
        obj = -info.objective_function_value
        sol = h.getSolution()
        x = np.array(sol.col_value)
        rd = np.array(sol.row_dual)
        print(f"step{step} obj={obj:.6f} rows={len(rhs)} "
              f"t={time.time()-t0:.1f}", flush=True)
        if obj <= TARGET + 1e-5:
            break
        xfull = np.zeros(len(P))
        xfull[vars_] = x
        inp = '\n'.join(f'{v:.17g}' for v in xfull).encode()
        res = subprocess.run([os.path.join(HERE, "sep_part"), str(H),
                              str(cap)], input=inp, capture_output=True)
        print(res.stderr.decode().strip(), flush=True)
        new = []
        for line in res.stdout.decode().splitlines():
            a, b, c, _s = line.split()
            t = tuple(sorted((int(a), int(b), int(c))))
            if t not in seen:
                seen.add(t)
                new.append(t)
        if not new:
            raise SystemExit("no violated partition: witness above target")
        starts, idx, vv = [], [], []
        for t in new:
            vt = tuple(vidx[i] for i in t)
            starts.append(len(idx))
            idx.extend(vt)
            vv.extend([1.0, 1.0, 1.0])
            add('M', vt, (1, 1, 1), 2)
        h.addRows(len(new), [-highspy.kHighsInf] * len(new),
                  [2.0] * len(new), len(idx), starts, idx, vv)
    else:
        raise SystemExit("cut rounds exhausted")

    # exact rounding of the dual
    cnt_i = [int(c) for c in cnt]
    for D in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]:
        w = [int(round(-float(v) * D)) for v in rd]
        if any(wi < 0 for wi in w):
            continue
        A = [0] * len(vars_)
        Rr = 0
        for ix, vv, b, wi in zip(inds, vals, rhs, w):
            if wi == 0:
                continue
            Rr += wi * int(b)
            for j, c in zip(ix, vv):
                A[j] += wi * int(c)
        bound = Rr + sum(max(0, D * c - a) for c, a in zip(cnt_i, A))
        print(f"D={D} exact bound {bound}/{D}", flush=True)
        if bound <= D * TARGET:
            break
    else:
        raise SystemExit("no exact denominator found")

    rows = []
    need_pairs = set()
    for kind, ix, wi in zip(kinds, inds, w):
        if wi == 0:
            continue
        pats = [vars_[j] for j in ix]
        if kind == 'P':
            need_pairs.add(tuple(sorted(pats)))
        rows.append([kind, pats, wi])
    wit = {}
    for c in itertools.combinations(range(N), R):
        if all(c[i] >= TAU[i] for i in range(R)):
            continue
        comp = [v for v in range(N) if v not in set(c)]
        beta = tuple(comp[2 * i + 1] for i in range(R))
        if all(beta[i] >= TAU[i] for i in range(R)):
            continue
        key = tuple(sorted((I[c[:H]], I[beta[:H]])))
        if key in need_pairs and key not in wit:
            wit[key] = c
            if len(wit) == len(need_pairs):
                break
    assert len(wit) == len(need_pairs)

    def extend(heads):
        order = sorted(range(3), key=lambda i: -heads[i][-1])
        used = set(v for p in heads for v in p)
        tails = [None] * 3

        def dfs(k):
            if k == 3:
                return True
            i = order[k]
            avail = [v for v in range(heads[i][-1] + 1, N) if v not in used]
            for combo in itertools.combinations(avail, R - H):
                used.update(combo)
                tails[i] = combo
                if dfs(k + 1):
                    return True
                used.difference_update(combo)
            return False

        assert dfs(0)
        return [tuple(heads[i]) + tuple(tails[i]) for i in range(3)]

    out_rows = []
    for kind, pats, wi in rows:
        if kind == 'S':
            out_rows.append({'kind': 'S',
                             'pats': [list(P[pats[0]]), list(P[pats[1]])],
                             'weight': wi})
        elif kind == 'P':
            out_rows.append({'kind': 'P',
                             'pats': [list(P[pats[0]]), list(P[pats[1]])],
                             'witness': list(wit[tuple(sorted(pats))]),
                             'weight': wi})
        else:
            heads = [P[p] for p in pats]
            out_rows.append({'kind': 'M',
                             'pats': [list(p) for p in heads],
                             'edges': [list(e) for e in extend(heads)],
                             'weight': wi})
    cert = {'H': H, 'D': D, 'target': TARGET, 'rows': out_rows}
    path = os.path.join(HERE, f'cert_H{H}.json.gz')
    with gzip.open(path, 'wt') as fh:
        json.dump(cert, fh, separators=(',', ':'))
    print(f"wrote {path}: {len(out_rows)} rows, D={D}", flush=True)


if __name__ == '__main__':
    main()
