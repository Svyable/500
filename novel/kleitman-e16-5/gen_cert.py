#!/usr/bin/env python3
"""Deterministic generator for the e(16,5) LP-dual certificate.

Pipeline (seeded throughout; float LP is search only, exactness is
check_cert.py's job):
  vars x_m, masks popcount <= 5 (6885 vars), shifted + upset family,
  no 5 pairwise disjoint members.  Target: sum x <= 6465
  (P attains it; masks popcount >= 6 number 58651; total 65116).
  Base rows: adjacent shift mono, upset mono, zero rows, all pair
  rows (multiplicities 4+1 / 3+2 slot condition, terms popcount<=4),
  sampled quint partition rows.
  Cutting plane: sampled partition-shadow rows (5 disjoint shadow
  blocks, trigger componentwise >= block maximizing perturbed x),
  until LP optimum < 6466, so integer rounding certifies <= 6465.
  Dual marginals rounded at D=1000 (ceil) give cert.json rows;
  upper rows from bound marginals.
Checkpoint: .gen_state.pkl beside this file (resume if present).
"""
import json, os, pickle, random, time
import numpy as np
from scipy.optimize import linprog
from scipy import sparse

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.join(HERE, ".gen_state.pkl")
LAYER, TARGET, D = 5, 6465, 10000
MASKS = [m for m in range(65536) if bin(m).count("1") <= LAYER]
IDX = {m: i for i, m in enumerate(MASKS)}
ELEMS = [tuple(i for i in range(16) if m >> i & 1) for m in MASKS]
PC = [len(e) for e in ELEMS]
N = len(MASKS)
PATTERNS = [(5,3,3,3,2),(5,4,3,2,2),(5,5,2,2,2),(5,4,4,2,1),
            (5,5,3,2,1),(4,3,3,3,3),(5,4,3,3,1),(4,4,3,3,2),
            (5,5,4,1,1),(3,3,3,3,3)]

def base_rows():
    rows = []
    for mi, m in enumerate(MASKS):
        for j in ELEMS[mi]:
            if j > 0 and not m >> (j - 1) & 1:
                rows.append(((m, m ^ (1 << (j - 1)) ^ (1 << j)), 0, "monoShift"))
        if PC[mi] < LAYER:
            for i in range(16):
                if not m >> i & 1:
                    rows.append(((m, m | (1 << i)), 0, "monoUpset"))
    for mi, m in enumerate(MASKS):
        if ELEMS[mi] and all(ELEMS[mi][j] >= 5 * j + 4 for j in range(PC[mi])):
            rows.append(((m,), 0, "zero"))
    rows.append(((0,), 0, "zero"))
    thr = {c: [tuple(sorted(e * c)) for e in ELEMS] for c in (1, 2, 3, 4)}
    for ai, A in enumerate(MASKS):
        if PC[ai] == 0 or PC[ai] > 4:
            continue
        for bi, B in enumerate(MASKS):
            if PC[bi] == 0 or PC[bi] > 4 or ai == bi:
                continue
            for ca, cb in ((4, 1), (3, 2)):
                need = ca * PC[ai] + cb * PC[bi]
                if need > 16:
                    continue
                t = sorted(thr[ca][ai] + thr[cb][bi])
                if all(t[k] >= k for k in range(need)):
                    rows.append(((A, B), 1, f"pair{ca}{cb}"))
    rng = random.Random(3)
    seen = set()
    for _ in range(160000):
        perm = list(range(16)); rng.shuffle(perm)
        sizes = [rng.randint(1, 5) for _ in range(5)]
        if sum(sizes) > 16:
            continue
        blocks, pos = [], 0
        for s in sizes:
            w = 0
            for e in perm[pos:pos + s]:
                w |= 1 << e
            pos += s; blocks.append(w)
        key = tuple(sorted(blocks))
        if key in seen:
            continue
        seen.add(key)
        rows.append((key, 4, "quint"))
    return rows

def matrix(rows, shadow):
    allrows = rows + [(t, len(t) - 1, "shadow") for t, _, _ in shadow]
    dl, ri, ci, b = [], [], [], []
    for r, (terms, rhs, kind) in enumerate(allrows):
        if kind.startswith("mono"):
            dl += [1, -1]; ri += [r, r]
            ci += [IDX[terms[0]], IDX[terms[1]]]
        else:
            for t in terms:
                dl.append(1); ri.append(r); ci.append(IDX[t])
        b.append(rhs)
    A = sparse.csr_matrix((dl, (ri, ci)), shape=(len(allrows), N))
    return A, np.array(b, float), allrows

def best_triggers(score):
    best = [0] * 65536
    for r in range(1, LAYER + 1):
        cand = [MASKS[i] for i in range(N) if PC[i] == r]
        cand.sort(key=lambda m: -score[IDX[m]])
        ce = np.array([ELEMS[IDX[m]] for m in cand], dtype=np.int8)
        ws = [MASKS[i] for i in range(N) if PC[i] == r]
        we = np.array([ELEMS[IDX[m]] for m in ws], dtype=np.int8)
        for s in range(0, len(ws), 512):
            chunk = we[s:s + 512]
            ok = (ce[None, :, :] >= chunk[:, None, :]).all(axis=2)
            first = np.argmax(ok, axis=1)
            for j, w in enumerate(ws[s:s + 512]):
                best[w] = cand[first[j]]
    return best

def shadows_of(trigs, mults):
    slots = []
    for ti, (T, c) in enumerate(zip(trigs, mults)):
        for copy in range(c):
            for t in ELEMS[IDX[T]]:
                slots.append((t, ti, copy))
    slots.sort()
    groups = {}
    for k, (t, ti, copy) in enumerate(slots):
        groups.setdefault((ti, copy), []).append(k)
    sh, ti_list = [], []
    for (ti, copy), els in sorted(groups.items()):
        w = 0
        for e in els:
            w |= 1 << e
        sh.append(w); ti_list.append(ti)
    return sh, ti_list

def main():
    if os.path.exists(STATE):
        rows, shadow = pickle.load(open(STATE, "rb"))
        print("resumed", len(rows), "base", len(shadow), "cuts", flush=True)
    else:
        rows, shadow = base_rows(), []
        print("base rows", len(rows), flush=True)
    seen = set(t for t, _, _ in shadow)
    A, b, allrows = matrix(rows, shadow)
    rng = random.Random(97)
    npr = np.random.default_rng(97)
    res = None
    for it in range(80):
        t0 = time.time()
        res = linprog(-np.ones(N), A_ub=A, b_ub=b, bounds=(0, 1),
                      method="highs")
        x = res.x
        print(it, "obj", round(-res.fun, 4), "cuts", len(shadow),
              "lp", round(time.time() - t0, 1), flush=True)
        if -res.fun < TARGET + 1 - 0.02:
            break
        found = {}
        for rep in range(12):
            score = np.clip(x + npr.normal(0, 0.2, N), 0, 1) if rep else x
            best = best_triggers(score)
            for _ in range(60000):
                perm = list(range(16)); rng.shuffle(perm)
                sizes = rng.choice(PATTERNS)
                blocks, pos = [], 0
                for s in sizes:
                    w = 0
                    for e in perm[pos:pos + s]:
                        w |= 1 << e
                    pos += s; blocks.append(w)
                trigs = [best[w] if rng.random() < 0.85 else w
                         for w in blocks]
                terms = sorted(set(trigs))
                if len(terms) < 2:
                    continue
                val = sum(x[IDX[t]] for t in terms)
                if val > len(terms) - 1 + 1e-6:
                    key = tuple(terms)
                    if key not in seen and key not in found:
                        found[key] = (key, tuple(blocks),
                                      tuple(terms.index(t) for t in trigs))
        print(" found", len(found), flush=True)
        if not found:
            raise SystemExit("separation stalled")
        items = list(found.values())
        dl, ri, ci, bb = [], [], [], []
        for r, (terms, sh, ti) in enumerate(items):
            for t in terms:
                dl.append(1); ri.append(r); ci.append(IDX[t])
            bb.append(len(terms) - 1)
            seen.add(terms); shadow.append((terms, sh, ti))
        A = sparse.vstack([A, sparse.csr_matrix(
            (dl, (ri, ci)), shape=(len(items), N))]).tocsr()
        b = np.concatenate([b, np.array(bb, float)])
        pickle.dump((rows, shadow), open(STATE, "wb"))
    # Dual extraction: marginals <= 0 for <= constraints (max problem
    # written as min -sum).  y = -marginal >= 0.
    marg = res.ineqlin.marginals
    upper_marg = res.upper.marginals
    cert_rows = []
    allrows = rows + [(t, len(t) - 1, "shadow") for t, _, _ in shadow]
    for (terms, rhs, kind), mg in zip(allrows, marg):
        y = -float(mg)
        if y < 1e-9:
            continue
        w = int(np.ceil(y * D - 1e-9))
        if w <= 0:
            continue
        if kind in ("monoShift", "monoUpset"):
            cert_rows.append([kind, terms[0], terms[1], w])
        elif kind == "zero" and terms[0] == 0:
            chain = [0, 1 << 4, (1 << 4) | (1 << 9),
                     (1 << 4) | (1 << 9) | (1 << 14)]
            for a_, b_ in zip(chain, chain[1:]):
                cert_rows.append(["monoUpset", a_, b_, w])
            sh, ti = shadows_of([chain[-1]], [5])
            cert_rows.append(["shadow", [chain[-1]], sh, ti, w])
        elif kind == "zero":
            sh, ti = shadows_of([terms[0]], [5])
            cert_rows.append(["shadow", list(terms), sh, ti, w])
        elif kind.startswith("pair"):
            ca, cb = int(kind[4]), int(kind[5])
            sh, ti = shadows_of(list(terms), [ca, cb])
            cert_rows.append(["shadow", list(terms), sh, ti, w])
        elif kind == "quint":
            cert_rows.append(["shadow", list(terms), list(terms),
                              list(range(5)), w])
        elif kind == "shadow":
            # find stored shadows
            cert_rows.append(["shadow", list(terms), None, None, w])
    # fill shadow witnesses from stored cuts (terms unique there)
    wit = {t: (sh, ti) for t, sh, ti in shadow}
    for row in cert_rows:
        if row[0] == "shadow" and row[2] is None:
            sh, ti = wit[tuple(row[1])]
            row[2], row[3] = list(sh), list(ti)
    for i, m in enumerate(MASKS):
        y = -float(upper_marg[i])
        if y < 1e-9:
            continue
        w = int(np.ceil(y * D - 1e-9))
        if w > 0:
            cert_rows.append(["upper", m, w])
    from collections import defaultdict
    coeff = defaultdict(int)
    for row in cert_rows:
        if row[0] in ("monoShift", "monoUpset"):
            coeff[row[1]] += row[3]; coeff[row[2]] -= row[3]
        elif row[0] == "upper":
            coeff[row[1]] += row[2]
        else:
            for t in row[1]:
                coeff[t] += row[4]
    for m in MASKS:
        if coeff[m] < D:
            cert_rows.append(["upper", m, D - coeff[m]])
    cert = {"D": D, "layer": LAYER, "target": TARGET, "rows": cert_rows}
    with open(os.path.join(HERE, "cert.json"), "w") as f:
        json.dump(cert, f, separators=(",", ":"))
    print("cert rows", len(cert_rows), "obj", -res.fun)

if __name__ == "__main__":
    main()
