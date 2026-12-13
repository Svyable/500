#!/usr/bin/env python3
"""Pack cert.json into the base-2^14 `packedChunks` literals of E14.lean.

For pair/triple rows this recomputes the canonical witnesses (same
construction as check_e14.py) and an explicit one-step shift-down path
from A to each witness: shifting the elements of A down to those of the
witness in increasing order is always a valid one-step chain, because
the witness is componentwise <= A.  Every chain is re-verified here.
Rows are packed 50 per chunk.  With E14.lean present, also checks
the packed literals match exactly.
Exact integer arithmetic; guards are explicit (survives `python3 -O`).
"""
import json
import os
import re

N = 14
HERE = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def elems(m):
    return [i for i in range(N) if m >> i & 1]


def witnesses(A, forbidden, reps):
    a = elems(A)
    require(len(a) >= 1, "witness A empty")
    comp = [i for i in range(N) if not (forbidden >> i & 1)]
    need = reps * len(a)
    require(len(comp) >= need, "witness complement too small")
    chosen = comp[:need]
    thresholds = sorted(a * reps)
    require(all(c <= t for c, t in zip(chosen, thresholds)),
            f"no witnesses A={A} forb={forbidden}")
    groups = []
    for r in range(reps):
        g = [chosen[r + k * reps] for k in range(len(a))]
        mask = 0
        for x in g:
            mask |= 1 << x
        groups.append(mask)
    return groups


def one_step(m, mp):
    d = [i for i in range(N) if (m >> i & 1) != (mp >> i & 1)]
    return len(d) == 2 and d[0] < d[1] and (mp >> d[0] & 1) and (m >> d[1] & 1)


def chain_ok(a, p, w):
    if not p:
        return a == w or one_step(a, w)
    return one_step(a, p[0]) and chain_ok(p[0], p[1:], w)


def path(A, W):
    """Intermediates of a shift-down chain A -> ... -> W (componentwise)."""
    a, b = elems(A), elems(W)
    require(len(a) == len(b) and all(x <= y for x, y in zip(b, a)),
            f"witness not componentwise <= A: {A} {W}")
    cur, cur_elems, steps = A, list(a), []
    for k, (ak, bk) in enumerate(zip(a, b)):
        if ak == bk:
            continue
        require(bk < ak and bk not in cur_elems, "path step blocked")
        cur ^= (1 << ak) ^ (1 << bk)
        cur_elems[k] = bk
        steps.append(cur)
    require(cur == W, "path does not reach witness")
    inter = steps[:-1]
    require(chain_ok(A, inter, W), "chain invalid")
    return inter


def row_vals(row):
    k, ms, w = row["kind"], row["masks"], row["weight"]
    if k == "mono_shift":
        require(one_step(ms[0], ms[1]), f"mono not shift {row}")
        return [0, ms[0], ms[1], w]
    if k == "pair":
        vals = [1, ms[0], ms[1]]
        for wit in witnesses(ms[0], ms[1], 3):
            p = path(ms[0], wit)
            vals += [wit, len(p)] + p
        return vals + [w]
    if k == "triple":
        vals = [2, ms[0], ms[1], ms[2]]
        for wit in witnesses(ms[0], ms[1] | ms[2], 2):
            p = path(ms[0], wit)
            vals += [wit, len(p)] + p
        return vals + [w]
    if k == "upper":
        return [4, ms[0], w]
    require(False, f"unknown kind {k}")


def main():
    cert = json.load(open(os.path.join(HERE, "cert.json")))
    kinds = {}
    for row in cert["rows"]:
        kinds[row["kind"]] = kinds.get(row["kind"], 0) + 1
    rowvals = [row_vals(row) for row in cert["rows"]]
    vals = [v for rv in rowvals for v in rv]
    require(all(0 <= v < 16384 for v in vals), "value out of base-2^14 range")
    chunks = []
    for i in range(0, len(rowvals), 50):
        grp = rowvals[i:i + 50]
        gvals = [v for rv in grp for v in rv]
        packed = sum(v << (14 * j) for j, v in enumerate(gvals))
        # decode sanity
        s, dec = packed, []
        for _ in gvals:
            dec.append(s % 16384)
            s //= 16384
        require(dec == gvals and s == 0, "decode mismatch")
        chunks.append((len(grp), packed))
    lean = os.path.join(HERE, "E14.lean")
    if os.path.exists(lean):
        text = open(lean).read()
        m = re.search(r"def packedChunks : List \(Nat × Nat\) :=\s*\[(.*?)\]",
                      text, re.S)
        require(m is not None, "packedChunks not found in E14.lean")
        found = [(int(n), int(h, 16))
                 for n, h in re.findall(r"\((\d+), (0x[0-9a-f]+)\)", m.group(1))]
        require(found == chunks,
                "packedChunks in E14.lean does not match cert.json")
    print(f"PASS pack rows={len(cert['rows'])} kinds={kinds} "
          f"vals={len(vals)} chunks={len(chunks)} "
          f"matches_E14={os.path.exists(lean)}")


if __name__ == "__main__":
    main()
