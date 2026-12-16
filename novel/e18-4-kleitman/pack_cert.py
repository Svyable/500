#!/usr/bin/env python3
"""Pack cert.json into the base-2^18 `packedGroup0`-`packedGroup31`
literals of E18Defs.lean (32 groups, so each kernel check is chunked).

For pair/pair22/triple/zero rows this recomputes canonical witnesses
(same constructions as check_e17.py) and an explicit one-step shift-down
path from the trigger mask to each witness: shifting the elements down
in increasing order is always a valid one-step chain, because each
witness is componentwise <= its trigger.  Every chain is re-verified.
Rows are packed 10 per chunk.  With E18Defs.lean present, also checks the
packed literals match exactly.  Exact integer arithmetic; guards are
explicit (survives `python3 -O`).
"""
import itertools
import json
import os
import re

N = 18
HERE = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def elems(m):
    return [i for i in range(N) if m >> i & 1]


def witnesses(A, forbidden, reps):
    a = elems(A)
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


def witnesses22(A, B):
    a, b = elems(A), elems(B)
    slots = []
    for trig, el in ((0, a), (1, b)):
        for copy_ in range(2):
            for j, t in enumerate(el):
                slots.append((t, trig, copy_, j))
    slots.sort()
    shadows = [[[], []], [[], []]]
    for i, (t, trig, copy_, j) in enumerate(slots):
        require(i <= t, f"pair22 slot condition fails A={A} B={B}")
        shadows[trig][copy_].append(i)
    out = []
    for trig in range(2):
        for copy_ in range(2):
            mask = 0
            for x in shadows[trig][copy_]:
                mask |= 1 << x
            out.append(mask)
    for x, y in itertools.combinations(out, 2):
        require(x & y == 0, "pair22 shadows not disjoint")
    return out


def zero_witnesses(A):
    a = elems(A)
    require(all(t >= 4 * j + 3 for j, t in enumerate(a)), "zero condition")
    out = []
    for r in range(4):
        mask = 0
        for j in range(len(a)):
            mask |= 1 << (4 * j + r)
        out.append(mask)
    for x, y in itertools.combinations(out, 2):
        require(x & y == 0, "zero shadows not disjoint")
    return out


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


def wit_vals(trigger, wit):
    p = path(trigger, wit)
    return [wit, len(p)] + p


def row_vals(row):
    k, ms, w = row["kind"], row["masks"], row["weight"]
    if k == "mono_shift":
        require(one_step(ms[0], ms[1]), f"mono not shift {row}")
        return [0, ms[0], ms[1], w]
    if k == "pair":
        vals = [1, ms[0], ms[1]]
        for wit in witnesses(ms[0], ms[1], 3):
            vals += wit_vals(ms[0], wit)
        return vals + [w]
    if k == "pair22":
        vals = [6, ms[0], ms[1]]
        wits = witnesses22(ms[0], ms[1])
        for wit in wits[:2]:
            vals += wit_vals(ms[0], wit)
        for wit in wits[2:]:
            vals += wit_vals(ms[1], wit)
        return vals + [w]
    if k == "triple":
        vals = [2, ms[0], ms[1], ms[2]]
        for wit in witnesses(ms[0], ms[1] | ms[2], 2):
            vals += wit_vals(ms[0], wit)
        return vals + [w]
    if k == "quad":
        return [3, ms[0], ms[1], ms[2], ms[3], w]
    if k == "zero":
        vals = [7, ms[0]]
        for wit in zero_witnesses(ms[0]):
            vals += wit_vals(ms[0], wit)
        return vals + [w]
    if k == "upper":
        return [4, ms[0], w]
    require(False, f"unknown kind {k}")


def chunks_of(cert):
    rowvals = [row_vals(row) for row in cert["rows"]]
    vals = [v for rv in rowvals for v in rv]
    require(all(0 <= v < 262144 for v in vals), "value out of base-2^18 range")
    chunks = []
    for i in range(0, len(rowvals), 10):
        grp = rowvals[i:i + 10]
        gvals = [v for rv in grp for v in rv]
        packed = sum(v << (18 * j) for j, v in enumerate(gvals))
        s, dec = packed, []
        for _ in gvals:
            dec.append(s % 262144)
            s //= 262144
        require(dec == gvals and s == 0, "decode mismatch")
        chunks.append((len(grp), packed))
    return chunks, len(vals)


def main():
    cert = json.load(open(os.path.join(HERE, "cert.json")))
    kinds = {}
    for row in cert["rows"]:
        kinds[row["kind"]] = kinds.get(row["kind"], 0) + 1
    chunks, nvals = chunks_of(cert)
    lean = os.path.join(HERE, "E18Defs.lean")
    if os.path.exists(lean):
        text = open(lean).read()
        found = []
        for g in range(32):
            m = re.search(
                r"def packedGroup%d : List \(Nat × Nat\) :=\s*\[(.*?)\]" % g,
                text, re.S)
            require(m is not None, f"packedGroup{g} not found in E18Defs.lean")
            found += [(int(n), int(h, 16)) for n, h in
                      re.findall(r"\((\d+), (0x[0-9a-f]+)\)", m.group(1))]
        require(found == chunks,
                "packedGroups in E18Defs.lean do not match cert.json")
    print(f"PASS pack rows={len(cert['rows'])} kinds={kinds} "
          f"vals={nvals} chunks={len(chunks)} "
          f"matches_E18Defs={os.path.exists(lean)}")


if __name__ == "__main__":
    main()
