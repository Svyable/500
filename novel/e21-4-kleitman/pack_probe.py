#!/usr/bin/env python3
"""Pack a stratified 1,000-row probe chunk of cert.json for Lean.

Why stratified: cert.json rows are kind-sorted (the first 70,484 are
mono_shift), so a contiguous 1,000-row chunk would measure only the
cheapest row kind.  This probe takes a proportional sample of every
kind (largest-remainder quotas, evenly spaced indices within each
kind, then restored to certificate order), so its kernel `decide`
throughput extrapolates to the full 81,141 rows by kind mix, not by
the mono-only prefix.

Rows are packed base-2^24 (masks < 2^21, weights <= 8,212,603 < 2^24),
10 rows per Nat literal, exactly the e17 packing scheme with explicit
witness masks and one-step shift-down paths for pair/pair22/triple/
zero rows (canonical witnesses as in check_e21.py).  Soundness does
not depend on this script: E21ChunkProbe.lean re-verifies validity
from the decoded rows alone by kernel `decide`.  This script only
checks that the packed literals in the Lean file match cert.json,
that decoding round-trips, and that a mutated first chunk (first
mono row's shift target replaced by its source, breaking the
one-step condition) is exactly the `mutatedChunk` literal whose
rejection the Lean file proves.  Explicit raises only; safe under
`python3 -O`.
"""
import itertools
import json
import os
import re
from collections import Counter

N = 21
BASE = 1 << 24
PROBE_ROWS = 1000
ROWS_PER_CHUNK = 10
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
        mask = 0
        for x in [chosen[r + k * reps] for k in range(len(a))]:
            mask |= 1 << x
        groups.append(mask)
    return groups


def witnesses22(A, B):
    a, b = elems(A), elems(B)
    require(a and b, "pair22 empty trigger")
    slots = []
    for trig, el in ((0, a), (1, b)):
        for copy_ in range(2):
            for j, t in enumerate(el):
                slots.append((t, trig, copy_, j))
    slots.sort()
    require(len(slots) <= N, "pair22 too many slots")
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
    if k == "zero":
        vals = [7, ms[0]]
        for wit in zero_witnesses(ms[0]):
            vals += wit_vals(ms[0], wit)
        return vals + [w]
    if k == "upper":
        return [4, ms[0], w]
    require(False, f"unknown kind {k}")


def probe_indices(rows, total=PROBE_ROWS):
    """Proportional stratified sample: largest-remainder quotas per
    kind, evenly spaced picks within each kind, certificate order."""
    by_kind = {}
    for i, r in enumerate(rows):
        by_kind.setdefault(r["kind"], []).append(i)
    n = len(rows)
    quotas, remainders = {}, []
    for kind, idxs in by_kind.items():
        exact = total * len(idxs) / n
        quotas[kind] = int(exact)
        remainders.append((exact - int(exact), kind))
    leftover = total - sum(quotas.values())
    for _, kind in sorted(remainders, reverse=True)[:leftover]:
        quotas[kind] += 1
    picked = []
    for kind, idxs in by_kind.items():
        q = quotas[kind]
        require(0 < q <= len(idxs), f"quota {kind} {q}")
        picks = [idxs[int((j + 0.5) * len(idxs) / q)] for j in range(q)]
        require(len(set(picks)) == q, f"duplicate picks {kind}")
        picked += picks
    require(len(picked) == total, "probe size")
    return sorted(picked), quotas


def pack_chunks(rowvals):
    chunks = []
    for i in range(0, len(rowvals), ROWS_PER_CHUNK):
        grp = rowvals[i:i + ROWS_PER_CHUNK]
        gvals = [v for rv in grp for v in rv]
        require(all(0 <= v < BASE for v in gvals), "value out of base-2^24")
        packed = sum(v << (24 * j) for j, v in enumerate(gvals))
        s, dec = packed, []
        for _ in gvals:
            dec.append(s % BASE)
            s //= BASE
        require(dec == gvals and s == 0, "decode mismatch")
        chunks.append((len(grp), packed))
    return chunks


def probe_data(cert):
    rows = cert["rows"]
    idxs, quotas = probe_indices(rows)
    probe_rows = [rows[i] for i in idxs]
    rowvals = [row_vals(r) for r in probe_rows]
    chunks = pack_chunks(rowvals)
    # Mutated negative control: first probe row is mono_shift
    # [kind=0, m, m', w]; replacing m' by m breaks the one-step
    # condition, so the mutated chunk must fail Row.validB.
    first = rowvals[0]
    require(first[0] == 0 and one_step(first[1], first[2]),
            "first probe row not mono")
    require(not one_step(first[1], first[1]), "mutation still one-step")
    mut_vals = [first[0], first[1], first[1], first[3]] + \
        [v for rv in rowvals[1:ROWS_PER_CHUNK] for v in rv]
    mutated = (ROWS_PER_CHUNK,
               sum(v << (24 * j) for j, v in enumerate(mut_vals)))
    require(mutated != chunks[0], "mutation did not change chunk")
    rhs = sum(r["weight"] * r["rhs"] for r in probe_rows)
    return {
        "indices": idxs, "quotas": quotas, "rows": probe_rows,
        "rowvals": rowvals, "chunks": chunks, "mutated": mutated,
        "rhs": rhs, "nvals": sum(len(rv) for rv in rowvals),
    }


def main():
    cert = json.load(open(os.path.join(HERE, "cert.json")))
    require(len(cert["rows"]) == 81141, "cert row count pin")
    data = probe_data(cert)
    kinds = Counter(r["kind"] for r in data["rows"])
    require(dict(kinds) == data["quotas"], "quota/kind mismatch")
    lean = os.path.join(HERE, "E21ChunkProbe.lean")
    matched = False
    if os.path.exists(lean):
        text = open(lean).read()
        m = re.search(r"def packedProbe : List \(Nat × Nat\) :=\s*\[(.*?)\]",
                      text, re.S)
        require(m is not None, "packedProbe not found in E21ChunkProbe.lean")
        found = [(int(n), int(h, 16)) for n, h in
                 re.findall(r"\((\d+), (0x[0-9a-f]+)\)", m.group(1))]
        require(found == data["chunks"],
                "packedProbe literals do not match cert.json probe")
        mm = re.search(r"def mutatedChunk : Nat × Nat :=\s*"
                       r"\((\d+), (0x[0-9a-f]+)\)", text)
        require(mm is not None, "mutatedChunk not found")
        require((int(mm.group(1)), int(mm.group(2), 16)) == data["mutated"],
                "mutatedChunk literal mismatch")
        require(f"rhsOf probeRows = {data['rhs']}" in text,
                "probe rhs pin mismatch")
        matched = True
    print(f"PASS pack_probe rows={len(data['rows'])} kinds={dict(sorted(kinds.items()))} "
          f"vals={data['nvals']} chunks={len(data['chunks'])} "
          f"rhs={data['rhs']} matches_E21ChunkProbe={matched}")


if __name__ == "__main__":
    main()
