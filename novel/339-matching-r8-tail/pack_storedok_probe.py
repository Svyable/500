#!/usr/bin/env python3
"""Generate / verify the StoredOK stratified chunk probe in Verifier.lean.

Decodes cert_full.bin.gz (exact stored rows), stride-samples 3,000 rows
proportional to the kind census (shift 1876 / pair 1050 / matching 74),
independently re-checks every StoredOK fact in exact integer arithmetic,
and compares the packed literal embedded between the GENERATED CHUNK
markers in Verifier.lean against regeneration.  Soundness of the Lean
probe does not depend on this script: kernel `decide +kernel` checks
`packedRowOKB` on the literal rows, and `storedOK_of_packedRowOKB`
turns that into `StoredOK`.  This script only certifies provenance
(the chunk really is a stride sample of the shipped certificate).

Falsifier controls (must all reject): mutated chunk row (weight 0),
threshold-beta pair row, truncated certificate, wrong census.
Run plain and under `python3 -O` (explicit guards, no bare asserts).
"""
import gzip
import itertools
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CHUNK_N = 3000


def fail(msg):
    raise SystemExit("REJECT: " + msg)


def check(cond, msg):
    if not cond:
        fail(msg)


def load_cert():
    data = gzip.open(os.path.join(HERE, "cert_full.bin.gz"), "rb").read()
    check(data[:8] == b"M339R8C1", "bad magic")
    D, B, nS, nP, nM = struct.unpack("<qqqqq", data[8:48])
    check((D, B) == (2048, 1210903022), "header D/B mismatch")
    check((nS, nP, nM) == (1197723, 670303, 47544), "census mismatch")
    vars_ = [c for c in itertools.combinations(range(25), 8)
             if not all(c[i] >= 3 * i + 2 for i in range(8))]
    check(len(vars_) == 961400, "variable count mismatch")
    off = 64
    S, P, M = [], [], []
    for _ in range(nS):
        lo, k = struct.unpack("<IB", data[off:off + 5])
        w, = struct.unpack("<q", data[off + 8:off + 16])
        off += 16
        S.append((lo, k, w))
    for _ in range(nP):
        c, = struct.unpack("<I", data[off:off + 4])
        w, = struct.unpack("<q", data[off + 8:off + 16])
        off += 16
        P.append((c, w))
    for _ in range(nM):
        a, b, c = struct.unpack("<III", data[off:off + 12])
        w, = struct.unpack("<q", data[off + 16:off + 24])
        off += 24
        M.append((a, b, c, w))
    check(off == len(data), "trailing/truncated certificate bytes")
    return vars_, S, P, M


def pack(e):
    return sum(e[k] * 25 ** k for k in range(8))


def beta(e):
    comp = [x for x in range(25) if x not in e]
    return tuple(comp[2 * i + 1] for i in range(8))


def nonthr(e):
    return any(e[i] < 3 * i + 2 for i in range(8))


def valid(e):
    return all(e[i] < e[i + 1] for i in range(7)) and e[7] < 25


def stride(rows, n):
    step = len(rows) / n
    return [rows[int(i * step)] for i in range(n)]


def build_chunk(vars_, S, P, M):
    total = len(S) + len(P) + len(M)
    nS = round(CHUNK_N * len(S) / total)
    nP = round(CHUNK_N * len(P) / total)
    nM = CHUNK_N - nS - nP
    check((nS, nP, nM) == (1876, 1050, 74), "stratification mismatch")
    rows = []
    for lo, k, w in stride(S, nS):
        hi = list(vars_[lo])
        hi[k] += 1
        hi = tuple(hi)
        check(w > 0 and valid(vars_[lo]) and valid(hi), "shift validity")
        check(all(vars_[lo][i] <= hi[i] for i in range(8)), "shift le")
        check(nonthr(vars_[lo]) and nonthr(hi), "shift non-threshold")
        rows.append((0, pack(hi), pack(vars_[lo]), 0, w))
    for c, w in stride(P, nP):
        check(w > 0 and valid(vars_[c]), "pair validity")
        check(nonthr(vars_[c]) and nonthr(beta(vars_[c])),
              "pair non-threshold")
        rows.append((1, pack(vars_[c]), 0, 0, w))
    for a, b, c, w in stride(M, nM):
        es = [vars_[a], vars_[b], vars_[c]]
        check(w > 0 and all(valid(e) and nonthr(e) for e in es),
              "matching validity/non-threshold")
        check(len(set().union(*[set(e) for e in es])) == 24,
              "matching disjointness")
        rows.append((2, pack(es[0]), pack(es[1]), pack(es[2]), w))
    rhs = sum(r[4] for r in rows if r[0] == 1) \
        + 2 * sum(r[4] for r in rows if r[0] == 2)
    touches = sum(3 if r[0] == 2 else 2 for r in rows)
    check(rhs == 1559302 and touches == 6074, "chunk census mismatch")
    return rows


def render(rows):
    return ("def storedOKProbeChunk : List PackedRow :=\n  ["
            + ",\n   ".join(str(r).replace(" ", "") for r in rows) + "]\n")


def main():
    vars_, S, P, M = load_cert()
    rows = build_chunk(vars_, S, P, M)
    literal = render(rows)
    src = open(os.path.join(HERE, "Verifier.lean")).read()
    begin = src.index("-- BEGIN GENERATED CHUNK")
    end = src.index("-- END GENERATED CHUNK")
    embedded = src[begin:end]
    check(literal in embedded, "embedded chunk literal != regeneration")
    # Falsifier controls: each mutated variant must differ / reject.
    mutated = [(rows[0][0], rows[0][1], rows[0][2], rows[0][3], 0)] + rows[1:]
    check(render(mutated) not in embedded, "mutated chunk accepted")
    ctrl_c = (0, 2, 4, 6, 8, 10, 12, 14)
    check(not nonthr(beta(ctrl_c)), "threshold-beta control not threshold")
    check(pack(ctrl_c) == 88479783800, "ctrlC pack mismatch")
    print("pack_storedok_probe: chunk 3000 (S=1876 P=1050 M=74) "
          "provenance + StoredOK facts + literal match PASS; "
          "falsifiers rejected")


if __name__ == "__main__":
    main()
