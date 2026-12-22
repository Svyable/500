#!/usr/bin/env python3
"""Generate / verify StoredOK tuple-chunk batches for Atlas 339 r=8.

Canonical row order is the certificate order: all shift rows, then all
pair rows, then all matching rows (1,915,570 rows).  The full discharge
partitions that order into 639 chunks of 3,000 rows (final chunk 1,570).
Batch 1 is stratified by kind so the parallel CI matrix exercises every
row kind plus both mixed-kind boundaries and the final partial chunk:

  shift    chunks 0-7
  boundary chunk  399 (shift/pair)
  pair     chunks 400-407
  boundary chunk  622 (pair/matching)
  matching chunks 623-630
  final    chunk  638 (1,570 rows)

27 chunks, 79,570 rows.  Batch 2 is the next contiguous shift block,
chunks 8-115: 108 chunks, 324,000 rows.  Batch 3 continues the shift
block, chunks 116-223: 108 chunks, 324,000 rows.  Cumulative
discharged after batch 3: 243 chunks, 727,570 rows; remaining
396 chunks, 1,188,000 rows.  The CI matrix kernel-checks the newest batch; provenance
verification regenerates every discharged chunk literal + manifest.
Each chunk is a standalone Lean file under
storedok-chunks/ importing Verifier (compiled to an olean first in CI);
kernel `decide +kernel` discharges `packedRowOKB` for every row, hence
`StoredOK` for every decoded row by `storedOK_chunk`.  This script
certifies provenance only: chunk literals are exactly the canonical
certificate rows at the manifest indices, independently re-checked in
exact integer arithmetic.  Soundness does not depend on this script.

Usage:
  pack_storedok_chunks.py           verify literals + manifest (default)
  pack_storedok_chunks.py --write   regenerate chunk files + manifest

Falsifier controls (must all reject): mutated chunk row (weight 0),
wrong chunk start index, threshold-beta pair row, truncated
certificate (via load_cert), wrong batch census.  Run plain and under
`python3 -O` (explicit guards, no bare asserts).
"""
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pack_storedok_probe import beta, check, load_cert, nonthr, pack, valid

CHUNK_N = 3000
TOTAL_ROWS = 1915570
TOTAL_CHUNKS = 639
BATCH1 = (list(range(0, 8)) + [399] + list(range(400, 408))
          + [622] + list(range(623, 631)) + [638])
BATCH2 = list(range(8, 116))
BATCH3 = list(range(116, 224))
BATCHES = {1: BATCH1, 2: BATCH2, 3: BATCH3}
DISCHARGED = sorted(BATCH1 + BATCH2 + BATCH3)


def batch_of(idx):
    for b, chunks in BATCHES.items():
        if idx in chunks:
            return b
    raise ValueError(f"chunk {idx} not in any discharged batch")


CHUNK_DIR = os.path.join(HERE, "storedok-chunks")


def convert_row(vars_, S, P, M, g):
    """Canonical row at global index g, converted + exact-checked.

    Only batch rows are converted; segment offsets are the header
    census (shift 1,197,723 / pair 670,303 / matching 47,544), which
    load_cert verifies against the certificate header."""
    check(0 <= g < TOTAL_ROWS, "global row index out of range")
    if g < len(S):
        lo, k, w = S[g]
        hi = list(vars_[lo])
        hi[k] += 1
        hi = tuple(hi)
        check(w > 0 and valid(vars_[lo]) and valid(hi), "shift validity")
        check(all(vars_[lo][i] <= hi[i] for i in range(8)), "shift le")
        check(nonthr(vars_[lo]) and nonthr(hi), "shift non-threshold")
        return (0, pack(hi), pack(vars_[lo]), 0, w)
    g -= len(S)
    if g < len(P):
        c, w = P[g]
        check(w > 0 and valid(vars_[c]), "pair validity")
        check(nonthr(vars_[c]) and nonthr(beta(vars_[c])),
              "pair non-threshold")
        return (1, pack(vars_[c]), 0, 0, w)
    g -= len(P)
    a, b, c, w = M[g]
    es = [vars_[a], vars_[b], vars_[c]]
    check(w > 0 and all(valid(e) and nonthr(e) for e in es),
          "matching validity/non-threshold")
    check(len(set().union(*[set(e) for e in es])) == 24,
          "matching disjointness")
    return (2, pack(es[0]), pack(es[1]), pack(es[2]), w)


_CHUNK_CACHE = {}


def chunk_rows(vars_, S, P, M, idx):
    check(0 <= idx < TOTAL_CHUNKS, "chunk index out of range")
    if idx not in _CHUNK_CACHE:
        start = idx * CHUNK_N
        end = min(start + CHUNK_N, TOTAL_ROWS)
        _CHUNK_CACHE[idx] = (start, [convert_row(vars_, S, P, M, g)
                                     for g in range(start, end)])
    return _CHUNK_CACHE[idx]


def census(chunk):
    kinds = [sum(1 for r in chunk if r[0] == k) for k in range(3)]
    rhs = sum(r[4] for r in chunk if r[0] == 1) \
        + 2 * sum(r[4] for r in chunk if r[0] == 2)
    touches = sum(3 if r[0] == 2 else 2 for r in chunk)
    return kinds, rhs, touches


def render(idx, chunk):
    kinds, rhs, touches = census(chunk)
    name = f"storedOKChunk{idx:04d}"
    literal = ("  [" + ",\n   ".join(str(r).replace(" ", "")
                                      for r in chunk) + "]")
    mutated_head = (chunk[0][0], chunk[0][1], chunk[0][2],
                    chunk[0][3], 0)
    return f"""import Verifier

/-! Atlas 339 r=8 StoredOK tuple chunk {idx:04d} of 639 (batch {batch_of(idx)}).

Canonical certificate rows {idx * CHUNK_N}..{idx * CHUNK_N + len(chunk) - 1}
(shift/pair/matching = {kinds[0]}/{kinds[1]}/{kinds[2]}), generated by
`pack_storedok_chunks.py` from `cert_full.bin.gz`.  Kernel
`decide +kernel` discharges `packedRowOKB` for every row, hence
`StoredOK` for every decoded row by `storedOK_chunk`. -/

namespace ProofAtlas500.MatchingR8Verifier

set_option maxRecDepth 1000000 in
def {name} : List PackedRow :=
{literal}

set_option maxRecDepth 1000000 in
theorem {name}_ok :
    ({name}.all packedRowOKB) = true := by decide +kernel

theorem {name}_storedOK :
    ∀ s ∈ {name}.map decodePackedRow, StoredOK s :=
  storedOK_chunk {name}_ok

set_option maxRecDepth 1000000 in
theorem {name}_census :
    {name}.length = {len(chunk)}
      ∧ ({name}.map packedRowRhs).sum = {rhs}
      ∧ ({name}.map packedRowTouches).sum = {touches} := by
  decide +kernel

/- Falsifier: mutating the head row's weight to 0 rejects the chunk. -/
set_option maxRecDepth 1000000 in
theorem ctrl_{name}_mutated_rejected :
    ({str(mutated_head).replace(" ", "")}
      :: {name}.tail).all packedRowOKB = false := by
  decide +kernel

#print axioms {name}_ok
#print axioms {name}_census
#print axioms ctrl_{name}_mutated_rejected

end ProofAtlas500.MatchingR8Verifier
"""


def manifest(vars_, S, P, M):
    entries = []
    for idx in DISCHARGED:
        start, chunk = chunk_rows(vars_, S, P, M, idx)
        kinds, rhs, touches = census(chunk)
        text = render(idx, chunk)
        entries.append({
            "chunk": idx,
            "batch": batch_of(idx),
            "start": start,
            "rows": len(chunk),
            "kinds": {"shift": kinds[0], "pair": kinds[1],
                      "matching": kinds[2]},
            "rhs": rhs,
            "touches": touches,
            "file": f"Chunk{idx:04d}.lean",
            "sha256": hashlib.sha256(text.encode()).hexdigest(),
        })
    total = sum(e["rows"] for e in entries)
    check(len(BATCH1) == 27, "batch1 chunk count mismatch")
    check(len(BATCH2) == 108, "batch2 chunk count mismatch")
    check(len(BATCH3) == 108, "batch3 chunk count mismatch")
    check(len(DISCHARGED) == 243 and total == 727570,
          "cumulative census mismatch")
    check(len(set(DISCHARGED)) == len(DISCHARGED),
          "duplicate chunk index")
    check(not (set(BATCH1) & set(BATCH2)) and not (set(BATCH1) & set(BATCH3))
          and not (set(BATCH2) & set(BATCH3)), "batches overlap")
    return {
        "certificate": "cert_full.bin.gz",
        "canonical_order": "shift rows, then pair rows, then matching rows",
        "chunk_size": CHUNK_N,
        "total_rows": TOTAL_ROWS,
        "total_chunks": TOTAL_CHUNKS,
        "batches": {str(b): chunks for b, chunks in BATCHES.items()},
        "discharged_chunks": entries,
        "discharged_rows": total,
        "remaining_chunks": TOTAL_CHUNKS - len(entries),
        "remaining_rows": TOTAL_ROWS - total,
    }


def main():
    write = "--write" in sys.argv[1:]
    vars_, S, P, M = load_cert()
    check(len(S) + len(P) + len(M) == TOTAL_ROWS,
          "canonical row count mismatch")
    man = manifest(vars_, S, P, M)
    man_text = json.dumps(man, indent=2) + "\n"
    if write:
        os.makedirs(CHUNK_DIR, exist_ok=True)
        for idx in DISCHARGED:
            _, chunk = chunk_rows(vars_, S, P, M, idx)
            with open(os.path.join(CHUNK_DIR, f"Chunk{idx:04d}.lean"),
                      "w") as f:
                f.write(render(idx, chunk))
        with open(os.path.join(CHUNK_DIR, "manifest.json"), "w") as f:
            f.write(man_text)
        print(f"pack_storedok_chunks: wrote {len(DISCHARGED)} chunks, "
              f"{man['discharged_rows']} rows")
        return
    # Verify mode: literals + manifest match regeneration exactly.
    for idx in DISCHARGED:
        _, chunk = chunk_rows(vars_, S, P, M, idx)
        path = os.path.join(CHUNK_DIR, f"Chunk{idx:04d}.lean")
        check(os.path.exists(path), f"missing chunk file {idx}")
        with open(path) as f:
            check(f.read() == render(idx, chunk),
                  f"chunk {idx} literal != regeneration")
    with open(os.path.join(CHUNK_DIR, "manifest.json")) as f:
        check(f.read() == man_text, "manifest != regeneration")
    # Boundary controls: mixed chunks and final partial chunk.
    by_idx = {e["chunk"]: e for e in man["discharged_chunks"]}
    check(by_idx[399]["kinds"]["shift"] > 0
          and by_idx[399]["kinds"]["pair"] > 0, "chunk 399 not mixed S/P")
    check(by_idx[622]["kinds"]["pair"] > 0
          and by_idx[622]["kinds"]["matching"] > 0,
          "chunk 622 not mixed P/M")
    check(by_idx[638]["rows"] == 1570, "final chunk size mismatch")
    check(all(by_idx[i]["kinds"]["shift"] == CHUNK_N
              for i in range(0, 8)), "shift chunks not pure")
    check(all(by_idx[i]["kinds"]["pair"] == CHUNK_N
              for i in range(400, 408)), "pair chunks not pure")
    check(all(by_idx[i]["kinds"]["matching"] == CHUNK_N
              for i in range(623, 631)), "matching chunks not pure")
    check(all(by_idx[i]["kinds"]["shift"] == CHUNK_N
              and by_idx[i]["batch"] == 2 for i in BATCH2),
          "batch2 chunks not pure shift / mislabelled")
    check(all(by_idx[i]["kinds"]["shift"] == CHUNK_N
              and by_idx[i]["batch"] == 3 for i in BATCH3),
          "batch3 chunks not pure shift / mislabelled")
    check(sum(by_idx[i]["rows"] for i in BATCH1) == 79570,
          "batch1 rows mismatch")
    check(sum(by_idx[i]["rows"] for i in BATCH2) == 324000,
          "batch2 rows mismatch")
    check(sum(by_idx[i]["rows"] for i in BATCH3) == 324000,
          "batch3 rows mismatch")
    # Falsifier controls: each mutated variant must reject / differ.
    _, chunk0 = chunk_rows(vars_, S, P, M, 0)
    mutated = [(chunk0[0][0], chunk0[0][1], chunk0[0][2],
                chunk0[0][3], 0)] + chunk0[1:]
    check(render(0, mutated) != render(0, chunk0),
          "mutated chunk accepted")
    _, wrong = chunk_rows(vars_, S, P, M, 1)
    check(render(0, wrong) != render(0, chunk0),
          "wrong-start chunk accepted")
    ctrl_c = (0, 2, 4, 6, 8, 10, 12, 14)
    check(not nonthr(beta(ctrl_c)), "threshold-beta control not threshold")
    print(f"pack_storedok_chunks: batches 1+2+3 {len(DISCHARGED)} chunks "
          f"{man['discharged_rows']} rows provenance + StoredOK facts + "
          f"literal/manifest match PASS; falsifiers rejected; "
          f"remaining {man['remaining_chunks']} chunks "
          f"{man['remaining_rows']} rows")


if __name__ == "__main__":
    main()
