#!/usr/bin/env python3
"""B-evaluation design probe for Atlas 339 r=8 (computational, exact).

B = Rhs rows + sum_{e in eEdges} max(0, D - Acoef rows e), D = 2048.
This script recomputes B from cert_full.bin.gz in exact integer
arithmetic via sparse touches (shift: +w at hi, -w at lo; pair: +w at
c and beta(c); matching: +w at each of a,b,c), verifies
B = 1210903022, and sizes the kernel-shard design:

  * aggregate touches per edge index (961,400 eEdges, lex order),
  * shard the Acoef array into contiguous edge-index shards,
  * each shard is a Lean literal List Int; kernel `decide +kernel`
    checks the shard positive-part sum, exactly as StoredOK chunks
    check packedRowOKB.  `--write-lean` emits shard 0 (3,000 edges)
    as b-eval/BEvalShard0000.lean feasibility probe.

Soundness boundary (exact): this script + shard sums do NOT prove
B in Lean.  The remaining bridge is Acoef rows e = aggregated touch
sum at e for the full row list (sorted-touch assembly), plus Rhs
chunk census assembly.  Falsifiers: mutated weight changes B;
boundary A_e = D contributes 0, A_e = D-1 contributes 1.
Run plain and under `python3 -O` (explicit guards, no bare asserts).
"""
import collections
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pack_storedok_probe import beta, check, load_cert

D = 2048
B_EXPECTED = 1210903022
SHARD_EDGES = 3000


def aggregate(vars_, S, P, M):
    idx = {e: i for i, e in enumerate(vars_)}
    A = [0] * len(vars_)
    rhs = 0
    touches = 0
    for lo, k, w in S:
        hi = list(vars_[lo])
        hi[k] += 1
        A[idx[tuple(hi)]] += w
        A[lo] -= w
        touches += 2
    for c, w in P:
        A[c] += w
        A[idx[beta(vars_[c])]] += w
        rhs += w
        touches += 2
    for a, b, c, w in M:
        A[a] += w
        A[b] += w
        A[c] += w
        rhs += 2 * w
        touches += 3
    return A, rhs, touches


def pos_part(A):
    return sum(max(0, D - a) for a in A)


def render_shard(A, shard):
    lo = shard * SHARD_EDGES
    seg = A[lo:lo + SHARD_EDGES]
    total = pos_part(seg)
    literal = ("  [" + ",\n   ".join(str(a + 30000) for a in seg) + "]")
    check(all(a + 30000 > 0 for a in seg), "bias must keep Acoef positive")
    mutated = [seg[0] + 1] + seg[1:]
    mut_total = pos_part(mutated)
    check(mut_total != total or seg[0] >= D,
          "mutated shard head must change sum or be saturated")
    return f"""/-! Atlas 339 r=8 B-evaluation shard {shard} feasibility probe.

Biased Acoef values (A + 30000) for eEdges[{lo}..{lo + len(seg) - 1}] (lex order),
aggregated by `b_eval_probe.py` from `cert_full.bin.gz` sparse
touches.  Kernel `decide +kernel` checks the shard positive-part
sum `sum (32048 - a)` (Nat truncated subtraction
= max(0, 2048 - A) under the bias; Int literals elaborated too
slowly, Nat literals are the chunk-proven encoding).  This is a throughput probe only:
the Acoef-assembly bridge (aggregated touches = Acoef rows e)
is NOT proved here, so B is not Lean-closed by this file. -/

namespace ProofAtlas500.MatchingR8BEval

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
def shard{shard:04d} : List Nat :=
{literal}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem shard{shard:04d}_posPart :
    (shard{shard:04d}.map fun a => 32048 - a).sum = {total} := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem shard{shard:04d}_length : shard{shard:04d}.length = {len(seg)} := by
  decide +kernel

#print axioms shard{shard:04d}_posPart
#print axioms shard{shard:04d}_length

end ProofAtlas500.MatchingR8BEval
""", total


def main():
    vars_, S, P, M = load_cert()
    A, rhs, touches = aggregate(vars_, S, P, M)
    pos = pos_part(A)
    B = rhs + pos
    check(rhs == 955159593, f"Rhs mismatch {rhs}")
    check(pos == 255743429, f"positive part mismatch {pos}")
    check(B == B_EXPECTED, f"B mismatch {B}")
    check(touches == 3878684, f"touch census mismatch {touches}")
    check(len(A) == 961400, "eEdges census mismatch")
    buckets = collections.Counter()
    for a in A:
        buckets["<0" if a < 0 else "0" if a == 0 else
                "1..1023" if a < 1024 else "1024..2047" if a < D else
                "2048" if a == D else ">2048"] += 1
    check(buckets["0"] == 308, "untouched-edge census mismatch")
    # Boundary controls.
    check(max(0, D - D) == 0, "boundary A=D must contribute 0")
    check(max(0, D - (D - 1)) == 1, "boundary A=D-1 must contribute 1")
    # Falsifier: mutating one pair weight by +1 changes B.
    S2, P2, M2 = S, [(P[0][0], P[0][1] + 1)] + P[1:], M
    A2, rhs2, _ = aggregate(vars_, S2, P2, M2)
    check(rhs2 + pos_part(A2) != B, "mutated-weight falsifier accepted")
    nshards = (len(A) + SHARD_EDGES - 1) // SHARD_EDGES
    text, shard0_total = render_shard(A, 0)
    if "--write-lean" in sys.argv[1:]:
        outdir = os.path.join(HERE, "b-eval")
        os.makedirs(outdir, exist_ok=True)
        with open(os.path.join(outdir, "BEvalShard0000.lean"), "w") as f:
            f.write(text)
        print(f"b_eval_probe: wrote b-eval/BEvalShard0000.lean "
              f"({len(text)} chars, shard0 posPart {shard0_total})")
    print(f"b_eval_probe: B={B} Rhs={rhs} posPart={pos} "
          f"touches={touches} edges={len(A)} touched="
          f"{len(A) - buckets['0']} buckets={dict(sorted(buckets.items()))} "
          f"A range [{min(A)},{max(A)}] shards@{SHARD_EDGES}={nshards} "
          f"shard0pos={shard0_total} PASS; falsifiers rejected")


if __name__ == "__main__":
    main()
