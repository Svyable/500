# Frankl equality via residual families

Partial result only. For a union-closed family with all frequencies at most half, remove rows containing a half-frequency point whenever the remaining family still satisfies the cap. The size factors as 2^k times the size of a terminal face. At a terminal face of size m each balanced i has a j with more than m/4 rows containing j but missing i. For every member d containing i two such rows have the same union with d. The four-row Boolean square shows strictness is necessary. A terminal face may have no balanced point. Excluding all non-dyadic terminal faces remains open.

The reduction is independent Lean code. Compare anonymous constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451, ForMathlib/Combinatorics/SymmDiffClosed.lean (toggle injection), Christopher D. Long https://hexagonmath.org/pdf/2612.06645v1 (zero slice in Theorem 1), and Google DeepMind Formal Conjectures at 5428d8b6dacbc7b18abb878fea80989a572c3e66, FormalConjectures/Wikipedia/UnionClosed.lean (Apache-2.0). The local abbreviation reproduces their definition. No dependency on conjectural proofs.

Run lake update, lake exe cache get, lake env lean -o Frontier.olean Frontier.lean, then with the working directory prepended to the Lake LEAN_PATH run leanchecker -v Frontier.

## Finite amplification

See Amplify.lean and Capacity.lean. This is a refinement of Christopher D. Long, [Frankl's conjecture and the equality case](https://hexagonmath.org/pdf/2612.06645v1), Lemmas 2–5. The new comparison uses natural numbers and includes the overlap correction for ordered pairs. No priority claim.

Let B be the nonempty terminal face of a hypothetical non-dyadic tight family. Write m for its size. Either some used point is rare, or all used points are balanced and there is a blocked pair. The heavy class is absence at a rare point or disagreement of the blocked pair. A heavy trace has h rows in its fibre and a light trace has l, with h > l > 0. In the balanced case the four fibre sizes in order 00,01,10,11 are l,h,h,l. Union closure ensures the 11 fibre is nonempty.

Let c be the number of heavy rows. Let u count ordered pairs whose union still misses at least one test point (repeat the point in the rare case). For a rare point u=c². For a blocked pair u=m²/2−l² by inclusion-exclusion. In either case u<cm. No subsequent union can restore a missing bit once it is present. Thus u bounds the number of possible heavy outputs even for arbitrary input-dependent extensions. Counting only initial disagreements can fail because 00 can turn into 01.

### Explicit numerical certificate proved in Lean

Use r=m(l²+2) copies of the list of m rows, z=mr real positions, plus one blank. Put t=z(z+1), g=crz, k=ur²+2z. Then

    h^k l^(t−k) < h^g l^(t−g−z).

The proof uses (l+1)^(l²) > l·l^(l²), then charges l² extra heavy factors per blank. The count deliberately overestimates all pairs involving a blank. tight_slot_drop connects the FC-shaped hypotheses to this inequality. The sufficient repetition count is conservative.

### Interpretation and remaining proof boundary

Use one block for every permutation of the z+1 positions, assigning each position its trace fibre and the blank the family containing just the empty row. Each fixed ordered pair of positions sees each ordered pair of distinct slots (z−1)! times. A singleton product has g heavy slots and z blanks per t after normalization. Any product joining two or more distinct positions has at most k potentially heavy slots by inspecting just its first two positions. Its row count is bounded by the left side raised to (z−1)!, while the singleton count equals the right side raised to that same power.

This combinatorial realization and the subsequent passage from dominant singleton products to a larger strict counterexample are paper arguments here. The Lean results cover the trace bounds and numerical inequality. They do not construct that family or prove Frankl. A full formalization would need the permutation multiplicities, product and overlap counting, and final frequency transfer. Even that implication would leave the strict case open.

### Tests

The family ∅, 03, 023, 12, 123, 0123 has two balanced test points 0,1. Their capacity counts are 16 initial disagreements, 17 possible after completion, 18 before overlap correction and 24 for a single row repeated across the second draw. Completing the all-empty pair with 03 attains 17. Points 2 and 3 each occur four times, so the family fails the global cap. Run python3 slots.py to check all nonempty subsets of a 13-position pair example and a 10-position rare-point example. These tests use smaller r than the universal bound.

For the full audit compile Frontier, Capacity and Amplify in that order with the working directory on LEAN_PATH. Run lean Audit.lean and leanchecker --fresh Amplify. See the frankl-residual workflow for exact flags.
