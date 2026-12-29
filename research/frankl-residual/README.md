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

## A smaller example with an exact threshold

FiveCycle.py builds a union-closed family from the six-row fixture. Label each row by its low two bits, the trace on points 0 and 1. The four label fibres are F0={0}, F1={9,13}, F2={6,14}, F3={15} using integer masks. The fibre of a bitwise union equals the collection of all unions from the two fibres, verified for all 16 label pairs.

Take the five rotations of 01221 and all nonempty coordinatewise unions of those rotations. For each resulting pattern repeat the five labels r times and take the Cartesian product of their fibres. A block uses its own four ground points. Repetitions share the same pattern but choose their rows independently. The pattern set is union closed, so the family of words is union closed. Distinct patterns give disjoint boxes for r ≥ 1. For r=0 the polynomial is only a formal evaluation.

The 26 patterns split into five rotation orbits of length five and one fixed point. Representatives are 01221, 11323, 12332, 13333, 23333 and 33333. With q=2^r the family size and point counts are

    N = 1 + 10q + 10q³ + 5q⁴
    A = 1 + 9q + 7q³ + 2q⁴
    2B = 2 + 19q + 17q³ + 6q⁴.

Each four-point block has counts (A,A,B,B). The script checks all coefficients by exact rational arithmetic and independently enumerates all rows for r=1,2,3. Five.lean verifies the polynomial implications. Both A/N < 1/2 and B/N < 2/3 hold exactly when r ≥ 3. B/N remains strictly above half at every r. This rules out iterating the same pattern as a direct counterexample. At r=3, N=25,681 with counts 11,849 and 16,717. The construction is specific to these fibres. It is not the general permutation construction.

## Adaptive obstruction for the five-rotation construction

At each round choose any two distinct most frequent points tied for first place, any permutation of 01221, and any positive replication count. Use all cyclic rotations and their nonempty unions, with independent full fibres as in FiveCycle.py. Recompute the maximum after the lift. A pair of maximizers always exists at the next round because the rotation symmetry produces five copies of each maximum. The theorem also covers decisions based on the complete history.

Write (a,b,b,d) for the four trace counts, with 00 first. The two middle counts agree by the tie. For replication r, substitute (a^r,b^r,d^r) into the two orbit polynomials in Adaptive.lean. The next maximum is at least the copied point count. This inequality alone suffices, so the Lean transition allows an arbitrary replacement pair and arbitrary new overlap. Python checks the two polynomial inventories for every permutation, including every column and both bits, using exact counts. The Lean proof starts from these count transitions.

If 2a ≤ d and b ≤ d the next maximum is at least two thirds, since the two inequalities persist under positive powers. Once the maximum reaches two thirds, d ≥ 2a+b, so induction applies forever. This covers the original six rows when testing their actual maximizers. The prior 25,681-row family starts below two thirds. Its 30 tied maximizers have 435 pairs with five possible intersections. Python checks all of them. Lean proves that any intersection from 8,359 through 15,506 suffices to enter the invariant after one step.

The sample runs choose the lower resulting maximum among both polynomial types at repetitions one and two. They recompute all point counts by summing over product boxes, then verify the retained pair is still maximal. At the warm start they test one representative per overlap for the numerical runs. The proof covers every tie choice under the stated count model. It says nothing about arbitrary pattern alphabets or a strategy allowed to ignore the maximizers.

## Arbitrary full-support trace patterns

Pressure.lean replaces fixed rotations with an arbitrary finite set of words. Each letter s describes a k-bit trace. Let w(s) be its fibre size after replication, m(s) its number of missing bits, and z the all-ones letter. Assume a positive number of blocks, k>0, w(z)>0 and

    sum_s w(s) 4^m(s) ≤ 2^k w(z).

Then every code containing the all-z word has a bit of frequency strictly greater than one half under product weights. This includes every union-closed code covering every bit, since finite unions realize the top. No symmetry or permutation action is needed. The certificate is sufficient. It need not hold for arbitrary fibres. Apply the criterion afresh after changing the trace.

For n blocks, the sum over all words factors. The tilted mass of any subcode is at most 2^(nk) times the top word's mass. Charge twice the missing-bit count above nk against this bound using j ≤ 2^j. The top word itself misses nothing and has positive mass. It supplies strict slack. Summing over the bits gives the desired witness. The theorem persists shows that a maximal top fibre preserves the comparison under all further repetitions.

For the six-row fixture, the two most frequent points have fibre sizes (1,1,1,3). At replication 2 the test reads 33 ≤ 36. For the ordered triple (0,2,3), masks in increasing order have sizes (1,0,1,0,0,1,1,2). At replication 4 the test reads 104 ≤ 128. Both thresholds are exact for this certificate.

Pressure.py checks the source masks and a boundary example. In six pair blocks allow all masks with fewer than six ones plus the top. At one repetition the 4,967 rows have each tested bit present 2,323 times. Each untested bit implies a tested bit in its block. The family fails union closure since 7 and 56 are allowed but 63 is absent. Thus replication one cannot suffice in the stronger top-only class. This gives no counterexample to Frankl.

Formal boundary: Lean proves weighted inequalities over finite pattern sets. Python checks the six-row masks and numerical controls. Passing from a trace word to independent full fibres uses the ordinary Cartesian product rule. Only the weights of those products enter the Lean statement.

### Projection strengthens the triple result

For (0,2,3), ignore the first bit in the charge but retain the full eight-letter alphabet. The last two bits have projected masses (1,1,1,9) after three repetitions. Use base 3 with cost equal to the number of missing projected bits. The local comparison reads 9+3+3+9 = 24 = 3·8. The right side uses only the actual top fibre, of mass 8. Thus projected_triple forces a strict majority already at r=3 for arbitrary top-containing codes.

At r=2 sum over all first-bit choices for each projected letter. The four masses become (1,1,1,5). Use 20 blocks and allow every word whose projected weight is below 20, plus all words projecting to the top. The polynomial (1+2x+5x²)^20 counts words by projected weight with fibre multiplicities. By symmetry all 40 projected point counts agree. Their average is strictly below half by the exact test in Pressure.py. The untested points imply the projected points on every source row. Thus even all original points are below half. The low-weight mask family fails union closure. This proves sharpness only for the relaxation with a required top word.
