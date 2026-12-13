# Rota in dimension six over fields of characteristic five

**Lean reduction plus an external computation.** The first three bases
can be placed together, then each of the last three on arrival, provided
sixteen explicit integer sums have the listed values. Both enumerators
return those values. The Lean proof ends at the finite sums. No part
of the computation is imported as a proof.

This concerns the vector case of [ProofAtlas #476](https://www.proofatlas.ai/collaboration/rotas-basis-conjecture/).
The general matroid conjecture remains open. See also the
[aiXiv status page](https://aixiv.online/problems/rotas-basis-conjecture).
The December rank-five claims do not enter the proof.

## What is proved

* [Marks.lean](Marks.lean) proves `Triangle.exists_ne` unconditionally
  from inverse and composition laws for three frames. It works in every
  dimension greater than one congruent to one modulo five.
* [Orbits.lean](Orbits.lean) proves `to_count`. The sixteen evaluations
  in `Sixteen` suffice for the entire tensor on six labels.
* [Reduction.lean](Reduction.lean) proves `rota` assuming `Sixteen`.
  The input is six invertible 6 × 6 matrices over any field of
  characteristic five. The rows of each matrix are the labelled basis
  vectors. Each output permutation uses every label once. Each output
  column has nonzero determinant.
* [Online.lean](Online.lean) proves `online` under the same finite
  hypothesis. Only the first three input matrices are read. The next
  three are quantified separately, each after the previous placement.
  A new basis may depend on all earlier decisions.

## Where the obstruction breaks

This follows the marked-slot idea in
[Ercan, §2](https://arxiv.org/abs/2612.11136) and the
[earlier three-mark calculation](../476-rota-char5/) at repository
commit `1935b5f51dcf17a7b0883733a3048d7ba4cb43bd`. Ercan's dimension
equal to characteristic result does not cover six in characteristic
five. We use a direct tensor calculation and need no invariant theory.

Write X, Y, Z for the transition matrices from basis 0 to 1, 1 to 2
and 2 to 0, and A, B, C for their respective inverses. For one label
in each basis put

$$
P_{ijk}=X_{ij}A_{ji}+Y_{jk}B_{kj}+Z_{ki}C_{ik}
+X_{ij}Y_{jk}Z_{ki}+C_{ik}B_{kj}A_{ji}.
$$

Suppose all entries vanish. Sum over k. Matrix multiplication and
6 = 1 in the field give $0=2+3X_{ij}A_{ji}$. Hence every pair product
is 1, including the other two pairs by cyclic rotation. The last two
terms are then reciprocals. The forward product $u$ satisfies
$u^2+3u+1=(u-1)^2=0$, so it is 1 for every triple. Fix k. Then

$$
Z_{ki}X_{ij}=1/Y_{jk}
$$

is independent of i. All factors are nonzero. Distinct rows of X
are proportional, contradicting invertibility. This closes the earlier
triple-trace obstruction using just three bases.

## From marks to bases

[Transfer.lean](Transfer.lean) gives a signed sum over row permutations
of products of column determinants. A cell may apply a matrix on the
right to the vector occupying it. Expanding column determinants and
exchanging the two permutation sums factors out the product of the
input determinants. This holds over a commutative ring.

Insert a rank-one projection onto the chosen basis vector in each of
the first three diagonal cells. In the original frame it kills every
other vector of that basis. [Tensor.lean](Tensor.lean) expresses the
remaining scalar by its coefficients, and [Link.lean](Link.lean)
contracts them to $829440+165888P_{ijk}$. This is $3P_{ijk}$ in
characteristic five. Some triple gives a nonzero sum, so some placement
has six nonzero determinants.

[Freeze.lean](Freeze.lean) groups the sum by the permutations on any
chosen rows. Some group still has nonzero sum. Lock those rows by
setting all competing entries to zero. An unseen row starts as the
identity. On disclosure, the transfer theorem multiplies the sum by
the determinant of the new basis. Lock that row and repeat. The first
three projections require the initial three bases together.

## Precisely what remains

In `ThreeMarks.coeff`, take six
row permutations and six column permutations. Their symbols must agree
everywhere except at (0,0), (1,1), (2,2). Fix the three row symbols u
and three column symbols v at those holes. Sum the product of the twelve
permutation signs. The remaining claim is the following table. Digits
are labels and their order matters.

| u | v in order | Required signed sums in order |
|---|---|---|
| 000 | 000 | 1658880 |
| 001 | 001, 010, 100 | 995328, 331776, 331776 |
| 010 | 001, 010, 100 | 331776, 995328, 331776 |
| 011 | 011, 101, 110 | 995328, 331776, 331776 |
| 012 | 012, 021, 102, 120, 201, 210 | 829440, 165888, 165888, 165888, 165888, 165888 |

The kernel checks coverage by simultaneous symbol relabelling and
conservation of the sum of powers of four over holes. The target counts
each of the five nonidentity permutations taking u to v with weight
165888, and the identity with weight 829440. Repeated labels can cause
several contributions.

* [tensor.cpp](tensor.cpp) fixes the fourth row by symbol permutation,
  leaves three holes in the columns and reconstructs the column
  permutations at each accepted leaf. Reinstating all symbol names
  preserves sign. It visits 6,789,888 normalized leaves and checks all
  46,656 tensor entries including 870 nonzero residues modulo five.
* [matching.cpp](matching.cpp) fixes u and v first. It inserts the row
  symbols into the column masks with the three prescribed substitutions.
  Each choice contributes its row sign and the parity of the remaining
  smaller symbols in each column. The last three rows use a memoized
  perfect matching recurrence with 290,584 states. It checks the sixteen
  cases directly without normalizing any row.

The next proof obligation is to certify this matching recurrence and its
sixteen evaluations against `coeff` inside Lean. Direct evaluation of the
definition would range over $720^{12}$ pairs of permutation boards.
No claim of priority, general resolution or formal certification of the
counts is made.

## Replay

Run `bash check.sh` here with Elan, Git and a C++17 compiler.
Use `--local` when the pinned Mathlib build is already present.
The script compiles in a fresh directory, audits the axiom reports,
replays the modules, exports proof dependencies for the default kernel
and Lean4Lean, and separately runs both counts. Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned.
