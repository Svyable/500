# Rota in dimension six over fields of characteristic five

**Theorem.** Let $V$ be a six-dimensional vector space over any field
of characteristic five. Given six ordered bases, one may permute the
vectors within each basis so that all six columns are bases. The first
three bases can be placed together, then each of the last three on
arrival, without changing earlier decisions.

[The basis theorem](Basis.lean) and [the online theorem](Online.lean)
are unconditional Lean proofs. The kernel checks all sixteen signed
counts. Neither external enumerator supplies any proof premise.

This concerns the vector case of [ProofAtlas #476](https://www.proofatlas.ai/collaboration/rotas-basis-conjecture/).
The general matroid conjecture remains open. See also the
[aiXiv status page](https://aixiv.online/problems/rotas-basis-conjecture).
The December rank-five claims do not enter the proof.

## What is proved

* [Basis.lean](Basis.lean) proves `ThreeMarks.rota_basis`. It takes
  six Mathlib bases indexed by `Fin 6` and returns six row permutations
  and six output bases with the specified entries. Labels distinguish
  occurrences even if vectors coincide across input bases.
* [Verified.lean](Verified.lean) proves `ThreeMarks.sixteen` and
  `ThreeMarks.count` with no hypotheses.
* [Marks.lean](Marks.lean) proves `Triangle.exists_ne` unconditionally
  from inverse and composition laws for three frames. It works in every
  dimension greater than one congruent to one modulo five.
* [Orbits.lean](Orbits.lean) proves `to_count`. The sixteen evaluations
  in `Sixteen` suffice for the entire tensor on six labels.
* [Reduction.lean](Reduction.lean) proves `rota` using the certified counts.
  The input is six invertible 6 × 6 matrices over any field of
  characteristic five. The rows of each matrix are the labelled basis
  vectors. Each output permutation uses every label once. Each output
  column has nonzero determinant.
* [Online.lean](Online.lean) proves `online`. Only the first three input matrices are read. The next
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

## Sixteen signed sums

In `ThreeMarks.coeff`, take six
row permutations and six column permutations. Their symbols must agree
everywhere except at (0,0), (1,1), (2,2). Fix the three row symbols u
and three column symbols v at those holes. Sum the product of the twelve
permutation signs. Lean proves the following table. Digits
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

## Checking the recurrence in Lean

The proof starts from the exact sum over $720^{12}$ pairs of permutation
boards. It retains the sign of each column permutation in the state
itself. This avoids an additional assumption about inversion counts.

1. [State.lean](State.lean) defines $F(k,A,u,v)$. Sum over all column
   permutations with signs, requiring their first $k$ rows to be $A$.
   Each remaining row contributes its sum over the 720 signed row
   permutations. At diagonal marks the row label must equal $u_i$ and
   the column receives $v_i$. The lemma `start` identifies the initial
   state with the integer coefficient. The lemma `step` expands row $k$.
   A repeated symbol in a column gives zero. A complete legal prefix
   forces a unique column board and contributes its sign.
2. [Symmetry.lean](Symmetry.lean) proves the compression rule by
   reindexing the finite sums. A symbol permutation $s$, column
   permutation $c$ fixing pending marked columns, and permutations
   $t_j$ reordering the first $k$ positions in each column give the
   sign factor
   $$(\operatorname{sgn}s\operatorname{sgn}c)^{6-k}
       \prod_j \operatorname{sgn}t_j.$$
   The column signs from $s$ cancel in even dimension. The pending
   labels must transform with $s$. Every edge carries these witnesses.
3. [Lookup.lean](Lookup.lean) checks all 720 permutations and signs
   against Mathlib's `Perm.decomposeFin`. [Cert.lean](Cert.lean) checks
   every availability mask, the exact list of legal rows, each
   transformation and the signed total. A node stores a proof of its
   own value. Children have one more fixed row. All paths terminate
   at the sorted six-row board of value one.
4. [Verified.lean](Verified.lean) checks the list of root labels against
   `samples` and all values against `target`, then uses `start` and
   `to_count` to close the original coefficient identity.

| Rows fixed | Certified states | Legal transitions |
|---:|---:|---:|
| 0 | 16 | 1,920 |
| 1 | 57 | 2,556 |
| 2 | 42 | 662 |
| 3 | 7 | 147 |
| 4 | 4 | 18 |
| 5 | 1 | 1 |
| 6 | 1 | 0 |
| **Total** | **128** | **5,304** |

The generated files `Layer0.lean` through `Layer5.lean` contain
witnesses checked by `decide +kernel`. [generate.py](generate.py)
searches for witnesses and can be run in a temporary directory to
regenerate them. Its `--table` option prints the lookup-table declaration.
The proof does not depend on the generator's correctness or on finding
a smallest set of representatives.

## Independent computational cross-checks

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

This establishes the stated vector case. It makes no claim of
priority or resolution for arbitrary matroids. Scope pin: this is
the vector case only. Onn's colorful determinantal identity has
coefficient $l(6)=199065600=2^{15}3^5 5^2$, so it gives dimension
six only in characteristic outside $\{2,3,5\}$; characteristic
five is exactly a residual case that identity does not cover, and
Ercan's dimension-$p$ characteristic-$p$ theorem covers $5/5$, not
$6/5$. Priority for the vector $6/5$ statement and its online
continuation is unaudited. The rank-six arbitrary-matroid
conjecture remains open and is not addressed.

## Replay

Run `bash check.sh` here with Elan, Git and a C++17 compiler.
Use `--local` when the pinned Mathlib build is already present.
The script compiles in a fresh directory, audits the axiom reports,
replays the modules, exports proof dependencies for the default kernel
and Lean4Lean, and separately runs both counts. Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned.
