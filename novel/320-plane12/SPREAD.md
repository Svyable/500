# A sharp eight-flat example and a five-flat bound with spread extension

[The five-flat search](FIVE.md) further lowers the computational bound to four.

This continues [the ten-flat bound](SUBPLANES.md) for ProofAtlas #320.
An order-12 projective plane containing an order-three subplane would
give a degree-four arc K with a Steiner 2-(40,4,1) design on its points.
A **flat** is a set of 13 points containing the entire join of every
two of its points. These correspond to order-three subplanes in K.
[Tomar, Proposition 3.5 and Corollary 7.7](https://hexagonmath.org/pdf/2611.00389v1)
supply this setting and the external bound of two flats per line.

| Hypotheses on the design | Conclusion | Evidence |
|---|---|---|
| Selected flats, at most two on a line | Nine have a unique compatible tenth | Lean |
| All flats, at most two on a line | An example has exactly eight | Lean |
| All flats, at most two on a line | At most eight | Lean excludes more than ten and exactly nine. The [previous enumeration](equality.py) excludes ten |
| Same, and every disjoint line pair extends to a spread | At most five | Lean reductions and a C++ exhaustive search |

Thus eight is sharp at the level of the design with the full line bound,
using computation for the upper bound. The last row applies to K because
the ambient plane forces spread extension. It does not exclude one
through five subplanes in K or a plane with no such subplane. Existence
at order 12 remains open.

## Nine determine ten

For a family of t flats with at most two on a line, write r(x) for
the number containing x. In [Subplanes.lean](Subplanes.lean),
`ArcFamily.power_sums` gives the first three sums of powers of r as
13t, t(4t+9), and t(t²+9t+3). Every line L has total multiplicity t+3s
where s is the number of selected flats containing L.

[Completion.lean](Completion.lean) proves r ≤ 4. Restrict a putative
fivefold point to its five flats. Off that point multiplicities are
at most two. Their sum is 60 and their squared sum is 120, so all
are zero or two. Join a zero to a two. That line has total five and
cannot contain the fivefold point. All its multiplicities are even,
a contradiction.

At t=9, two zeros on a line would leave at most eight in total.
Summing (1−r)(3−r)(4−r) gives 12. Each zero contributes 12, each two
contributes −2, and the other contributions vanish. There is exactly
one zero and no two. The 13 points with r divisible by three give
the missing flat. Each line meets it in one or four points by reducing
the line total modulo three. A line in this flat has total at most 12,
hence s ≤ 1. Adding the flat preserves the line bound. Conversely every
compatible completion must raise the multiplicities to one or four
by the previous rigidity theorem. This proves `Design.nine_completion`
and `Design.no_exact_nine`.

## The example and its obstruction

[Parity.lean](Parity.lean), [Witness.lean](Witness.lean) and
[ExactEight.lean](ExactEight.lean) prove `Eight.eight_witness`. The
explicit design has exactly eight flats, at most two on a line, and
no ambient realization of the required kind. The data were found by
searching for line partitions of point pairs with eight prescribed
flat labels. The proof checks the table directly.

To certify completeness of the eight flats, fix one flat A. Every
other flat meets A in a line L. Pick a line M disjoint from L. Every
flat meets M, so one of its four points x belongs to the other flat.
The joins from x to L give 13 points. For every candidate, the kernel
checks either membership in the selected list or a line violating closure.

A **spread** partitions the 40 points into ten lines. The two lines
{0,1,38,39} and {2,3,5,22} cannot extend to a spread. The set

    4 6 8 10 15 16 17 18 19 20 21 26 29 30 36

has odd size. Both prescribed lines and every line disjoint from
them meet it evenly. Summing over a spread would give even size.
[The independent Python check](eight.py) reads [the line list](eight.txt)
and counts 720 spreads and 1,531 disjoint pairs without an extension.

## From six to two possible support tables

Suppose six flats are selected. Label them 0 to 5 and label a point
by the subset containing it. The following steps specify the entire
multiset of point labels up to permutation.

1. Two distinct points share at most two labels. Thus the pairs omitted
   by fourfold points are disjoint. In [Six.lean](Six.lean),
   `matching` gives this result and `two_or_three` shows the number f of
   fourfold points is 2 or 3. The proof uses `meets_four`. A flat without
   a fourfold point would have three singleton points, and two of those
   would force a line with sum at least nine and at most eight.
2. Normalize the omitted pairs to 01, 23 and, for f=3, 45. Each triple
   of labels occurs together exactly once by `ArcFamily.triple`. Add each
   triple not already covered by a fourfold point.
3. For each pair of labels add as many points with exactly this pair
   as there are fourfold supports containing the pair. This is
   `pair_balance`, obtained by summing r on their common line.
4. Fill each label to size 13 with singleton points and the ground set
   to 40 with empty supports.

| f | Empty | Singleton | Pair | Triple | Fourfold | Candidate lines |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 10 | 12 | 12 | 2 | 536 |
| 3 | 5 | 6 | 18 | 8 | 3 | 548 |

## Finite search and trust boundary

[Spread.lean](Spread.lean) proves `Design.ambient_extension`. Lift two
disjoint traces to ambient lines. Their intersection lies outside K.
The nonempty traces through this point partition K and include the given
pair. The theorem `Design.five_of_exclusion` takes the finite implication
`Design.SixExclusion` as an explicit hypothesis. No proof of that
hypothesis is imported into Lean.

[The C++ search](six_search.cpp) checks this implication by exhaustive
enumeration after the relabelling argument above. A candidate four-set
has union of labels 012345 and the same intersection of size at most
two on all six point pairs. This means every label occurs once or four
times, with at most two occurring four times. Exact cover of the 780
point pairs is the design condition. In each support table, 402 pairs
have disjoint labels. A line containing such a pair contains only such
pairs. The search therefore assigns those 67 lines first.

To break symmetry, mark singleton label *classes* of points as seen,
meaning a point starts seen when no other point has the same support.
At each branching pair mark its endpoints as well. For each support,
take the first k unseen copies when a candidate requires k of them.
Any choice is equivalent under permutations of the as yet unseen
copies. They fix the pivot and all previously selected lines. No
equivalence between different supports is used.

The weight at each choice is the product of the binomial coefficients
counting the suppressed choices. After 67 lines the weighted totals
were also checked in a separate run with symmetry pruning disabled.

| f | Labelled 67-line choices | Completed search leaves | Failed spread extension | Passed extension but three flats shared a line | Survived |
|---|---:|---:|---:|---:|---:|
| 2 | 4,850,688 | 404,224 | 404,223 | 1 | 0 |
| 3 | 7,633,920 | 751,232 | 751,231 | 1 | 0 |

Leaf counts are for the stated branching rule, without a claim of
isomorphism classification. To test a disjoint pair, cover the remaining
32 points recursively, branching on all available lines through the
least uncovered point. Stop at the first pair with no extension. For a
design passing every pair, test the full family of flats by joining
each line to each point off it and checking closure. In each surviving
case some line is in at least three distinct flats. This violates the
hypothesis on the full family, even though the selected six obey it.

## Reproduction

Use Lean 4.36.0, the pinned Mathlib cache, Python 3 and a C++20 compiler.
Run `bash check.sh` for the whole directory, or
`RAW_COUNT=1 lake env bash attack.sh` to include the unpruned check.
The latter compiles the base, checks the six modules here and two follow-ups with warnings
as errors, audits 34 named declarations, runs leanchecker on all eight,
then runs the separate Python and C++ checks. It also calls local_eight.sh
for the two additional internal-extension modules and their five axiom checks. No computed bound is
added to the Lean environment as an axiom.
