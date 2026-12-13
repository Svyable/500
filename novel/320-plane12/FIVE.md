# Four subplanes at most in the order-12 arc, by finite search

[ProofAtlas #320](https://www.proofatlas.ai/open-problems/) includes
[existence of a projective plane of order 12](https://theoremdb.org/statements/projective-plane-order-12/).
[Tomar, Proposition 3.5 and Corollary 7.7](https://hexagonmath.org/pdf/2611.00389v1)
gives a 40-point degree-four arc K associated with an order-three
subplane, at most two such subplanes of K on a line, and at most 14 in K.

**Computational result.** In a Steiner 2-(40,4,1) design suppose that

* each pair of disjoint lines extends to a spread (a partition into lines),
* each line belongs to at most two flats, counting **all** closed 13-sets.

Then there are at most **four** flats. This improves the
[previous search bound of five](SPREAD.md). In the order-12 application,
joins within K give this design, flats correspond to subplanes as in
[the subplane argument](SUBPLANES.md), and exterior pencils give the
spread condition by `Design.ambient_extension`. The restriction on all
flats comes from Tomar. The argument does not rule out one to four such
subplanes, nor does it force a plane to contain a subplane.

**Verification boundary.** [Five.lean](Five.lean) proves structural
constraints and [Survivors.lean](Survivors.lean) proves the two local
obstructions. The Lean theorem `Five.four` has the explicit premise
`Five.Classification K`. That premise is supported by the relabelling
argument below and [a C++20 enumeration](five_search.cpp). Its exhaustive
coverage has yet to be proved in Lean. Neither the enumeration nor Tomar's
theorem is introduced as an axiom.

## The two possible support tables

Choose five flats, label them 0 through 4 and label every point by the
set of flats containing it. Write r for the size of that support and f
for the number of points with r = 4. The previous fourfold bound and
the first three power sums imply the table below. Two fourfold points
would share at least three labels, which is impossible on their join.
This is `ArcFamily.five_spectrum`.

| f | Empty | Singleton | Pair | Triple | Fourfold | Candidate lines |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 15 | 10 | 10 | 0 | 1,195 |
| 1 | 6 | 11 | 16 | 6 | 1 | 1,219 |

If present, name the fourfold support 0123. Each triple occurs together
once, so add all triples outside that support. On the common line of two
flats, the multiplicities are between two and four and sum to eleven.
Hence the number of twos exceeds the number of fours by one
(`ArcFamily.pair_balance_general`). This determines all pair supports.
Fill each flat to size 13 with singletons, then add empty supports.

On a candidate line, each label must occur once or four times, and at
most two labels occur four times. The intersection of supports of any
two points of a line is precisely its set of common labels. Thus exact
cover of all 780 point pairs splits into independent problems.

* The ten pairs of labels give ten forced double lines.
* For each label, the 54 point pairs sharing just that label give nine
  single lines. The search finds six choices of these nine lines for
  each label when f = 0. For f = 1 the counts are 8, 8, 8, 8 and 6.
* The 450 remaining point pairs have disjoint supports and give 75
  free lines. These account for most of the search.

## Relabelling the uncovered points

First assign the line on each pair of empty supports. Its other two
points have complementary, nonempty supports, since a support of size
five is impossible. Colour the edge by the smaller support.

When f = 0 the ten edges receive the ten two-label colours in some
order. Repetition would repeat the join of the two complementary points.
Permute the five empty points and the five labels independently.

When f = 1 the fourfold point must join each of the three singletons of
label 4 on a line with two empty points. These three edges form a perfect
matching since each empty point has just one join to the fourfold
point. Fix the matching to consecutive pairs. Every other edge has one
of the six two-label colours in 0123, and each occurs twice. Indeed
only these colours have a complementary triple, and each can occur at
most twice because the triple point is unique and there are two copies
of the pair. Retain the 48 permutations preserving the matching and
the 24 permutations of labels 0123.

In both cases send the first ordinary edge colour to 01, the least
pair mask. Keep a colouring only if it is lexicographically minimal in
its orbit. Multiply by the group size divided by the stabilizer size
for labelled counts. When f = 1 also restore the 15 matchings, the 6
assignments of singleton points to those edges and the 64 assignments
of the six pairs of twins. Afterwards only identical, unseen point
supports are permuted, fixing the current pivot endpoints as in the
[six-flat search](SPREAD.md). The alternative `--count` run omits all
edge ordering and colour normalization and uses only that last symmetry.

## A spread forces seven free lines

A spread has ten lines. Each flat meets each line once or in four points,
so exactly one line of a spread lies in the flat. Consequently two
disjoint double lines in a spread account for four different labels.
Exactly one more line carries the remaining label. The other seven
lines must be free. These are `Design.spread_size`, `Design.spread_flat`
and `Design.seven_free`.

For each disjoint pair of forced lines, try every candidate single line
of the remaining label that avoids the pair. Cover the remaining 28
points with free lines by branching on the least uncovered point.
Keep only choices of nine single lines for that label containing at
least one successful candidate. Intersect these allowed choices across
the forced pairs. For each surviving product of choices, test **every**
disjoint line pair for extension, branching again on the least uncovered
point and now using the entire design.

| f | Labelled free choices | Edge colourings retained | Free leaves | Free leaves after filter | Full designs tested | Pass |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 651,504,384,000 | 283 | 30,454 | 460 | 463 | 1 |
| 1 | 4,292,155,146,240 | 115 | 372,461 | 13,328 | 956,160 | 1 |

Counts are for this branching order. Passing leaves need not represent
different isomorphism classes. [The Python replay](check_five.py) checks
all 780 joins in each output, enumerates 8,424 spreads in each, and
finds 72 extensions for each of 5,265 disjoint pairs. It also checks
that each output contains the corresponding 37 lines from Lean.

For each output take three 13-sets on one line. The kernel checks that
the 37 listed lines include a join inside each set for every pair in
that set. Uniqueness of joins forces closure in **any** design containing
these lines, under any injective labelling of the 40 points. The other
93 lines play no role. This proves `Five.reject0` and `Five.reject1`.
Thus the exact remaining classification target is that every design
with five selected flats satisfying the selected line bound and spread
extension contains one of the two 37-line patterns.

## Replay

Run `bash check.sh` for the whole directory. With the pinned Mathlib
cache already available, `lake env bash attack.sh` runs the Lean checks,
leanchecker and the searches. Set `RAW_COUNT=1` for the extra counts.
To isolate this enumeration, use

```sh
set -eo pipefail
g++ -std=c++20 -O3 -Wall -Wextra -Werror five_search.cpp -o /tmp/plane12-five
/tmp/plane12-five | python3 -O check_five.py
/tmp/plane12-five --count
```

## Why testing only lines in flats fails

The search suggested a shortcut. Could one require spread extension only
for disjoint pairs where each line belongs to at least one flat? This
would still test all the double lines against each other and against
the single lines.

**Unconditional Lean counterexample.** `LocalEight.counterexample` gives
a design with exactly eight flats, at most two per line, where every such
pair extends but full pair extension fails. This differs from the earlier
eight-flat example. The construction came from relaxing the final spread
test to pairs of double lines and pairs consisting of one double and one
single line relative to the chosen five flats. The proof uses the stronger
test with respect to all eight flats and is independent of the search.

* [LocalEight.lean](LocalEight.lean) verifies the 130 lines, flat list
  and line bound. As in [the first example](SPREAD.md), cones certify
  that all flats have been counted. The two lines {9,10,35,36} and
  {4,11,13,22} have no spread by the odd-set obstruction.
* [LocalSpreads.lean](LocalSpreads.lean) indexes the lines from zero.
  Every line lying in a flat occurs among the first 76. A list of 204
  spreads suffices to cover every disjoint pair among those lines.
  Lean verifies that each row consists of ten disjoint lines, deduces
  coverage of all 40 points and proves the pair test.
* [Independent census](check_local.py) reads the lines and computes all
  1,128 spreads. All 1,686 disjoint pairs internal to the flats extend.
  Of the 264 failures, 216 are pairs of lines outside every flat and
  48 pair such a line with one contained in two flats.

This example rules out replacing full extension by the internal test in
the four-flat bound. It does not assert that every external pair needs to
be tested. Run `lake env bash local_eight.sh` for this result alone.
