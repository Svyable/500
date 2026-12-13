# The ten-subplane bound for a 40-point design

[Follow-up work](SPREAD.md) proves uniqueness of the tenth flat and gives an exact eight-flat example. The spread search addresses the ambient-plane case.

[ProofAtlas #320](https://www.proofatlas.ai/open-problems/) asks about
non-prime-power orders, including order 12. The [order-12 question](https://theoremdb.org/statements/projective-plane-order-12/)
remains open. This result concerns the subplane route to that question.

## Prior result and precise improvement

[Tomar, *Subplanes of order 3 and maximal arcs in projective planes of
order 12*](https://hexagonmath.org/pdf/2611.00389v1), Proposition 3.5
and Corollary 7.7, associates a 40-point degree-four arc K to an order-three
subplane in a plane of order 12. Each line of K lies in at most two such
subplanes in K. The corollary gives a total bound of **14**.

**Lean theorem.** In any Steiner 2-(40,4,1) design, call a set of 13 points
a flat if it contains the entire line through each pair of its points.
A family of flats with at most two members containing any given line
has size at most **10**. Equivalently, any eleven flats force three
on a line. See `Design.ten_subplanes` and `Design.eleven_force_shared_line`
in [Subplanes.lean](Subplanes.lean). The theorem applies to a selected
family, even when other flats exist in the design.

**Written application.** The secants restricted to K form such a design.
The four points on any subplane line exhaust its intersection with K,
so every subplane in K is a flat. Conversely a closed 13-set has
13 lines of size four, four through each point. Each line meets all
12 others by counting three at each of its four points. This gives
an order-three subplane using the ambient joins. Thus Tomar's
two-per-line result and the Lean theorem give at most ten subplanes
in K. The construction of K and Tomar's line restriction are external.
The proof does not assume the existence of a subplane in every plane
of order 12.

**Separate computational improvement.** If the family includes all
flats, the reconstruction below excludes ten, giving at most **9**
under the same line restriction. The exhaustive last step is Python.
It is outside the Lean theorem.

## Counting proof in Lean

A flat meets every line. Through a point outside the flat, the thirteen
lines must account for its thirteen points, at most one on each.
For two distinct flats A,B take a point in A outside B. Each of its
four lines in A meets B once. This gives four common points, which
form a line by closure. These are `Design.flat_meets` and
`Design.flat_pair`.

Select ten flats and let r(x) count the selected flats on x.
The pair intersection lines inside a given flat through x are distinct,
so r(x) is at most five. Any three selected flats share exactly one point.
Counting incidences and ordered pairs and triples gives

$$
  \sum r=130,\qquad \sum r^2=490,\qquad \sum r^3=1930.
$$

The key step rules out an uncovered point x. On each line through x
the other three multiplicities sum to ten. For
$g(a)=4a^3-33a^2$, the sum of g on these three is at least −650, with
equality precisely on permutations of (0,5,5) and (3,3,4). The global
sum is −8450, exactly thirteen times −650. Thus no point has
multiplicity one or two. The moments now force four uncovered points
and six fivefold points.

Fix a fivefold point u. Its join to any uncovered point has a second
fivefold point with exactly the complementary set of plane labels.
There can be only one such partner, since two distinct points lie
together in at most two selected flats. Hence all four uncovered points
lie on a single line through u. This exceeds its size.

With zero excluded, $(r-1)(r-4)(r-5)$ is nonnegative and sums to zero.
On the remaining values $(r-1)(r-4)$ is also nonnegative with zero sum.
Hence every point has multiplicity one or four. If eleven flats were
present, deleting one through a chosen point and then instead deleting
one missing it would give two consecutive multiplicities in {1,4}.
This is impossible.

## Equality and the finite reconstruction

Label the ten flats by 0 through 9. Identify each point with the set
of labels of the flats containing it. Lean proves the following facts.

* There are ten singleton points, one per flat. All supports are distinct.
* The thirty four-element supports form a Steiner 3-(10,4,1) system.
* A line has two singleton points minus the number of selected flats
  containing it. Any pair on the line has as common labels exactly
  those flats. For disjoint four-element supports the singleton labels
  are precisely the two missing labels.

These are `cap_size`, `one_single`, `labels_injective`, `steiner`,
`cap_identity`, `line_labels` and `missing_labels` in `ArcFamily`.

[The enumerator](equality.py) starts with the four supports through
the pair {0,9}. Their other two labels partition the other eight labels
into pairs, so we may number the pairs consecutively. For the first
uncovered triple, branch on all seven candidate fourth labels and
reject a repeated triple. This gives 24 labelled completions after
normalization. No count of isomorphism classes is intended.

Every line has at least two fourfold points. For two such supports X,Y
the following rules force the entire line.

* Two common labels give all four supports containing the pair.
* One common label i gives singleton i, X and the two supports meeting
  X exactly in i. There are exactly two such supports in each checked
  table. The other two fourfold points on this line must have that
  intersection with X by the common-label identity.
* Disjoint supports give X,Y and the two missing singleton labels.

For each table the code verifies all 780 joins and all ten selected
flats. It then takes each line and a point off it and forms the union
of the four joining lines. Such a union has 13 points. Every flat is
obtained in this way because it contains a line and another point.
In all 24 tables the code finds 40 distinct unions, checks each for
closure, and counts four flats through every line. Thus equality is
possible for a selected family, while the full family violates the
two-per-line condition.

## Residual matrix bridge

[ResidualDesign.lean](ResidualDesign.lean) imports the repository's
[residual collapse](Residual.lean) from main at `3254078`. For a rational
130 by 40 matrix N assume entries in [0,1], row sums four, and inner
products one between distinct columns. The sum of squared entries is
$130\cdot16-40\cdot39=520$. The imported theorem forces integrality.
The rows now give four-element supports on the column labels, with a
unique row on each pair. The resulting design gives
`residual_shared_row` directly from the matrix equations. Eleven closed
13-column sets force some row supported inside at least three of them.
The matrix equations alone do not supply the two-per-line hypothesis.

## Replay

Run `bash check.sh` from this directory, or `lake env bash subplanes.sh`
with the pinned Mathlib cache already present. The latter checks the
20 named new declarations with warnings as errors, audits their axiom
lists, replays Subplanes, Residual and ResidualDesign with leanchecker,
and runs the independent Python enumeration with assertions disabled.
