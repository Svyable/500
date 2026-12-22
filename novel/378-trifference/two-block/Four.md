# A sharp density bound for mixed perfect hashing

A family of N distinct words on alphabets of sizes m, n, q separates triples
if every three different words have three distinct entries somewhere.
Assume m,n ≥ 2. Write D = q+1 and L = floor(D²/4).

**Theorem.** For q ≥ 3 we have DN ≤ L(m+n). For every q ≥ 3,
put r = floor(D/2), s = ceil(D/2). Equality holds for some family exactly
when (m,n) is a nonzero nonnegative integer combination of

    (binom(q,r-1), binom(q,s-1)) and its reversal.

In particular **5N ≤ 6(m+n)** for four colors, with equality possible
exactly at sums of (4,6) and (6,4). Thus the maximum on 4k × 6k × 4
is 12k for every positive k.

[Four.lean](Four.lean) proves the universal four-color bound and exact
4k × 6k × 4 maximum. Its simple_density lemma handles arbitrary palettes
under the single-occupancy hypothesis with an explicit budget parameter.
The general induction and equality classification below are written proofs.
This is a mixed-alphabet result within Atlas 378. The unrestricted ternary
asymptotic problem remains open.

## Counting at both ends

Think of words as colored edges from rows to columns. First suppose
cells are singly occupied. Call an edge core if both its endpoints occur
again. At a core edge uv, consider all core edges incident to u or v.
They have distinct colors. Indeed a same-end pair of equal color would
force its other endpoints to be private, by testing against a third
edge through either of them. A disjoint pair of equal color would fail
against uv. Hence the two core degrees sum to at most D.

Give each symbol L units. A private symbol pays D to its unique edge.
A symbol of positive core degree d pays D-d to each incident core edge.
This costs d(D-d) ≤ L. Each edge receives at least D, proving the bound.

## Repeated cells

Two words in the same cell consume two colors which cannot appear
elsewhere. Delete those words. At q = 4 the remainder has only two
colors, so rows or columns alone must separate every triple. With at
least three remaining words the projected cells are distinct and the
[two-block bound](TwoBlock.lean) gives at most m+n-2 words. With at
most two the same estimate is automatic. Thus N ≤ m+n.

At q = 3 use [the ternary bound](Ternary.lean), including the trivial
case N ≤ 3. For q ≥ 5 induct by deleting the pair. The coefficient
L/D increases by at least 1/2 when q increases by two, since it is
D/4 for D even and D/4 - 1/(4D) for D odd. As m+n ≥ 4 this pays for
both deleted edges, strictly when m+n > 4.

## Equality forces a covering

For q = 3 the criterion is precisely the [ternary theorem](Ternary.md).
If m+n = 4, neither binary coordinate can separate any triple, so N ≤ q
while 4L/D > q, and both proposed generators have coordinate sum at
least six. Hence assume q ≥ 4 and m+n > 4. Equality excludes repeated cells. Since L > D,
no private symbol can spend its full budget. No symbol can go unused.
Thus every edge is core, every degree is r or s, and adjacent degrees
sum to D. Each connected component has constant degree on each side.

Label every vertex by the set of colors missing there. Orient the
component so rows have degree s and columns degree r. Their labels
have sizes r-1 and s-1 respectively. At any edge the two incident
palettes meet exactly in its color and cover all q colors. Thus its
labels are disjoint and the unique color outside their union is its ink.

At a vertex with label X, every color i outside X occurs exactly once.
Its neighbor on that edge must have label complement(X ∪ {i}).
Consequently the map to the bipartite graph of disjoint labels is
locally bijective. This target is connected. Any exchange of one
element of a row label can be made in two steps through the complement
of the union of the old and new labels, and every column has a neighbor.
Across each target edge the lifts match the two fibers bijectively.
All fibers therefore have the same positive size, giving the claimed
integer multiple for this component.

Conversely use the target itself, with the missing color on each edge.
Three edges failing both row and column separation form a three-edge
path. At its middle edge the two outer colors are different from the
middle color and from each other by the palette description. Disjoint
copies and transposes remain separating, since two edges in one copy
differ in a row or column and a third in another copy differs in both.
Counting incidences gives equality.

## Prior work

Complementing the column labels identifies the construction with the
adjacent-level subset graph colored by set difference. See Jennifer J.
Quinn and Arthur T. Benjamin, [Strong Chromatic Index of Subset Graphs](https://math.hmc.edu/benjamin/wp-content/uploads/sites/5/2019/06/Strong-Chromatic-Index-of-Subset-Graphs.pdf),
Theorem 1 (1997). In particular the tetrahedral construction itself is
classical. For odd q the regular covering argument is closely related
to [Strong edge colorings of graphs and the covers of Kneser graphs](https://arxiv.org/abs/2101.04768),
Theorem 2.2. The two label classes here keep the two sides distinct.
No priority claim for the density or classification argument.
