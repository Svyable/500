# The five-color strip: buy a column for one word

Let F(m,n,q) be the maximum cardinality of a family of distinct words
in an m by n by q box in which every triple has a coordinate with three
distinct symbols.

**Exact theorem.** For every k >= 1,
```
F(5k,10k,5)   = 20k
F(5k,10k+t,5) = 20k+t-1  (t >= 1).
```
More generally, for m,n >= 2, F(m,n,5) <= 2m+n, with a strict
inequality whenever m>=3 and n>2m.

## The book argument

Give each word two wallets: twelve units from its column and twenty-four
from its row. Keep the core (words whose row and column are shared).
If a private column exists, retain one word there as well.
At a retained word, let r and d be its two retained degrees. The usual
decoder gives r+d<=6: the colors in the two incident fibers are distinct
and the fibers have exactly one common word. This is true even with
the one additional retained private-column word.

Each row pays floor(24/r) to each of its words; each column pays
floor(12/d). For positive r,d with r+d<=6,

```
floor(24/r)+floor(12/d) >= 12 + [d=1].
```

The budgets of 24 and 12 cover these payments. A discarded word charges
twelve units to a private symbol unused by the retained graph. Hence

```
12N + (# retained degree-one column words) <= 24m+12n.
```

If a private column exists, the extra unit gives strictness. If no
private column exists and cells are singly occupied, every row uses
at most four words: a row with at least two words sees an additional
column-neighbor ink distinct from its own colors. Thus N<=4m<2m+n in a
wide rectangle. A doubled cell consumes two globally private colors.
Delete the two words, apply the ternary theorem to the remaining three
colors, and get N<=m+n+2. This is strictly below 2m+n for m>=3.

The construction starts with the vertex-edge incidence graph of K5,
colored by the opposite endpoint. Five rows, ten columns, twenty words;
take k disjoint copies. This is the classical adjacent-level subset
graph construction. Delete any one word and replace it by t identical
row/color pairs in fresh columns. A triple with one new word reduces
to the original triple; a triple with at least two new words separates
by columns. This attains the strict upper bill. Retaining the deleted
word instead is impossible: it forms a failing triple with a new clone
and an old neighbor in its column.

## Scope

The exact endpoints are `FiveWide.exact_five_base` and
`FiveWide.exact_five_wide`; `five_cap` and `five_wide_upper`
prove both upper bounds, including repeated cells. The reusable
`tariff_cap` abstracts the two wallets, and `FiveWide.clone_valid`
does not depend on a palette or graph construction. This is an
infinite mixed-alphabet family, not the unrestricted asymptotic trifference
conjecture.

The adjacent-level construction predates this work: Quinn and Benjamin,
[Strong Chromatic Index of Subset Graphs](https://math.hmc.edu/benjamin/wp-content/uploads/sites/5/2019/06/Strong-Chromatic-Index-of-Subset-Graphs.pdf)
(1997). Searches for three-function heterogeneous perfect hashing and
mixed alphabet trifference did not locate this strict five-color
wide-strip formula. Novelty remains provisional; no priority claim.

## General palette theorem (written, not yet a Lean endpoint)

The same idea predicts and proves an exact wide family for every q>=4.
Define
```
gamma(q) = max_{1<=r<=q-1} r (1 - 1/(q+1-r)).
```
Choose the largest r attaining the maximum; put d=q+1-r,
m0=binom(q,d-1), n0=binom(q,r-1). Then

    F(k*m0,k*n0,q) = k*m0*r,
    F(k*m0,k*n0+t,q) = k*m0*r+t-1     (k,t>=1).

Here is the complete paper argument, distinct from the current Lean
five-color endpoint. Use the same core and retained private-column
word. The row wallet is gamma(q), the column wallet is 1, and the
word bill is 1: gamma(q)/r + 1/d >= 1 by r+d<=q+1. A retained
degree-one column pays strictly more than needed. Private words can
be charged to unused symbols, since gamma(q)>1. This proves
F(m,n,q)<=n+gamma(q)*m for simple cells, strictly if a private
column or private row exists. A doubled cell consumes two private
inks. For q=4 it leaves a two-color code, hence at most m+n words
including the pair. For q>=5 induct using
gamma(q)>=gamma(q-2)+1: increase an optimizing degree r for q-2
by two, keeping d fixed, and the increase is 2(1-1/d)>=1.
The base q=3 is the ternary bound. Thus doubled cells are strict
when m>=3.

If equality holds, every symbol is used, every word is core, and
every edge must satisfy gamma(q)/r+1/d=1. Since gamma(q) was defined
using the largest allowable d, this forces r+d=q+1 and r must
maximize gamma(q). The column count is the sum over the rows of
r/d (each column accounts for one unit). The chosen maximizing r
has the largest ratio r/d; hence equality requires n<=m*r/d.
Above this ratio the upper bound is strict.

For attainment at equality, take the two-level subset graph:
rows are the (d-1)-subsets of a q-element palette; columns are the
(r-1)-subsets. Join disjoint labels, coloring an edge by the unique
color outside their union. Every row has degree r, every column d.
The fibers' incident palettes meet in exactly their edge color,
so every dangerous three-edge path has three different colors.
Disjoint copies preserve separation. We have r*m0=d*n0 and
gamma(q)*m0=r*m0-n0, an integer. Replace a word by t fresh-column
clones, as above. This attains the strict upper bound. The finite
gamma formula and equality proof are not claimed Lean-verified
until the general endpoint is compiled.

There is no hidden optimization in this coefficient:
`gamma(q)=q+2-min_d(d+(q+1)/d)`. The difference between consecutive
values is `1-(q+1)/(d(d+1))`. Therefore choose the smallest integer
d>=2 with d(d+1)>=q+1; then r=q+1-d and
`gamma=q+2-d-(q+1)/d`. The global comparison follows from
`f(t)-f(d)=(t-d)(dt-(q+1))/(dt)`, whose numerator is nonnegative
when d(d-1)<=q+1<=d(d+1). The scalar identity is in TariffSlope.lean.

## Review receipts

The new five-color bounds, both exact maxima, generic cloning theorem,
undeleted-clone obstruction, general tariff certificate and scalar
optimization were compiled with warnings fatal on the existing
Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 pin.
All twelve new named declarations print only the standard foundational
axioms. Independent leanchecker replay passed for Rectangular,
FiveWide and TariffSlope. The reversed undeleted-clone proof fails
type checking. The separate Python regression checked all fifteen
positive degree pairs with sum at most six, 1,564,340 actual triple
controls and four undeleted-clone mutants, in normal and optimized
mode. Hosted exact-head CI is a separate receipt.

AI assistance was used for the mathematical exploration, Lean
implementation and independent computational checks. The general
palette theorem above is still a written proof; only its scalar
optimization and the reusable tariff/clone ingredients are checked.
