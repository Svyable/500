# Two exceptional words in a 3 × 3 × q code

For q ≥ 5, the known maximum is q+2 ([#290](https://github.com/Svyable/500/pull/290)).
[Ternary.lean](Ternary.lean) treats the equality case directly. It uses
the size as a hypothesis and does not import the maximum theorem.

A cell records the first two coordinates. A layer fixes the last one.
A pair in one layer must be separated from every third word by the
cells alone. Checking all such pairs suffices because three different
layers separate themselves.

## Classification in Lean

* `classify` gives a necessary and sufficient construction. Start with
  one word in every layer. Add two exceptional words and test each
  same-layer pair involving an exception against all third words.
  The base is not a canonical choice.
* If the exceptions go into one layer, it has three words and all other
  layers use the same cell (`forced`). If the exceptions go into different
  layers those two layers have two words each. Together the other layers
  use at most two cells (`palette`).
* `sharp` gives six words on only three of four layers, so the construction
  misses an extremizer at q = 4.

The hard direction is `repair`. In any code of at least seven words, two
deletions suffice to make layer labels distinct. A triple in a layer leaves
at most one cell compatible with its three pairs. This excludes a fourth
word in that layer in the presence of a fifth word, and excludes any other
doubled layer. With no triple, three doubled layers would require a pair
from the third layer and a seventh word to separate using only the two
cells allowed by the first two layers. The finite lemmas `triple` and
`colors` check these restrictions on the nine cells by kernel reduction.
At size q+2 the surviving injection is a bijection.

## Labelled count in Lean (q ≥ 5)

The number of unordered maximum subsets on labelled alphabets is

**36q + q(q−1)(9 + 18·2^(q−2)).**

Count by the actual repeated layers to avoid counting choices of deletions.

1. **One triple.** Choose its layer and the common outside cell in 9q
   ways. Relabel the outside cell as (2,2). The triple must use three
   different rows or three different columns. For three different rows,
   the pairs involving row 2 must use columns 0 and 1 in either order.
   Hence the row-2 word has two choices of column and both other words
   have the opposite column. Transposing supplies two disjoint choices.
   All four work, contributing 36q.
2. **Two pairs.** Fix the two layers in increasing order. If the first
   pair shares a row or column (18 choices), normalize it to (0,0),(0,1).
   Every other word has column 2. The second pair must be (1,2),(2,2)
   to separate from the first pair, leaving only (0,2) for singletons.
3. Otherwise the first pair has distinct rows and columns (18 choices).
   Normalize it to (0,0),(1,1). The second pair lies on row 2 or column 2.
   Both on one line cannot separate from both first-layer words. For a
   pair (i,2),(2,j) with i,j in {0,1}, separation from (0,0) and (1,1)
   requires i ≠ j. Each of these two choices leaves exactly two cells
   available. For (0,2),(2,1) these are (1,2),(2,0), and swapping symbols
   0 and 1 gives the other case. The singleton layers choose independently.

Multiplying the last two contributions by q choose 2 gives the formula.
The first three values are 3,240, 9,126 and 24,822. 
[Enumerate.lean](Enumerate.lean) proves `Trifference.Ternary.labelled_count`
for actual finite subsets of labelled words. The layer representation is
bijective with these subsets. Each layer is occupied by `classify`, so
the two excess words give a unique weakly increasing pair of layer labels.
A finite kernel check counts the nine-cell templates by the number of
allowed singleton cells. It includes 12 internally separating triples
with no possible outside cell. These contribute zero. The unbounded
step counts all independent choices on the remaining layers.
