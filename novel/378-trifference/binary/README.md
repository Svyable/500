# Binary coordinate, arbitrary remaining alphabets

For n,q ≥ 2, the largest trifferent subset of 2 × n × q has n+q−2 words.
The declaration Trifference.Binary.exact_maximum enumerates the distinct
words by Fin k, with coordinate functions into the three finite alphabets.

In a family of at least three words, no two agree in both nonbinary
coordinates. Otherwise any third word gives a bad triple. Moreover every
word has a unique row or a unique column. If it shared both, the two
partners would be distinct and the three words would fail separation.

If all rows or all columns are unique, the bound follows directly.
Otherwise reserve a repeated row and a repeated column. Assign each word
to its unique row if possible, and to its unique column otherwise. This
injects the family into the remaining n+q−2 labels.

For equality take the two axes without their intersection, with a constant
binary coordinate. In any triple two words lie on one axis and the other
coordinate separates the triple. This includes the 2 × 2 × 2 endpoint.

## Which families attain the maximum?

For n,q ≥ 3, choose a row p and a column r. Use the whole row and column
except for their intersection. Choose the bit independently at every
occupied cell. These are **all** the maximizers (`maximum_iff_cross`).

Indeed, equality forces the injection above to hit every available label.
Each nonreserved row is therefore unique, so every repeated row equals p.
Each nonreserved column is unique and was charged by a word with a
repeated row. Hence every word charged to its row must lie in column r.
This accounts for both axes and excludes their intersection. Conversely,
two of any three cells lie on the same axis. Their varying coordinate
separates all three, whatever the bits.

When the shape is 2 × 2 × q with q ≥ 3, only the last coordinate can
separate triples. Every pair extends to a triple, so each last symbol
occurs once and the other two bits are arbitrary (`two_binary_iff`).
For 2 × q × 2 interchange the last coordinates. In the binary cube
any two distinct words attain the maximum.

### Counting labelled subsets in Lean

For fixed, labelled alphabets, the numbers of maximum subsets are

| Dimensions | Count |
| --- | ---: |
| 2 × n × q with n,q ≥ 3 | n q · 2^(n+q−2) |
| 2 × 2 × q with q ≥ 3, up to coordinate order | 4^q |
| 2 × 2 × 2 | 28 |

In the first case the unique repeated row and column recover the centre,
so no two choices count the same subset. In the second case choose one
bit pair per last symbol. The cube gives eight choose two.

[Count.lean](Count.lean) proves `Trifference.Binary.exact_count` for
all n,q ≥ 2. `total` counts finite sets of words admitting an injective
separating enumeration of the optimal size from `exact_maximum`.
The enumeration is a proposition, so reordering it cannot affect the count.
The helper `countGraphs` constructs a bijection with a choice of centre
and a function on its occupied cells. The two thin cases use a single
support and a pair of bits. The cube uses the cardinality of two-element
subsets. The workflow pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842
for this file. The original classification still uses only Init.

### Prior work and scope

Deleting a binary coordinate preserves separation of triples. In the
language of heterogeneous perfect hash families the two remaining rows
have strength three. The unique-row-or-column argument is already a
special case of the singleton-array method of Colbourn, Dougherty and
Horsley, [Lemma 6](https://arxiv.org/pdf/2101.02343#page=5), adapting
Blackburn. Our equality and labelled-count arguments are short consequences.
We found no explicit statement of this mixed-alphabet labelled count in
the sources checked. This is not a priority claim.
[Kurz, Table 1](https://arxiv.org/pdf/2310.13563#page=3) counts equivalence
classes of ternary codes, a different enumeration.
