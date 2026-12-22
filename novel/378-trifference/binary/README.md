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

### Counting consequence (written)

For fixed, labelled alphabets, the numbers of maximum subsets are

| Dimensions | Count |
| --- | ---: |
| 2 × n × q with n,q ≥ 3 | n q · 2^(n+q−2) |
| 2 × 2 × q with q ≥ 3, up to coordinate order | 4^q |
| 2 × 2 × 2 | 28 |

In the first case the unique repeated row and column recover the centre,
so no two choices count the same subset. In the second case choose one
bit pair per last symbol. The cube gives eight choose two.
