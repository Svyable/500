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
