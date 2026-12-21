# Exact trifference for one ternary block

For three blocks of alphabet sizes m,n,3 with 2 ≤ m ≤ n, the exact maximum size of a trifferent family is **m+n if m=n and 3 divides m, and m+n−1 otherwise**. This is a mixed perfect hashing result. The unrestricted asymptotic Atlas problem remains open. No priority claim.

### Argument

Call a word a core word if both its row and column occur again. Two core words in a row must have different colors. A third word there forces all three colors. Any column witness for either core word has to be among the three, since otherwise it would need the missing fourth color. Therefore the core pair is parallel. Three core words in the row would all be parallel and exclude every fourth word.

Give a private row two units and charge one unit per core word to its row. Every row pays at most two. Do the same by columns. Every word collects at least two, giving m+n. Equality requires full payments and no word private on both sides. If n>m some word has a private column. Its row then carries a parallel core pair. All other words have the remaining color. No other column can carry a core word, and no further word can use the parallel column without violating separation with the private-column word. Thus there are at most n+1 words, a contradiction.

For m=n the same argument excludes every private symbol at equality. Each row and column pairs two words. The two mates of any word are distinct, since a parallel pair forces every outside word to have the remaining color and such words could not be paired in another row. A word and its two mates therefore see all three colors. Summing the indicator of color zero over those triples counts every zero-colored word exactly three times, so 3 divides 2m.

When m=n=3k, use k disjoint six-cycles, coloring the edges 0,1,2,0,1,2 in cyclic order. Triples within a component separate by the six-word check. Across components the row or column separates.

For sharpness in the remaining cases put colors 1 and 2 at (0,0), color 0 at (i,1) for i>0 and at (0,j) for j≥2. The theorem uses Option alphabets and explicit sum indices to avoid cardinality coercions.

The final declaration is `Trifference.ThreeBlock.exact_maximum` in [Ternary.lean](Ternary.lean). Both constructions and the upper bounds are part of the same IsGreatest proof.
