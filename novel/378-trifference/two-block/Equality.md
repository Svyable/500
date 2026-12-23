# Equality for m × n × 3

Fix two maps on a finite labelled word set. The row and column
alphabets have sizes m,n ≥ 2. Include unused symbols. Projected cells
may repeat. We ask whether some ternary last coordinate makes the
words distinct, separates every triple and attains the global maximum.

[Equality.lean](Equality.lean), theorem `Equality.classify`, gives the
following test using only these two maps.

1. Apply the [opposite-tip merge test](Recolor.md) from #323. Reject
   if it merges two members of a constrained triple.
2. For three or fewer words accept exactly three words with m=n=2.
   Otherwise use the table below.

A private symbol appears once. A core word has neither symbol private.
Give every private symbol load two. At every other symbol the load is
the number of incident core words. In a feasible projection with at least
four words, the local bound in [#290](https://github.com/Svyable/500/pull/290)
gives load at most two.

Let I count words with both symbols private. Let Z and E count symbols
of load zero and one, respectively, across both alphabets. A symbol of
load zero may be used, for example at the centre of a star of private leaves.

| Dimensions | Accepted triples (I,Z,E) |
| --- | --- |
| m=n divisible by three | (0,0,0) |
| All other dimensions | (1,0,0), (0,1,0), (0,0,2) |

## One double count

Every word contributes two units, except that a word with two private
symbols contributes four. Counting the same units by symbols gives

**2|S| + 2I = 2(m+n) − 2Z − E.**

This identity holds at every feasible size above three. In particular E
is even. The maximum from #290 is m+n when m=n is divisible by three,
and m+n−1 otherwise. The table lists exactly the ways to lose zero or
two units. Conversely a feasible projection fitting the table therefore
attains the maximum. A repeated full word is impossible because any third
index would give a nonseparated triple.

All three alternatives in the second row occur. Start with the six-cycle
from #290. Adding one isolated word on a new row and column gives (1,0,0)
on 4 × 4. Adding an unused row instead gives (0,1,0) on 4 × 3.
For (0,0,2), use the five edges of a path on six vertices on 3 × 3,
coloured 0,1,2,0,1 in order. Its constrained triples are consecutive
edges. These examples are illustrations.

## What the missing symbols force

For a code of at least m+n−1 words, an unused row can be deleted at no
cost. If m ≥ 3, the reduced dimensions must attain the sum bound. Thus
m=n+1 and n is divisible by three. Interchange rows and columns for the
other direction. If m,n ≥ 3, an isolated word can be deleted along with
both its symbols. The reduced dimensions again attain the sum bound,
so m=n and m−1 is divisible by three.

The Lean declarations are `defect`, `equality_iff`, `classify`,
`unused_row` and `isolated_word` under `Trifference.ThreeBlock.Equality`.
The test classifies labelled projections, without enumerating their
isomorphism classes or claiming a result on unrestricted code length.
