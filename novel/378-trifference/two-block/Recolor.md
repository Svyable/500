# How many ternary completions does a fixed projection admit?

Fix two maps a,b on a finite labelled index set W. The alphabets are
arbitrary and repeated cells are allowed. We count functions c from W to
{0,1,2} for which every triple of different indices is separated by a, b
or c. For fewer than three indices this condition is vacuous. For three
or more it automatically excludes identical full words.

Call a triple constrained when neither a nor b separates it. Join two
indices when they occur in a common constrained triple. Let r be the
number of connected components containing a triple, and f the number
of isolated indices.

**The number of completions is zero or 6^r · 3^f.** Given one completion,
all others arise uniquely by permuting its colours separately in each
active component and choosing arbitrary colours on the isolated indices.
This counts labelled assignments, without quotienting by permutations.
It does not decide feasibility from r and f alone.

## Why one shared index suffices

Compare two valid completions. On a constrained triple xyz they differ by
a unique permutation. If w shares a coordinate with x, the permutation
also works at w. For example, suppose the shared coordinate is a. Pick a
pair among xyz with equal b. If it includes x, add w. Otherwise the pair
is yz. Either y and z have equal a, or one shares a with x and hence w.
In each case we have another constrained triple with two known colours.
The third is forced.

Now let xuv be constrained. If u or v shares a coordinate with x, the
previous argument gives a second known colour and forces the third.
Otherwise u and v coincide in both fixed coordinates. If either is in
xyz we are done. If both are outside, pairing them with x and then y
would force x and y to have the same colour, impossible.

Thus permutations propagate through a chain of overlaps. Conversely each
constrained triple lies in one component, so every independent choice
works. Each active component contains all three colours, making its
permutation recoverable.

## The boundary

With three fixed coordinates the implication already fails on five
indices. Read the last two columns as alternative completions.

| Index | a | b | e | c | d |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 2 | 2 | 1 | 1 |
| 2 | 2 | 0 | 2 | 2 | 2 |
| 3 | 0 | 1 | 1 | 1 | 2 |
| 4 | 1 | 0 | 1 | 2 | 1 |

Triples 012 and 034 both need the final coordinate. The two completions
agree on 012 but swap colours 1 and 2 on 034. Two distinct triples on
four or fewer indices share at least two indices, so five is minimal
for this failure (the minimality observation is written only).

[Recolor.lean](Recolor.lean) proves `classification`, `count`, `count_all`
and `four_block_failure` in `Trifference.ThreeBlock.Recolor`. The
separation predicate is the one in [Density.lean](Density.lean).
This is a fixed-projection result, with no claim of historical priority
or resolution of unrestricted trifference.
