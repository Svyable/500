# Atlas 399 · Which occupancies force completion of two parallel planes?

Let two distinct parallel affine planes in a ternary word space of length
$n$ contain $a$ and $b$ selected words, with $9\ge a\ge b\ge 0$.
Suppose every three distinct selected words take three different symbols
in some coordinate. For which profiles must all eighteen words satisfy
the same condition?

**Answer for every $n\ge 7$, including eleven.** Exactly when
$2a+b>18$. The implication above this threshold holds at every length.

| First plane | Least count in the second that forces completion | Last counterexample |
|---|---:|---:|
| 9 | 1 | 0 |
| 8 | 3 | 2 |
| 7 | 5 | 4 |
| 6 | None with $b\le 6$ | 6 |

All smaller sorted profiles admit counterexamples as well. The conclusion
concerns the union of these planes. It does not preserve arbitrary other
words of a larger code or settle the unrestricted value of $T(11)$.

## Why the larger count has coefficient two

[Density.lean](Density.lean) proves a more general sufficiency theorem.
Take at least two parallel cosets of any finite ternary subspace of size
$m$. In each pair, write $a\ge b$ for the numbers of selected words.
If $2a+b>2m$ for every pair, trifference on the selection implies
trifference on the whole union. There is no assumption that the
direction is itself trifferent.

A mixed triple using one plane twice can be reflected through the sum
of the two offsets, interchanging the planes. Put the two words in the
larger selection's plane. For simultaneous translation by a parameter
of the common direction, at most $2(m-a)+(m-b)<m$ shifts fail to keep
all three words. A triple inside a single plane can be moved to one with
more than $2m/3$ selected words. For three distinct planes the sum of
their counts is greater than $2m$ by applying the pair condition to
the two smallest counts. In all cases an allowed shift exists, and
coordinatewise permutations preserve separation.

## Matching examples

[Boundary.lean](Boundary.lean) uses the same two affine planes for every
counterexample, with $c$ either zero or one and $x,y\in\mathbf F_3$.

$$
(c+y,c-y,c+x,c+x+y,c+x-y,c-x,y).
$$

For $0\le s\le 3$ and each $y<s$, keep $x=0,1$ in both planes. For
the other values of $y$ keep all three $x$ in the first plane alone.
This gives the four profiles $(9-s,2s)$. Lean checks trifference directly
and verifies the exact sizes and disjoint affine parametrization. The
completed pair fails at $(c,x,y)=(0,0,0),(0,1,0),(1,2,0)$. Taking subsets
gives every other profile below the threshold. Repeating coordinates
preserves the example in every larger length.

## Scope and replay

The starting point was the translation and reflection argument in
[Svyable/500, Dense.lean](https://github.com/Svyable/500/blob/51051a06c703ff97fc3e9b49df6f23c65d28e73c/novel/399-trifference36/Dense.lean).
Its sufficient condition for planes was at most five omissions per pair.
The new argument uses the two orientations separately, handles every
dimension and determines the full two-plane boundary. Historical
priority has not been established.

Run `bash check.sh` with Lean 4.36.0. Both files use Lean core only.
The endpoint `TernaryDensity.Plane.sharp` quantifies over the affine
maps and retained subsets themselves. The seven-coordinate checks use
kernel reduction. No external enumeration is an input to the theorem.
