# Atlas 399 · Exact completion thresholds for parallel ternary subspaces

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

[AllDimensions.lean](AllDimensions.lean) proves the corresponding exact
theorem in every positive dimension $k$, allowing the finite ambient length
to vary. For $m=3^k$ and $m\ge a\ge b\ge 0$, a profile forces trifference
of two full parallel cosets **if and only if** $2a+b>2m$. At or below the
boundary a counterexample exists in some finite length. The seven-coordinate
construction gives the stronger fixed-length statement for $k=2$.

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

## The construction in all dimensions

Start from a trifferent linear space $V$ of size $u$. Its elements will
index the fibers of two parallel cosets of size $3u$. For $v\in V$, each
$x\in\mathbf F_3$ and each plane label $c\in\{0,1\}$, concatenate one
seven-symbol block from the construction above per coordinate of $v$,
using that entry of $v$ as $y$.

Mark any $s$ of the $u$ fibers. In a marked fiber keep $x=0,1$ on both
sides. In an unmarked fiber keep all three $x$ on the first side. The
two counts are $3u-s$ and $2s$. A triple from one fiber separates in any
of its blocks by the local table. For two fibers, choose a coordinate
distinguishing their two vectors and use the local table there. For three
fibers the final symbol of a block separates them by trifference of $V$.
The full pair fails at the same three local indices in any one fiber.

Setting $s=0$ proves that the new common direction is trifferent. Starting
from a one-word space and iterating gives every dimension. The proof checks
linearity, disjointness, injectivity, the two translation permutations,
finite coordinate sets and exact subset counts. To realize any smaller
sorted profile use $s=\min(u,3u-a)$, then take subsets of the two sides.

## Scope and replay

The starting point was the translation and reflection argument in
[Svyable/500, Dense.lean](https://github.com/Svyable/500/blob/51051a06c703ff97fc3e9b49df6f23c65d28e73c/novel/399-trifference36/Dense.lean).
Its sufficient condition for planes was at most five omissions per pair.
The new argument uses the two orientations separately, handles every
dimension and determines the full two-plane boundary. Historical
priority has not been established.

Run `bash check.sh` with Lean 4.36.0. All three modules use Lean core only.
The endpoints `TernaryDensity.Plane.sharp` and
`TernaryDensity.Tower.exact_threshold` quantify over maps and
retained subsets themselves. The seven-coordinate checks use
kernel reduction. No external enumeration is an input to the theorem.
