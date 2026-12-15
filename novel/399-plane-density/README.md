# Atlas 399 · Exact completion thresholds for parallel ternary subspaces

## Exact criterion for an arbitrary finite family

Let $r\ge 2$ parallel cosets of a ternary subspace have size $m=3^d$
each, with $d\ge 1$. Keep $n_j$ words in coset $j$. A profile forces
completion if every trifferent selection of these sizes has a trifferent
full union, over all finite ambient lengths.

**Theorem.** Order the two smallest counts as $b\le a$. The profile
forces completion exactly when

$$
2a+b>2m.
$$

Equivalently every pair passes the two-coset test. The sufficiency
direction holds at every length. For necessity one may have arbitrarily
many other cosets with **all** their words retained. The failing examples
have a trifferent common direction. See
[ManyCosets.lean](ManyCosets.lean), theorem `Family.exact_profile`.

[Omission.lean](Omission.lean) gives the sharp aggregate threshold.
Fewer than $2m/3$ omissions force completion, independently of $r$.
At exactly $2m/3$ omissions the only profiles permitting failure omit
$m/3$ from each of two cosets and zero elsewhere. Every designated pair
realizes this obstruction in some finite length. For example, among
three parallel planes of nine words each, 22 selected words always
force completion. Of the 21-word profiles, only $(9,6,6)$ can fail.
The explicit array below realizes all three-plane and four-plane
boundary profiles at length eleven.

### How the other cosets can be full

Start with a failing two-coset example of length $N$ from
[AllDimensions.lean](AllDimensions.lean). Give those two labels the
same tag and every additional label a fresh tag. Each new coset starts
as a copy of the first. Use two types of coordinates.

1. For each ordered pair of tags $p,q$, the value is 0 on tag $p$,
   1 on tag $q$ if different, and 2 otherwise.
2. For every old coordinate, tag $p$ and ternary scalar $t$, copy the
   coordinate and add $t$ precisely on tag $p$.

All new coordinates have a common linear part across the cosets.
The Lean construction indexes tags by the $r$ original labels, allowing
one unused tag. Its length is $r^2+3rN$. Pure tag coordinates separate
triples with three distinct tags. If just two words share a tag, they
differ on some old coordinate. Shift the singleton's tag so it takes
the missing value there. For one tag, trifference follows from either
the original selection or the trifferent direction. A bad triple in the
completed original pair stays bad since its three words have one tag
and undergo the same shift everywhere. Finally thin the other cosets
to any prescribed sizes.

These results
concern completion within the given cosets, leaving unrestricted
trifference numbers and the exponential rate open.

## Three and four planes at short lengths

[Compact.lean](Compact.lean) proves that the same exact criterion already
holds for **three planes at every length at least 10** and **four planes
at every length at least 11**. Thus for four parallel planes at length
eleven, 31 selected words always force completion to all 36. At 30
selected words the only profile allowing failure is $(9,9,6,6)$ up to
permutation, and this profile really does allow failure. These are
statements about the given planes. No optimality of the starting
lengths is claimed.

[CosetArray.lean](CosetArray.lean) gives one array for all boundary cases.
Label the planes $A,B,C,D$, with $B$ the smallest selection followed by
$A$. In each plane use all $(x,y)$ in the ternary field. Add the offsets
in the following table to the indicated linear part. The $A$ offset
is always zero. With only three planes, drop $D$ and the last coordinate.

| Coordinate | Linear part | $B$ | $C$ | $D$ |
|---:|---|---:|---:|---:|
| 0 | 0 | 2 | 1 | 0 |
| 1 | $y$ | 0 | 0 | 0 |
| 2 | $y$ | 1 | 1 | 2 |
| 3 | $y$ | 2 | 1 | 1 |
| 4 | $x$ | 1 | 2 | 0 |
| 5 | $x$ | 2 | 1 | 0 |
| 6 | $x+y$ | 1 | 2 | 1 |
| 7 | $x-y$ | 1 | 0 | 2 |
| 8 | $x-y$ | 1 | 1 | 1 |
| 9 | $x-y$ | 1 | 2 | 0 |
| 10 | 0 | 2 | 2 | 1 |

The two constant coordinates separate triples on three different planes.
For a repeated plane, subtract the first point's linear part. The Lean
table then needs only two labels and two difference vectors. Failure can
occur only on $A$ and $B$ with a common $y$ and three distinct $x$
values. The triple $A(0,0), A(1,0), B(2,0)$ does fail. The selection
rule in the two-plane construction avoids every such triple while
retaining as many points as desired on the other planes. Repeating
coordinates preserves the result.

The array was found by a finite set-cover search. The solver is not
used in the proof. The endpoints `Compact.sharp`, `Compact.thirty` and
`Compact.witness` check the actual word construction and the upper bound.

## Two planes at fixed length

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

Run `bash check.sh` with Lean 4.36.0. All seven modules use Lean core only. The script checks 25 axiom
reports and replays each module through the kernel.
The endpoints `TernaryDensity.Plane.sharp` and
`TernaryDensity.Tower.exact_threshold` quantify over maps and
retained subsets themselves. The seven-coordinate checks use
kernel reduction. No external enumeration is an input to the theorem.
