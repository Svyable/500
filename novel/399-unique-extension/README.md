# Atlas 399 · Unique extension of three parallel planes

A ternary code is trifferent if every three distinct words show all three
symbols together in some coordinate. A plane here is a coset of a
two-dimensional subspace over the field of three elements, so it has
nine words. Parallel planes have the same direction.

**Computer-assisted theorem.** In length eleven a trifferent union of
three parallel planes admits **at most one** fourth parallel plane
preserving trifference. Four-plane unions do exist. They all have the
same normal form up to isometry, with nonconstant coordinate directions
of multiplicities $4,3,2,2$ and no constant coordinate on the common
subspace.

This determines two structured maxima.

* Every length-eleven trifferent code containing three complete parallel
  planes has at most **36 words**, even if the other words are initially
  unrestricted. Equality forces the unique four-plane form.
* Every length-eleven trifferent code contained in five parallel planes
  has at most **36 words**. The upper bound allows arbitrary occupancies.
  A 37-word code must meet at least six cosets of every plane direction.

The normal form also excludes any trifferent union of four parallel
planes in length at most ten. Padding by constant coordinates would give
a forbidden constant coordinate at length eleven. Consequently a code
in length at most ten containing three full parallel planes cannot have
a single further word.

## What is formal

[NormalForm.lean](NormalForm.lean) proves that the displayed example
gives 36 distinct words satisfying trifference. This Lean theorem is
unconditional. The construction attains the existing size 36 benchmark.

[UniquePlane.lean](UniquePlane.lean) proves the reductions
`two_extra`, `three_full` and `five_cap` with the finite predicate
`UniqueFourth` as an explicit hypothesis. They use the completion
theorem from [Density.lean](../399-plane-density/Density.lean).
The proof of that predicate consists of the normalizations below and the
exhaustive [C++ census](direct.cpp). [Python](orbit.py) checks the
classification by orbit and all 7,140 triples in the example. The
enumeration and normalization are outside the Lean kernel. No claim is
made about the unrestricted maximum $T(11)$ or historical priority.

## The density argument

Suppose three distinct parallel planes each contain at least $m$ words,
where $7\le m\le9$. An additional plane with occupancy $h$ satisfying
$2m+h>18$ completes together with the first three. Indeed every pair of
the four passes the two-coset density test. Thus **at most one** other
parallel plane can exceed $18-2m$. In particular, if $m=9$, even one
additional word forces completion of its plane. Every other word lies
in one of the cosets of that direction, so all additional words have to
lie in this same fourth plane.

For five planes, write the occupancies as $a\ge b\ge c\ge d\ge e$.
If their sum is at least 37, then $c+d+e\ge19$ and $c\ge7$.
Thus $2c+e\ge19$. Both of the last two planes would have to complete
with the first three, a contradiction. The 36-word example realizes
both upper bounds.

## Finite reduction

Translate one plane to the origin. Each coordinate on the common
direction is a linear form on the two parameters. Up to scaling the
nonzero forms are $x,y,x+y,x-y$. All four must occur. If a class is
absent, take independent vectors $p,q$ with $p+q$ in its kernel.
A coordinate separating $0,p,q$ would have to be nonzero and vanish
on $p+q$, hence be in the missing class. The linear maps in the Lean
frame preserve subtraction, which also gives additivity and linearity
over the prime field.

Every permutation of these four classes comes from a change of
parameter basis followed by rescaling coordinates. Indeed the invertible
two-by-two matrices over the ternary field have order $8\cdot6=48$.
An element fixing all four projective directions is scalar, since it
fixes the two axes and their sum as lines. The induced group therefore
has order 24. Sort the four multiplicities in decreasing order, then
place the zero forms last. There are 38 sorted shapes of total length
eleven.

For each shape the first $x$ and first $y$ coordinates determine the
translation that makes those two entries of a coset representative
zero. The remaining nine entries range freely over $3^9=19,683$ indices,
read in increasing coordinate order with the first free digit least
significant. Addition and subtraction of these representatives preserve
the two fixed zeros.

## Exhaustion

For each shape the search fixes only the zero coset and performs the
following exact tests.

1. Generate all normalized representatives and all nine words in
   each coset. Retain each nonzero coset $X$ whose union with the
   zero coset $V$ is trifferent. For a mixed triple of type $(V,V,X)$,
   translate its first point to zero by an element of $V$. Check all
   eight other points in $V$ against each of the nine points in $X$.
   The reverse type follows by reflection through the sum of offsets.
   Single planes are trifferent since all four directions occur.
2. Make an edge $X,Y$ when $Y-X$ passes the pair test and the triples
   of type $(V,X,Y)$ are trifferent. Translation again fixes the first
   point at zero, so 81 direct comparisons suffice. Each comparison
   uses the two masks for symbols one and two. One word must show a
   one where the other shows a two, in either order.
3. For each triangle $X,Y,Z$ in this graph, the only untested type
   has one word in each nonzero coset. Subtract the representative
   of $X$ and apply the 81-comparison test to $Y-X,Z-X$. This
   characterizes the four-plane unions containing $V$ exactly.
4. For every successful triangle, register its three edges. A second
   registration of an edge would exhibit two different completions
   of the same triple of planes. The checker fails immediately in
   that case. Translating one of any three common planes to the
   origin proves the required unique extension property.

The 38 shapes give 2,736,360 edges in total. The only shape with a
successful triangle is $(4,3,2,2)$. It has 5,712 surviving nonzero
cosets, 75,936 edges, 576 successful triangles, and no repeated edge
among those triangles. These are counts in the normalized search,
before quotienting by permutations within the four blocks.

## Normal form and reproduction

In the four blocks use the forms $x,y,x+y,x-y$, respectively.
Add the following offsets modulo three.

| Coset | $x$ | $y$ | $x+y$ | $x-y$ | Index |
|---|---|---|---|---|---:|
| First | 0000 | 000 | 00 | 00 | 0 |
| Second | 0220 | 021 | 10 | 00 | 386 |
| Third | 0212 | 000 | 10 | 10 | 2453 |
| Fourth | 0022 | 021 | 22 | 21 | 13038 |

Within-block permutations fix the zero plane. The Python check
renormalizes the other three representatives after each permutation.
The resulting orbit has size $4!3!2!2!=576$ and equals the entire list
of successful triangles from the census.

Run `bash check.sh` with Lean 4.36.0, a C++17 compiler and Python 3.
The script checks the census and orbit, audits the Lean proofs with
warnings fatal, and runs independent kernel replay. No solver or
external data file is needed.
