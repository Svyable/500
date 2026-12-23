# Arbitrary finite splits with a common mean

Fix the hard edges of the [K₆ construction](README.md). Each block
(u,v,w) may have any finite probability space of sublabels, using the
same space for every u at fixed (v,w). On each of the 256 undirected
cube edges in the eight layers, use an arbitrary blue probability matrix
between its endpoint spaces. Require every weighted row and column mean
on every edge to be the same b. The matrices may vary by edge and layer,
but are independent of u. This last assumption is different from
[the phase theorem](UPhase.md).

**Result.** A binary split does at least as well. When b ≤ 1/2 the
reference split with low red probability 1−2b suffices. For b ≥ 1/2
the reference split at blue mean 1/4 suffices. The case b=0 is immediate
by removing zero-mass labels.

## Four moments

For b positive divide each matrix by b to obtain a nonnegative kernel K
whose row and column means are one. Average over a uniform cube edge
and equally over both orientations. Write 1+m, k, l, n for the average
densities in K of K₂,₂, K₂,₃, K₂,₄ and K₃,₃. All vertex samples are
independent, with replacement. The reference binary values are 2,4,8,16.

For two row samples let d be the mean product of their two entries in
a common column. Then E d = 1 and E d² = 1+m, so m ≥ 0. The centered
codegree d−1 is a Gram matrix of centered rows weighted by square roots
of column masses. The expectation of its cube is a sum of squares.
Thus k = E d³ ≥ 1+3m. Also d(d−2)²(d+4) ≥ 0 gives l ≥ 12(1+m)−16.
For three rows use the common-column triple product T. Then E T = 1,
E T² = k by transposition, and E T³ = n. The inequality T(T−4)² ≥ 0
gives n ≥ 8k−16. Both l and n are at least one by Jensen.

Write r for the average product integral of K−1 around a cube face.
Every proper edge subset is a forest, so all nonempty proper terms
vanish in the centered expansion. Consequently 1+r is the nonnegative
face density in K. Two applications of Cauchy–Schwarz give |r| ≤ m.
Indeed, group opposite two-edge paths, bound twice their product by
the sum of their squares, then interchange summations and repeat on
column inner products. Each edge belongs to three faces, so its
fourth moment receives uniform weight.

## Combining the counts

Use units of 2⁻⁵⁵. The density is the unsplit polynomial plus

    b⁴ [(9625927680 + 1038090240 b)m + 1384120320 b²(k−1)
        + 62914560 b⁴(l−1) + 41943040 b⁵(n−1) + 13872660480 r].

To see this, integrate off leaves first. In a blue-compatible tuple,
soft components are complete bipartite between adjacent v labels.
The only cyclic types are the four above and K₂,₂ plus one disjoint
edge. In red the only cyclic case is an isolated square. See
[the square argument](Phase.md). The coefficient counts in
[directions.cpp](directions.cpp) are taken before averaging split bits.
The basis of four soft directions identifies Q with the indicator of
weights one and two. Translation, coordinate permutations, and layer
translations therefore make each marked edge or face uniform for these
counts, without assuming the new matrices themselves have any symmetry.

For b ≤ 1/2, the blue part inside the brackets lies above a line through
the binary value with slope between 2610954240 and 11261706240 in m.
The red term has coefficient 13872660480 and r ≥ max(−1,−m).
This leaves a penalty of at least 2610954240 b⁴ |m−1|. Above 1/2,
discard all blue corrections and use r ≥ −1. The resulting polynomial
is at least 1657576751104, above the binary comparison at b=1/4.

[Regular.lean](Regular.lean) proves the Gram and moment inequalities
and the scalar comparison under the displayed hypotheses. The graphon
reduction, orientation averaging and reflection argument are written,
with the coefficient counts externally checked. The [full numerical
bound](Refined.md) has an independent Lean proof and remains unchanged.
