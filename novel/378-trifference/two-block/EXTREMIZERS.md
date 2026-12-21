# Census of the ternary trifference equality case

A labeled code is a **set** of triples in [m] × [n] × {0,1,2};
alphabet symbols are fixed, and different enumerations of the words
are not counted again. Within m,n≥2, the number of such codes of size
m+n is zero unless m=n=3h, and is exactly **(m!)²** when m=n=3h.

This counts the codes at the m+n ceiling. It does not count the
m+n−1 optimizers in the nonsaturating cases.

## What equality looks like

Interpret the words as colored edges of a bipartite multigraph.
The equality argument in Ternary.lean (no_leaves, local_cap, mates)
gives degree exactly two at every used symbol. At size m+n no symbol
can be unused, since the degree sum would then be smaller than 2(m+n).

There are no parallel pairs. If two parallel words occur, every
other word must have the remaining third color: the first two
coordinates cannot separate a triple containing that pair. The two
vertices of the pair are already saturated, so any other word has
a mate outside the pair. Those two words must have different colors
by the same local separation argument as in Ternary.lean (different
on the core), a contradiction.

For a simple bipartite graph, a triple of edges fails separation in
the first two coordinates exactly when its edges use at most two
vertices on either side: it is then three distinct edges of a 2×2
rectangle, forming a path of length three. Consequently the exact
equality cases are disjoint even cycles with every three successive
edges rainbow. The third-coordinate color sequence repeats with
period three, and the bipartition forces every cycle length to
be a multiple of six. Conversely all these colored cycle unions work.

## Count without enumerating cycles

Label each vertex by the color missing from its two incident edges.
The endpoints of an edge have different labels: the other edge at
each endpoint and their common edge form a rainbow path. Therefore
each vertex missing i has exactly one neighbor missing each of the
two other colors. For the left group A_i and right group B_j, i≠j,
the edges between them are a perfect matching. All six group sizes
are equal by these matchings, so each has size h.

Conversely choose two ordered partitions into three groups of size h.
For every ordered pair (i,j), i≠j, choose any perfect matching from
A_i to B_j. Color every edge by the unique color outside {i,j}.
Every vertex has the intended missing color and two edges. The simple
graph is a cycle union, and along any three-edge path the outer edges
have different colors: for the center edge joining missing labels
i and j with edge color k, the outer edge colors are j and i.
So all such choices give codes, and the chosen partitions and
bijections can be read back uniquely from each code.

There are m!/(h!)³ partitions on each side and h! choices for each of
six matchings. The product is exactly (m!)². Up to alphabet
renaming, the equality cases are also classified: their component
lengths are {6j}, with the j forming a partition of h. Each alternating
cycle can be rotated by an even amount or reversed via a
bipartition-preserving symmetry, removing all six choices of color
phase and orientation without changing the global color labels.

## Verification scope

CycleCore.lean independently verifies the simple-graph/rainbow-path
equivalence, recurrence of a rainbow color window, and the resulting
cycle-length divisibility. Lean 4.36.0 warning-fatal build and
leanchecker passed with standard axioms only. The assembly of the
cycle decomposition from Ternary.lean and the factorial census are
written proofs. For m=n=3, an independent exhaustive search of all
six-word subsets (with violating triples pruned) returns exactly 36.
