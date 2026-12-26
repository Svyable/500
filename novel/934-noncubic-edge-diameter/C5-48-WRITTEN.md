# Actual 48-edge C5 exclusion (written Book proof)

**Status:** written mathematics, independently exact scalar and reconstructed-graph controls. Not yet a Lean endpoint. The frozen exact theorem remains 47 ≤ h₄(3) ≤ 49 at #507, af3d16c27dc2496a42bf27fac897fb332d95a470.

Let G be cubic on its active support, with exactly 48 edges and no two edges whose four endpoint distances are all at least 4. Then there are exactly 32 active vertices. Suppose G has girth 5 and fix an actual five-cycle c_i (indices modulo 5). Its five outside neighbors x_i are distinct and disjoint from the cycle: otherwise a triangle or square arises. The cycle has no chord, so every x_i has exactly two remaining child slots. Coordinate rotation is not a graph automorphism.

## 1. Exact deficit ledger (actual root covers)

For each root cycle edge (c_r,c_{r+1}), use the 52 tagged nonbacktracking words of existing certified CycleFiveTokens.lean: five cycle tags, and branch words rooted at (c_i,x_i), with allowed list lengths capped at 3 for i=r,r+1, at 2 for i=r−1,r+2, and 1 for i=r+3. Every actual edge is covered at each root by noFar. Across five roots there are 260 tags covering all 240 root-edge pairs. A set of deleted tags, each having a retained representative in its own root-edge fiber, therefore has cardinality at most 20. Length 1 tags occur at 5 roots, length 2 at 4, length 3 at 2. Counts below are *distinct deleted tags*, with actual retained representatives; no pairwise overcount.

**No x_i–x_j edge.** If present, the two opposite length-1 tags give one deletion per root (5). Both length-2 return tags [x_j,c_j] from i and [x_i,c_i] from j return actual spoke edges already represented by length 0 (8). Both length-3 extensions of each return via the two cycle neighbors return cycle tags (8). Total 21>20. The three lengths are separate, and the retained representatives are either the other length-1 orientation or shorter tags.

**All ten children y_{i,b} of the spokes are distinct.** Since x–x edges are absent and cycle vertices are saturated, each child is outside C∪X. If a child y is shared by x_i,x_j, the two length-2 oriented returns [y,x_j] and [y,x_i] charge 8 deletions against existing length-1 child tags; length-3 extensions through the other two neighbors of the returned spoke charge 8 more against canonical spoke or child tags. Every unordered parent pair gives 16 distinct deletions, indexed by ordered parents and the child. Two distinct pairs, including a triple-shared child, would exceed the budget. Thus at most one child y has exactly two parents; all others are single.

If that double child exists, its third neighbor z is outside C∪X. The two length-2 tags [y,z] (one from each parent) coincide in at least three roots; delete one and retain the other in each such fiber. Total now at least 19. There cannot be any Y–Y edge: if its endpoints are single, their two length-2 tags overlap in at least three roots, charging three new deletions. If the double child participates, at each root at least one of its length-2 tags survives (the two excluded roots are distinct); the singleton endpoint's four tags may be deleted, charging four more. All prior return tags end at X or C, so these additional tags are distinct.

Consequently the nine distinct children would send 8×2+1=17 edges to 32−5−5−9=13 outside vertices. Some outside vertex z has two different child neighbors y,y'. Extend either direction x_i–y–z–y' to a length-3 tag, charged to a length-2 tag from y' to z, and symmetrically. There is a root with cap3 for the first branch and cap≥2 for the target branch (2-root set intersects 4-root set in at least one). If the target is the double child's previously duplicated tag, use its retained representative. These two new tags are distinct from all 19 previous deletions: their terminal edges join Y to outside, not X or C. Contradiction. Hence every child is single, as claimed.

## 2. The twelve outside vertices must be four three-vertex stars

The C+X+Y frame has 20 distinct vertices. Let O be the other 12, k=#Y–Y edges. Its Y-to-O incidences number 20−2k. For an O-inner edge, any route to a cycle vertex of length≤3 is exactly O→Y→X→C. Thus the union of its endpoints' C-labels (spoke indices of their Y-neighbors) must cover all five cycle edges; at least three distinct labels.

Every O vertex has at least one Y-neighbor: otherwise all three neighbors lie in O and each would need at least three Y-neighbors, impossible because of the O-inner adjacency. Classify O by the number 1,2,3 of Y-neighbors, with counts s,d,t. Each single-parent node has two O-neighbors; their label counts must be ≥2, and triple-parent nodes have no O-neighbors. So both are double-parent and 2s≤d. The exact identities s+d+t=12, s+2d+3t=20−2k imply s−t=4+2k; but 2s≤d≤12−s gives s≤4. Therefore s=4,d=8,t=k=0. Every O-inner edge joins a single-parent center to a double-parent leaf, and the four components are three-vertex stars, with Y port capacities center 1, each leaf 2.

Each Y vertex bridges two different stars. Two ports in the same star would create a triangle or square. Also there is no pair of distinct Y vertices sharing the same two ports (square). Every pair of stars has at least one bridge: for inner edges in two stars to have endpoint distance≤3, a path must use such a bridge (a path via two bridges needs≥4). If there is only one bridge between a pair of stars, it must use at least one center; otherwise the two inner edges on their other leaves have endpoint distance≥4.

## 3. Each label gives a matching; only two types of matching multiplicities

Each star sees all five labels exactly once. If label i is absent, neither c_i nor x_i is within three steps of any port of that star: from c_i a ≤3 route to O is c_i→x_i→Y_i→O, and from x_i it is x_i→Y_i→O followed by at most one inner edge within that same star. Consequently the spoke edge c_i x_i would be far from its inner edge. Since it has five total ports, every label occurs exactly once.

Each of the two Y bridges of a given label joins two distinct stars, accounting for each star exactly once: they form a perfect matching. On four labeled stars there are three perfect matchings (write the star index as two binary digits and each matching partner as XOR with 1,2,3). Every star pair is bridged, hence all three matching multiplicities are positive and sum to five. Up to names they are (2,2,1) or (3,1,1). A singleton matching's two edges must each have one endpoint whose center label equals its sole label.

## 4. The forced leaf-pair rule and bad-junction transport

Let a star have center label c. Each of its inner edges must reach all cycle edges within three steps, giving exactly three distinct labels which cover C5. Their complementary two labels must be nonadjacent on C5. The two leaf pairs therefore must each be nonadjacent. On the four labels other than c, the complement of C5 induces a path with a unique perfect matching: the leaf pairs are {c+1,c+3} and {c+2,c+4} modulo 5.

Set i=c+1, j=c−1; these two nonadjacent cycle labels occupy opposite leaves at this star S. Test the spoke edge c_i–x_i against the actual edge Y_j–port_j(S). A ≤3 route from either c_i or x_i to port_j(S) is impossible: the label-i bridge enters the other leaf of S, so an additional two inner steps are needed. A ≤3 route from c_i to Y_j is also impossible because the labels i,j are nonadjacent. The only remaining possible route is x_i→Y_i→shared port→Y_j. Since i and j occupy different leaves of S, the shared port must be at the other endpoint star of Y_j, and there the two labels must be on the same leaf. The forced leaf-pair rule gives its center label c+2 or c−2. Applying the same argument with i,j swapped gives the same condition at the opposite endpoint of the label-i bridge. Write the matching partner for label l as σ_l. Thus
```
center(σ_(c+1)(S)), center(σ_(c−1)(S)) ∈ {c+2,c−2}.
```

## 5. Terminal contradiction (short Book proof)

If matching multiplicities are (2,2,1), rotate the singleton label to 0. Each of its two edges has a center-0 endpoint. Choose A and B with center0 on different singleton edges. They are joined by one double matching M. Neither bad label 1 or4 can use M, because it would reach center0; neither can be the singleton label. So both use the other double matching M', exhausting it; labels2,3 use M. The other stars C,D must have center2 or3, reached from center0 via M'. Matching M also joins C,D. At center2, bad label3 uses M and reaches a center2/3, not 0/4. At center3, bad label2 uses M and reaches center2/3, not 0/1. Contradiction.

If matching multiplicities are (3,1,1), let the two singleton labels be a,b. Their four singleton edges demand all four center slots, exactly two centers of each label. Both singleton matchings join opposite-center classes; the third matching therefore joins same-center classes. At center a, if b is adjacent to a, label b violates the bad-junction rule (reaches center b, adjacent to a). Hence b is nonadjacent to a. Then both bad labels a±1 are neither a nor b, so both use the triple matching and reach the same center a, contradiction.

All arguments use actual graph roots and adjacency; no unproved graph automorphism or presumed equality of arbitrary abstract token covers. The tiny scalar checker exhausts all matching assignments and center labels, and the separate graph checker reconstructs all port cases with exact endpoint distances. These controls corroborate the written argument; they are not kernel replay of graph transport.
