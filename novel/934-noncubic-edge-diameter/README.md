# Erdős #934: subcubic edge diameter four

The FC problem uses all cross-endpoint distances at least t; failure at t=4 means line-graph diameter at most four. We prove a sharp restricted result: in any graph of maximum degree at most three, if it has a nonisolated vertex of degree at most two and no far edges at t=4, then there are at most 46 edges. This is sharp: subdivide one edge of the generalized quadrangle GQ(2,2), whose duad–syntheme incidence graph is cubic on 30 vertices with 45 edges, as discussed in Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, [arXiv:2103.11898v2 §2](https://arxiv.org/html/2103.11898v2).

The proof grows nonbacktracking cones from a root edge. Each first-side child count is at most two, and at the deficient endpoint at most one. The resulting radius-four edge set has at most 31+16−1=46 edges. The reverse cone-to-metric implication ensures the witness checks genuine endpoint distance, not a surrogate.

For arbitrary subcubic graphs the same argument gives 61 edges; a graph with >46 edges and no far pair is cubic on its nonisolated vertices, hence has a multiple of three edges. The initial cubic possibilities are 48,51,54,57,60. The certified `CubicPrune.lean` excludes 60 via the exact multiplicity-sensitive token argument; the stronger written argument below would also exclude 57. No full resolution of h_4(3), new historical priority claim, Palomar registration or upstream opening is claimed here. Existing exact h_3(3) and h_3(4) results are distinct.

## Cubic token obstruction

A cubic-on-support graph gives exactly 61 tokens at any root edge: the root itself, 30 nonempty nonbacktracking words from either endpoint avoiding the root as their first step. Distinct tokens may have the same terminal edge. If a 60-edge graph had no far pair, every root ball would contain all 60 edges, so its token map would have at most one excess point. Erasing one duplicate gives the finite-map lemma that any other equal pair must be the same unordered pair.

At a vertex of degree three, each first-neighbor class contains 15 words (tails of length at most three after the first edge). If two words in a class share a tip, they yield two distinct collision pairs at that class's root. If their last edges agree, append the same nonbacktracking step to both and get a second pair. If their last edges differ, append the reverse last edge of each to the other; the two collisions have different terminal values. Thus the 15 tips in each class are distinct. If two different classes share a tip, the own-side word, possibly with one appended reverse last edge, collides with the unchanged opposite-side word. Distinct shared tips give distinct collision pairs because the unchanged opposite-side token identifies its tip. Hence any two tip sets intersect in at most one vertex. Their union has at least 42 vertices, but handshaking in a 60-edge cubic-on-support graph gives only 40 active vertices. Contradiction.

## Stronger fiber deletion (Lean build successful; independent replay pending)

At a root corresponding to first-neighbor class i, let X_i be its tip set and s_i=15−|X_i|. Choose a shortest representative tail for each tip. There are 2s_i distinct left tokens that are one-step extensions of noncanonical tails. Delete all of them. For a deleted p followed by c, let q be the canonical tail ending at the tip of p. If c is not q's penultimate vertex, q followed by c is a valid extension, has the same terminal edge, and is not marked because its parent is canonical. Otherwise the q token itself has that terminal edge and has strictly smaller length than the deleted token; induction on length resolves any marked replacement. Hence the deletion preserves the entire terminal-edge image.

Also delete every opposite-side token ending at a tip in X_i: its terminal edge is realized by a left-side word, possibly by appending one reverse last step. The preceding deletion already preserves all left-side edges. These removals are disjoint from the left removals. In particular, for the other classes j,k their number is at least |X_i ∩ X_j| + |X_i ∩ X_k|, since each overlap acquires at least one word. Thus for m edges and root deficiency D=61−m,
  
  D ≥ 2s_i + |X_i ∩ X_j| + |X_i ∩ X_k|.

Sum over three first-neighbor classes and use inclusion-exclusion:

  3(61−m) ≥ 2(45−|X_1∪X_2∪X_3|) ≥ 90−4m/3.

This yields m≤55.8, so cubic edge count is at most 54, and together with the noncubic result gives h_4(3)≤55. The stronger endpoint is implemented in `FiberPrune.lean` as `root_fiber_deficit`, `edge_card_four_le_54`, and the exact endpoint-distance conclusion `far_edges_of_55`. All declarations compiled at c0d6618; the final warning-fatal/replay gate is pending. A deterministic independent test checked exact left-removal cardinality, preservation of the terminal image after both deletions, and the inequality on 24,840 oriented roots of random simple cubic graphs of orders 6 through 40, with zero failures. The finite checks are controls, not the proof.

The first certified pin is [32b212d](https://github.com/Svyable/500/tree/32b212ded3c912c5932366f344eb095e37772b0e), with [exact-head CI run 51750576874](https://github.com/Svyable/500/actions/runs/51750576874), warning-fatal source checks, independent kernel replay and five standard-only audits. That immutable pin proves the sharp noncubic class and unconditional upper threshold 58. The stronger threshold 55 awaits its own exact-head CI. The cases 48, 51 and 54 remain as the potential cubic frontier under the sharper bound; no full exact h₄(3) claim.
