# Erdős #934: subcubic edge diameter four

The FC problem uses all cross-endpoint distances at least t; failure at t=4 means line-graph diameter at most four. We prove a sharp restricted result: in any graph of maximum degree at most three, if it has a nonisolated vertex of degree at most two and no far edges at t=4, then there are at most 46 edges. This is sharp: subdivide one edge of the generalized quadrangle GQ(2,2), whose duad–syntheme incidence graph is cubic on 30 vertices with 45 edges, as discussed in Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, [arXiv:2103.11898v2 §2](https://arxiv.org/html/2103.11898v2).

The proof grows nonbacktracking cones from a root edge. Each first-side child count is at most two, and at the deficient endpoint at most one. The resulting radius-four edge set has at most 31+16−1=46 edges. The reverse cone-to-metric implication ensures the witness checks genuine endpoint distance, not a surrogate.

For arbitrary subcubic graphs the same argument gives 61 edges; a graph with >46 edges and no far pair is cubic on its nonisolated vertices, hence has a multiple of three edges. The initial cubic possibilities are 48,51,54,57,60. The certified `CubicPrune.lean` excludes 60 via the exact multiplicity-sensitive token argument; the stronger verified fiber argument below also excludes 57. No full resolution of h_4(3), new historical priority claim, Palomar registration or upstream opening is claimed here. Existing exact h_3(3) and h_3(4) results are distinct.

## Cubic token obstruction

A cubic-on-support graph gives exactly 61 tokens at any root edge: the root itself, 30 nonempty nonbacktracking words from either endpoint avoiding the root as their first step. Distinct tokens may have the same terminal edge. If a 60-edge graph had no far pair, every root ball would contain all 60 edges, so its token map would have at most one excess point. Erasing one duplicate gives the finite-map lemma that any other equal pair must be the same unordered pair.

At a vertex of degree three, each first-neighbor class contains 15 words (tails of length at most three after the first edge). If two words in a class share a tip, they yield two distinct collision pairs at that class's root. If their last edges agree, append the same nonbacktracking step to both and get a second pair. If their last edges differ, append the reverse last edge of each to the other; the two collisions have different terminal values. Thus the 15 tips in each class are distinct. If two different classes share a tip, the own-side word, possibly with one appended reverse last edge, collides with the unchanged opposite-side word. Distinct shared tips give distinct collision pairs because the unchanged opposite-side token identifies its tip. Hence any two tip sets intersect in at most one vertex. Their union has at least 42 vertices, but handshaking in a 60-edge cubic-on-support graph gives only 40 active vertices. Contradiction.

## Stronger fiber deletion (independent replay complete)

At a root corresponding to first-neighbor class i, let X_i be its tip set and s_i=15−|X_i|. Choose a shortest representative tail for each tip. There are 2s_i distinct left tokens that are one-step extensions of noncanonical tails. Delete all of them. For a deleted p followed by c, let q be the canonical tail ending at the tip of p. If c is not q's penultimate vertex, q followed by c is a valid extension, has the same terminal edge, and is not marked because its parent is canonical. Otherwise the q token itself has that terminal edge and has strictly smaller length than the deleted token; induction on length resolves any marked replacement. Hence the deletion preserves the entire terminal-edge image.

Also delete every opposite-side token ending at a tip in X_i: its terminal edge is realized by a left-side word, possibly by appending one reverse last step. The preceding deletion already preserves all left-side edges. These removals are disjoint from the left removals. In particular, for the other classes j,k their number is at least |X_i ∩ X_j| + |X_i ∩ X_k|, since each overlap acquires at least one word. Thus for m edges and root deficiency D=61−m,
  
  D ≥ 2s_i + |X_i ∩ X_j| + |X_i ∩ X_k|.

Sum over three first-neighbor classes and use inclusion-exclusion:

  3(61−m) ≥ 2(45−|X_1∪X_2∪X_3|) ≥ 90−4m/3.

This yields m≤55.8, so cubic edge count is at most 54, and together with the noncubic result gives h_4(3)≤55. The stronger endpoint is implemented in `FiberPrune.lean` as `root_fiber_deficit`, `edge_card_four_le_54`, and the exact endpoint-distance conclusion `far_edges_of_55`. All declarations passed the warning-fatal and independent replay gate at [3817269](https://github.com/Svyable/500/tree/3817269fba5a6baad2bb89912000d410fdea5f52), [exact-head run 51754681182](https://github.com/Svyable/500/actions/runs/51754681182), with eight standard-only audits. A deterministic independent test checked exact left-removal cardinality, preservation of the terminal image after both deletions, and the inequality on 24,840 oriented roots of random simple cubic graphs of orders 6 through 40, with zero failures. The finite checks are controls, not the proof.

The first certified pin is [32b212d](https://github.com/Svyable/500/tree/32b212ded3c912c5932366f344eb095e37772b0e), with [exact-head CI run 51750576874](https://github.com/Svyable/500/actions/runs/51750576874), warning-fatal source checks, independent kernel replay and five standard-only audits. That immutable pin proves the sharp noncubic class and unconditional upper threshold 58. The stronger threshold 55 is certified at 3817269. The cases 48, 51 and 54 remain as the potential cubic frontier under the sharper bound; no full exact h₄(3) claim.

## Fourth-layer seam: actual 52-edge short-cycle class

The new source adds an actual graph consumer `far_edges_of_52_short_cycle`: in any finite subcubic graph containing a cycle of length 3–5, 52 edges suffice to force a far pair. This follows by expanding both cones along the cycle and grouping each attached branch once. The radius-four cover bounds for cycle lengths 3,4,5 are respectively 40,48,52. The proof is valid even when off-cycle branches overlap, since it is only an upper bound. Above 46 edges with no far pair, the graph is cubic on its active support and has a multiple of three edges. Thus 52 edges with a short cycle or more cannot be an obstruction.

For a possible 54-edge cubic obstruction, handshaking gives 36 active vertices. The short-cycle exclusion forces every actual cycle to have length at least six. No first-neighbor word of length at most four returns to its root. The existing fiber inequality gives (D+P\le10), where (D) is the total of the three tip-set deficits and (P) the sum of their three pairwise intersection sizes. Exact inclusion-exclusion gives union cardinal at least 35 plus the triple intersection cardinal. The union lies among the 35 active vertices other than the root. Hence its union is exactly that set, and its triple intersection is empty. In particular, all active vertex distances are at most four. This is proved by `root_tip_cover_of_54` and `active_edist_four_of_54` in the actual graph vocabulary.

The metric transport is `layer_four_label_iff`: for any vertex at distance four from the root a, membership in the branch tip set of neighbor b is equivalent to distance at most three from b. The proof is a finite nonbacktracking-word/path bridge. It follows from the original far-edge hypothesis, not an extra label assumption, that every edge internal to the fourth layer has all three first-neighbor labels in the union of its two endpoint label sets (`layer_four_edge_cover`).

### Unrestricted threshold 52 (kernel-checked on isolated exact checkpoint)

The following argument is now **a fully kernel-checked unconditional threshold 52**, implemented on actual graph distances and geodesic labels in LayerPrune.lean. Exact checkpoint [7647ea5](https://github.com/Svyable/500/tree/7647ea5e477f0752a478fb83b1168b24348019ab), [run 51766934068](https://github.com/Svyable/500/actions/runs/51766934068), passed direct warning-fatal checks, fresh independent LayerPrune replay, and five endpoint axiom audits, all exactly the standard three axioms. The source is copied byte-identically from that checkpoint, whose historical noncertifying header predates the successful replay. The existing held branch includes intermediate verified [0dc78c18](https://github.com/Svyable/500/tree/0dc78c18b52f5313c3f45366511286a7d0b1be81) (25 audited declarations; [run 51763035428](https://github.com/Svyable/500/actions/runs/51763035428)). The combined exact-head gate is required separately.

At any active root, girth at least six gives levels 0,1,2 of sizes 1,3,6. There are no internal edges in level 2, and twelve length-three tree paths all end at level 3. Two paths from the same first branch cannot share a level-3 endpoint (they would produce a cycle of length at most four). Every level-3 vertex has one or two first-branch labels, since the certified global tip intersection is empty. Let c count vertices with two geodesic labels at level 3, e count internal level-3 edges, b count level-3-to-level-4 edges, and t count those edges from double-labeled level-3 vertices. Then
```
|L3| = 12-c
|L4| = 14+c
b = 24-3c-2e
t ≤ c
```
A double-labeled level-3 vertex already has two distinct parents, hence at most one outgoing edge.

Let s,d count single- and double-geodesic-labeled vertices at level 4. Their labels are exactly the union of the labels of their level-3 parents. Therefore the nonnegative excess E of incoming label incidences over distinct labels satisfies
```
E = b+t-(s+2d)
s = 4+5c+2e-t+E
d = 10-4c-2e+t-E
```
A singleton level-4 vertex has only singleton-labeled parents, so its aggregate internal degree is at least 2s−E. A double-labeled level-4 vertex has at least two parents unless it has a double-labeled parent; thus aggregate internal degree of double vertices is at most d+t. The proved metric edge-cover interface forbids an internal edge joining two singleton vertices. Consequently
```
2s-E ≤ d+t
14c+6e-4t+2E ≤ 2
10c+6e+2E ≤ 2
```
This forces c=e=0 at every root. Any 6-cycle gives a double-labeled level-3 vertex at an antipode and any 7-cycle gives an internal level-3 edge (shorter paths would make a shorter cycle). Thus girth is at least eight. Now no two length-four geodesics from the same first branch have a common tip, because their tails have total length at most six. Hence E=0, s=4, d=10. Every internal level-4 edge has disjoint labels: a shared label gives two three-step tails from the same first neighbor, together with the edge, producing a cycle of length at most seven. Combined with the proved metric edge-cover condition, each such edge joins a singleton and its complementary double. Their internal degree totals are respectively 8 and 10, a contradiction.

The final statements `edge_card_four_le_51` and `far_edges_of_52` are for all finite subcubic graphs, using the above genuine graph adapter, not a free hypothesis about layer counts. The exact metric endpoint gives 47 ≤ h₄(3) ≤ 52. The cubic edge counts 48 and 51 remain open here; no full exact value, first-priority claim, main merge or upstream submission is claimed.
