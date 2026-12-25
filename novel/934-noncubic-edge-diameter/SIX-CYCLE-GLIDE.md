# Simultaneous six-cycle tube obstruction for 51 edges (written full girth-six route)

**Scope.** Existing held #502 at c8f1f6b proves the unrestricted h₄(3)≤52 in Lean. It also certifies the sharp noncubic ceiling 46 and the existence of a 46-edge obstruction (subdivision of GQ(2,2), credited to Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, arXiv:2103.11898v2). By the cubic-on-support reduction and handshaking, any obstruction with >46 edges has edge count divisible by three. Thus 48 and 51 are the only possible counts left. This file proves the **written** 51-edge girth-six exclusion; the exact Lean scope is the final typed graph contradiction in SixCycleTube.lean, conditional on the geometric adapter below. Neither an unconditional h₄(3)≤49 Lean theorem nor a 48-edge witness is claimed.

## 1. Adjacent-root global budget

Assume G has 34 active vertices, is cubic on its active support, has girth at least six and no far edge pair. Active vertices lie in one component (otherwise edges in different components are far). For adjacent vertices u,v root the distance layers at the set {u,v}. Degrees and girth force L0,L1,L2 sizes 2,4,8 with every nonroot early vertex having a unique parent. In particular an edge within L1 or a second parent at distance ≤2 gives a cycle of length at most five, using the root edge when necessary.

Let a count edges internal to L2; let b,c count vertices of L3 with respectively two and three parents in L2; let z count L3-internal edges. Let f count vertices outside L0 through L3. Outside vertices form an independent set, since any outside edge is far from the root. Each outside vertex therefore has three neighbors in L3 (no edge can jump two distance layers).

The 8 L2 vertices each have two degree slots after their parent; each L2-internal edge uses two. Thus the L2–L3 incidence count is 16−2a. Counting L3 vertices gives |L3|=16−2a−b−2c, and f=34−30+2a+b+2c. Counting degrees at L3 gives

    3|L3|=(16−2a)+2z+3f,
    z=61−3·34/2−5a−3b−6c.

The key is to count all outside vertices, not one root edge's duplication ledger alone. Call a singleton-parent w in L3 ordinary if its parent in L2 has no L2-internal edge and w has no L3-internal neighbor. Put w on the u side according to its unique parent. It has distance ≥4 to v (a second distance-three path from the opposite root side would require another parent) and to both nonroot neighbors v₁,v₂ of v. To see the latter, any path of length ≤3 from w to an opposite L1 vertex must either go through its L2 parent then cross an internal L2 edge, go first across an internal L3 edge then through L2, or use an internal L1 edge. These are excluded by ordinariness or girth; going through outside vertices, its own root, or the root edge cannot meet the length budget.

If w is adjacent to an outside y whose L3 neighbors all have single parents, test the edge wy against vv₁ and vv₂. By no-far and the preceding distances, y must be within three of both v₁ and v₂. Those paths must have form y–L3–L2–L1. Thus the other two neighbors of y have parents in the two opposite branches (distinct because their parents are single). Two ordinary neighbors of y are impossible: on the same side they fail the other's opposite demand; on opposite sides the third neighbor would have to be on both sides. Hence each all-single-parent outside vertex uses at least two exceptional singleton incidences.

At most b outside vertices touch a multi-parent vertex (a double-parent has one remaining slot, triple none). Exceptional singleton incidences charge at most 4a+2z: the 2a L2 endpoints have at most one L3 child each and such a child has ≤2 outside slots; each of the ≤2z internal L3 endpoints has at most one outside slot if singleton. Therefore 2(f−b)≤4a+2z, so z≥4+2c. Combine:

    5a+3b+8c≤6.

For any root edge on a 6-cycle, a≥1 (the alternative length-five arc has its central edge in L2); the girth≥6 guarantees these endpoints really are L2. Thus a=1,b=c=0,z=5,f=6 **at all six root edges**. No two 6-cycles share an edge; in a cubic graph they consequently share no vertex. No 7-cycle shares an edge with the 6-cycle: its alternative length-six arc has a central L3 vertex with two L2 parents (a shorter route makes a cycle≤5), forcing b≥1.

## 2. From the cycle to the tube

Write C_i, i mod6, for the cycle vertices, X_i for the single off-cycle neighbor, and Y_i^0,Y_i^1 for its other neighbors. The X_i lie outside C and are distinct (a chord or shared neighbor gives length≤5). No two X_i adjacent: the arc length d≤3 gives cycle d+3≤6; at length six it shares a cycle edge, already forbidden. No Y is C or X. The twelve Y are distinct: a shared grandchild gives a cycle d+4≤7, either violating girth or sharing a C edge in length six/seven. Within its branch the Y pair is distinct by simple degree-three. Edges between Y in the same branch give triangles; between different branches at cyclic distance one/two they make 6/7-cycles sharing a C edge. Hence all Y–Y edges join opposite branches i and i+3.

Let Z be the ten vertices outside this 24-vertex tube. Z cannot touch C or X (their degrees are full). A Z vertex cannot have both Y of one branch (4-cycle through X), nor Y in adjacent branches (7-cycle sharing a C edge). Let its branch labels be its Y-neighbor branches, hence distinct and pairwise nonadjacent in C6. In particular a triple of labels must be one of the two alternating triples.

For each branch i, let e_i count Y–Y edge incidences and p_i count Y vertices incident with such edges. There are 4−e_i adjacent Z vertices, all distinct by the no-repeated-label property. Also e_i=e_{i+3}. For root edge C_j C_{j+1}, a Z vertex is within distance three of a root endpoint iff it touches branch j or j+1. Those label sets are disjoint. A Y vertex in any of branches j−1,j,j+1,j+2 is within distance three; a Y in either opposite branch j+3,j+4 is within three iff it touches a Y–Y edge. These are exact: a path of length≤3 from C can only go along C for one step then X,Y, or directly down X,Y and use a final Y–Y or Y–Z step. All C and X are within three of the root edge. Thus outside count f=6 gives

    6=(4−p_{j+3}−p_{j+4})+(10−(8−e_j−e_{j+1})),
    e_j+e_{j+1}=p_{j+3}+p_{j+4}.

Sum over all six roots. Since p_i≤e_i, equality forces p_i=e_i everywhere: Y–Y edges form a matching. Write e for their number. Then 2e Y vertices are matched; every matched Y has one remaining Z edge, every unmatched Y has two.

## 3. Label incidence and e=0

A Z–Z edge must meet every cycle-root radius-three vertex ball at one endpoint. Consequently the union of its branch labels is a vertex cover of C6, of size at least three; if exactly three, the labels are an alternating triple. A Z with zero labels cannot have a Z neighbor (the latter has ≤2 labels), yet has degree three, impossible. Let A,B,D count Z vertices with 1,2,3 labels respectively. Then their Z-induced degrees are 2,1,0. A one-label Z cannot meet another one-label vertex; each adjacent Z has two labels complementary in an alternating triple. Thus the Z-induced components are P3 with one-label center and two-label leaves, K2 of two-label vertices, and isolated triples.

An unmatched Y in branch i is outside the radius-three vertex ball for the two root edges C_{i+2}C_{i+3} and C_{i+3}C_{i+4}. Its Z neighbors must therefore carry branch i+3 or both i+2 and i+4. In particular one-label Z and two-label Z having same-parity labels can use only matched Y. A P3 component thus consumes five matched Y–Z edges (one at its middle, two at each same-parity leaf), all distinct across components. Hence 5A≤2e. Counting Z labels gives A+2B+3D=24−2e and A+B+D=10; equivalently D=4−2e+A. Therefore 2e−4≤A≤2e/5, so e≤2 and A=0. Thus B=6+2e,D=4−2e; all Z-internal edges form a matching on two-label vertices.

Suppose e>0, and pick a matched opposite Y edge a–b. Let a′,b′ denote the other Y in their respective branches. A Z with those two opposite labels must touch a′ and b′: touching both a,b gives a triangle; touching a and b′ gives a 5-cycle through b and its X (and similarly a′,b). If both branches have two matched Y, this argument for both matching edges excludes any such Z. Otherwise at most one such Z can exist, because two adjacent to a′,b′ make a 4-cycle.

But every selected opposite branch pair has at least two two-label Z with exactly those opposite labels.
- e=1: matched Y occur in just the two opposite branches, so no same-parity two-label vertex can exist. D=2, and branch degrees 4−e_i are equal in opposite branches. Since opposite-label vertices contribute equally to them, the alternating triples must occur once in each parity. Each selected branch then has 3−1=2 opposite-label Z.
- e=2, both edges in one opposite pair: D=0, same-parity labels again impossible, each selected branch has 2 opposite-label Z.
- e=2, two opposite pairs each with one edge: D=0, selected branch has 3 Z neighbors. A same-parity two-label Z uses a matched Y, of which the branch has just one, so at least two must be opposite-labelled.

Contradiction in all cases, so e=0. Then B=6,D=4. No same-parity two-label Z exists. Opposite branch degree equality forces two triple nodes of each parity and exactly two opposite-pair Z of each of the three types A={0,3},B={1,4},C={2,5}. These six two-label Z form a perfect matching. Each match edge must connect distinct types (its union labels is a vertex cover). Counting degree at the types gives exactly one AB, one AC, one BC edge.

## 4. Final graph obstruction (typed Lean consumer)

Call branch i a block if its two opposite-pair Z nodes use the same Y of branch i. By degree three this Y uses both Z slots after X, so both alternating triples of its parity must attach to the other Y. Two blocks of the same parity would then make a 4-cycle through the same two triple nodes and the two other Y vertices. At most two blocks total.

On the other hand, test match edges AB and AC against one another. By no-far there is an endpoint path of length≤3. From either matching edge, every external neighbor of an endpoint is a Y; these Y form an independent set since e=0. As the roots are disjoint, a path of length≤3 must connect through a common Y between an endpoint of the first root and an endpoint of the second root, possibly preceded or followed by the other endpoint along its own root. To verify: length one cannot exit one root into the other; length two uses the common Y; length three either uses one internal root edge and a common Y, or two consecutive Y, which are impossible. A common Y can touch only pair nodes of its own opposite-pair type. The only shared type of AB and AC is A. Therefore the two A nodes share a Y in one of their branches, forcing an A block. AB vs BC forces B block; AC vs BC forces C block. Three distinct blocks contradict the parity cap two.

This completes the written 51-edge girth-six exclusion by simultaneous rotations (coordinate relabeling, not graph automorphisms). SixCycleTube.lean formalizes the final actual SimpleGraph contradiction with the exact endpoint-distance predicate, root-neighbor classes, degree≤3, and four-cycle exclusion explicit. It is conditional on the typed FinalTube adapter; Sections 1–3 remain handwritten, not kernel-certified by that declaration.

## 5. Reconcile all written regimes

Certified #502 excludes m>51, excludes every no-far m>46 noncubic, and gives shorter-cycle cover bounds 40 (3-cycle) and 48 (4-cycle). Thus a 51-edge obstruction has girth≥5.

Other handwritten routes (separate proof packets, not certified in #502):
* Girth 5: unfold the cycle and five attached binary trees, truncate at each of its five roots. Each root has 52 abstract edge tokens covering 51 actual edges; only one duplicate per root. Depth≤2 abstract vertices (20 total) inject, all 20 depth-three vertices avoid them, and depth-three collisions only between nonadjacent branches (fiber size≤2). At least six double fibers are forced on 34 vertices. Each costs one distinct duplicated terminal token at two roots, for ≥12 duplicates across roots, versus exactly five. Remaining gate: simultaneous tree-lift and distinct duplicate accounting in actual graph.
* Girth ≥7: unique geodesic layers up to L3, no L5 by three-label degree test, s+d+t=12, s+2d+3t=24−2e(v), d=2s+2x(v), where e counts 7-cycles at v and x shared-label fourth-layer edges. Solve s=3+(e−x)/2,d=6+e+x,t=3−(3e+x)/2 so e≤2 everywhere. Global X=7C7−4H for theta configurations (two 7-cycles sharing length-three path), and sum(d+3t)=8C8−2H because exactly the theta shortcut removes two opposite 8-cycle root incidences. Hence 510=28C7+8C8−4H, impossible mod4. Remaining gate: prove both theta-shortcut bijections and metric layer identities, not a free scalar assumption.
* Girth 6: Sections 1–4 here. The typed final wiring theorem is the new source slice; prior geometric transport is handwritten.

Together these written arguments would exclude 51, leaving at most 48 edges in any obstruction and hence h₄(3)≤49 (because 49/50 are already excluded by cubic divisibility). The 48-edge witness is NOT known here; certified lower bound remains 47. An exact value requires the 48 case. No new unconditional Lean numeric endpoint, historical priority claim or registry registration is claimed.

## 6. Controls

The six-root-only mutant from the earlier search is included exactly: all six C6 root edges see every actual edge within line distance four, but the graph has 158 globally far pairs. Four roots have a=1,b=1,z=2,f=7, violating the global ordinary-neighbor budget. It shows why the global hypothesis cannot be replaced with six independent root covers.

Independent canonical quotient checked as follows. Dihedral relabeling of the chosen C6 induces all permutations of its opposite-pair labels. With e≤2 it suffices to use opposite matching sizes (0,0,0),(1,0,0),(2,0,0),(1,1,0); label each matched Y canonically, and for an unmatched branch freely exchange the two Y names to assign the least Z label to Y0. Enumerate all label multiplicities consistent with degree and parity, all assignments to Y slots, match the two-label Z using the cycle-cover constraint, and test girth and genuine endpoint BFS. This is finite canonical coverage under Sections 1–3, not a census of arbitrary cubic graphs. The algebraic block proof makes exhaustive enumeration unnecessary for the theorem.

Counts (independent arithmetic reproduction required): profile/assignment/matching/girth≥6/no-far
- (0,0,0): 1 / 729 / 5,832 / 416 / 0.
- (1,0,0): 1 / 729 / 26,244 / 0 / 0.
- (2,0,0): 1 / 324 / 62,208 / 0 / 0.
- (1,1,0): 4 / 738 / 158,544 / 0 / 0.

Credit: prior Svyable #502 cone/fiber and actual-metric foundations; classical subcubic problem and GQ construction from Cambie et al. No priority claim until external audit.
