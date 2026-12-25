# Erdős 934: 51-edge obstruction, all girth cases (proof checkpoint)

**Status at staging:** written proof + candidate Lean sources, not yet certified as a whole.
The held predecessor at `1c6caa6603aede39abd931ac6893a1a09fc56bdb`
certifies the actual six-cycle root profile. The earlier `#502` exact
pin `c8f1f6b2dd2bc6cf8df98a467091e9c4e450600e` proves the 47–52 interval.
No numerical improvement is claimed until `Erdos934Subcubic.far_edges_of_49` in `FullEndpoint.lean` passes the warning-fatal source build,
standard-axiom audit, and independent kernel replay at the same head.

## Exact graph and endpoint

The model is the same SimpleGraph/HasFarEdges metric as `EdgeDiameter.lean`:
two edges are far at parameter 4 if all four endpoint distances are at least 4 (equivalently line-graph distance at least 5 for distinct edges).
The existing root-cone and noncubic ceiling show: if a subcubic graph
with at least 49 edges has no far pair, it is cubic on its active support
and has exactly 51 edges, hence 34 active vertices. Isolated ambient
vertices have no effect. The proof below eliminates that obstruction.
It does not construct a 48-edge example and does not settle whether the
lower endpoint 47 or 49 is the eventual sharp answer.

## Four separate cuts, all on the original graph

1. A triangle or quadrilateral gives at most 40 or 48 root-ball edges,
   respectively, by the prior `FiberPrune` cones. Thus 51 forces girth≥5.

2. **Pentagon ownership.** A fixed edge of a five-cycle has a 52-token
   representation of its radius-four line-graph ball, with branch word depths
   3,3,2,1,2. Since the actual ball contains all 51 graph edges, every
   root has at most one unordered collision pair. Distinct short
   branch words (length≤1) cannot meet other short or length-two tips:
   choose a root where both can extend. If their parents coincide,
   the two original tags collide and so do two common extensions.
   If their parents differ, cross-extend by each other's parent,
   producing two distinct edge collisions. A branch tip cannot land
   on the cycle, by the same two-unspent-edge argument. Therefore the
   five cycle vertices plus 15 short tips are distinct and excluded
   from the image of the 20 length-two tags. Their image has ≤14
   vertices. Pick a representative of each image fiber: at least six
   nonrepresentatives remain. Each nonrepresentative p and its
   representative q have different parents (else short-prefix
   injectivity). Choose one of the five roots where p has depth-three
   and q has depth at least two. The length-three extension of p by
   the previous vertex of q has the same edge as q. The single
   unordered collision pair determines p (lengths distinguish the
   two tags), so the nonrepresentatives inject into the five root
   choices. Contradiction. No symmetry of the graph is assumed.

3. **Hexagon tube.** At each oriented cycle edge the existing root
   budget forces exactly one internal layer-2 edge (the opposite
   cycle edge), all 14 layer-3 vertices singly parented, 6 outer
   vertices and 5 internal layer-3 edges. Comparing these six root
   constraints excludes short external detours and gives 6 distinct
   spokes X and 12 distinct children Y. Edges among children join
   only opposite branches and form a matching. Outer Z (10 vertices)
   has branch label sets of size 1,2,3, with no repeated/adjacent
   labels. A Z–Z edge requires its label union to cover every cycle
   edge. An unmatched Y child requires a neighboring outer label
   of cyclic opposite-distance demand. Counting the 24 child slots:
   total label count plus matched Y cardinal M=24.
   If A=one-label centers and S=same-parity two-label centers,
   2A≤S and A+2S≤M. The actual Y matching forces M even, then the
   ten-center and 24-slot budgets give A=0,M≤4.
   Let a_i count matched branch-i children, x_i opposite pairs,
   s_i same-parity pairs and t_p parity triples. Each branch has
   a_i+x_i+s_i+t_p=4, a_{i+3}=a_i, x_{i+3}=x_i; write e=sum a_0..a_2.
   Then t_0+t_1+2e=4. Same-parity pair labels force s_i≤e−a_i.
   If a_i>0, girth excludes attaching an opposite pair to the
   matched child, so x_i≤1. Adding branch-opposite equations gives
   2x_i+s_i+s_{i+3}−2(e−a_i)=4, impossible with a_i>0.
   Thus all a,s vanish, x_i=2, t_0=t_1=2.
   Three pair-types A,B,C of size two form a perfect matching.
   No pair-type can match itself (covers too few cycle edges).
   Every class-pair AB, AC, BC has a matching edge, else all four
   mates of two classes fit in the third of size two. Comparing
   AB and AC forces a common Y child in type A: their only exits
   are their own endpoints or independent Y, and no-far means a
   common child. Similarly obtain B and C blocks. A block saturates
   its child by the spoke and two pair edges. Both parity-triple
   vertices therefore use the opposite child on that branch.
   If two blocks share parity, those two triple vertices share
   two children, creating a four-cycle. Three distinct pair-types
   cannot occupy distinct parities. Contradiction.

4. **Girth at least seven: exact contact parity.** Each active vertex
   has radius at most five. A depth-five vertex would have a depth-four
   predecessor y carrying all three first-step labels, by testing its
   edge against each of the three root edges. Girth seven bijects those
   labels with three depth-three parents. The extra depth-five neighbor
   violates cubic degree. Hence the vertex layer sizes are 1,3,6,12,12.
   For L4, singleton-parent vertices have two internal edges, and each
   neighbor must be a double-parent vertex; a double has only one internal
   edge. Thus 2s≤d. With t triple-parent vertices, s+d+t=12 and
   s−t equals directed internal L3 incidence I. Hence I≤4.
   For each *ordered adjacent root* uv, edge layer2 has no internal edges
   and layer3 has no triple-parent vertices. If b is the number of double
   layer3 vertices, the established root budget gives b≤2, and directed
   inner incidence z=20−6b. Each child has one or two root-side routes.
   Two double layer3 vertices x,y cannot be adjacent: with their distinct
   parents from the v-side q,s, x-y,x-q,y-s are three distinct edges in
   the depth-three shell about u, spending ≥6 directed incidences against
   I≤4. This lets the route-count product charge each extra contact only
   to its unique double end.
   
   Across all 102 ordered roots, let B count double events, S same-side
   route contacts of directed inner edges, O opposite-side contacts,
   J directed double-to-single inner edges. Summing z yields
   2040=6B+S+O−2J. The three exact bijections are:
   - Same-side contact swaps root and directed inner edge; the common
     root-side center is now a double vertex, and its third incident edge
     is uniquely recovered. One orientation bit: S=2B.
   - Opposite-side contact's two unique length-three root routes and
     two distinguished edges are a simple oriented C8. The directed
     root edge fixes its starting index; one bit chooses direction
     of the opposite edge. O=2·(#oriented indexed C8 words).
   - Double-to-single contact's singleton side is uniquely determined.
     Its unique root routes are a shared length-three path plus two
     internally disjoint length-four alternatives. The root edge is
     the first edge of one longer alternative, and the directed inner
     edge is the last edge of the other. One orientation bit:
     J=2·(#oriented theta(3,4,4) path triples).
   
   The root orientation involution makes B even. Every indexed C8
   word has a unique minimum vertex under any auxiliary vertex order,
   and its eight rotations are distinct; the count is divisible by 8.
   The oriented theta path triples admit four distinct descriptions:
   endpoint reversal and long-arm exchange, normalized by endpoint order
   and then by long-arm first interior vertex. Their count is divisible
   by 4. Thus 2040=8B+O−2J has right side divisible by 16 but left
   side 8 modulo 16, contradiction. The rotations and exchanges are
   coordinate changes on tagged witnesses, never graph automorphisms.

## Certified checkpoint: pentagon

The complete actual C5 exclusion is now certified at `46b262216f21d7c185ebf215feb59cda47c3708d`, exact-head [CI 51833642278](https://github.com/Svyable/500/actions/runs/51833642278). The theorem is `Erdos934Subcubic.Cycle5Frame.no_five_cycle_51`; warning-fatal source build, independent fresh leanchecker, six named standard-axiom audits, both Python control runs. Other girth cases retain the candidate scope until their own gates and the combined endpoint succeed.

## Certified checkpoint: girth at least seven

The actual large-girth contradiction is certified at `e4bc5505dc26cd47c5f7feeb8972affdd69ede5c`, focused job 160255804475 of [CI 51836087308](https://github.com/Svyable/500/actions/runs/51836087308). `Erdos934Subcubic.no_girth_seven_51` was warning-fatal source-built, independently replayed across four modules, with 14 named standard-axiom audits. The independent actual McGee and Tutte–Coxeter contact controls both passed, normal and optimized Python. The combined endpoint job at that pin uses the older six-cycle transport and is not a certification of the full numerical bound. The six-cycle source repair and assembly remain the gates.

## Fidelity and controls

The five-cycle Python control independently compares actual BFS root
balls with the tagged representations, tests cross-extension and
cycle-tip collisions, and verifies the long-fiber ownership rule on
random actual cubic graphs with a planted five-cycle. It is not a proof
of the general result. The six-cycle finite controls test the exact
label cases and parity. For the girth-seven ledger, the McGee graph
has B=448,S=896,O=1088,J=192 and directed double-double incidence 224;
the relation S=2B and O=32*C8 holds, but J must be corrected by the
double-double events. This is an important countercontrol for dropping
the no-double-double premise. The Tutte–Coxeter graph has B=S=J=0,
O=2880=32*90. These are arithmetic checks of the correspondence,
not claims about the 51-edge no-far class.
