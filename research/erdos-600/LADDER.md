# The quarter-density book problem

Work in Svyable/500, research/erdos80-grid-stability, on top of #316 at
835fd2593adf245e77433418152cfbf046a4c11f. Grid imports Ladder, then Gap,
Tensor, Count, Clone, Packing and Std on Lean 4.19.0. All counts A are oriented.
LeastLevel 1 4 n r means that r−1 is the minimum book size at density 1/4.
Every edge must belong to at least one triangle.

## Main statements

For all n ≥ 3, write B = ⌈n/6⌉. Then B ≤ f(n) ≤ B+1.
This is sharp even for arbitrarily large n. The statements below are for the
triangle-covered problem. The ordinary book problem allows uncovered edges.

| Residue mod 12 | Book size | Declaration |
| --- | --- | --- |
| 0,1,2,3,7,8,9,10 | B | grid_upper, grid_exact |
| 6 | B+1 | sharp_six |
| 4,5,11 | B or B+1 | grid_upper |

The reference lower bound is the classical book inequality. The equality
argument, weighted construction and distance obstruction are proved here
from the list model. No novelty or priority claim.

## Geometry of the upper bound

The twelve vertices of the template are a 3 by 4 array. Join two cells if
they differ in both coordinates. Each cell sees six cells. Each edge sees
two common cells in the remaining row. Replace a cell by an independent
set and join adjacent sets completely.

For n from 3 to 14 the rows of Grid.base, indexed by n mod 12, give the
starting multiplicities in row-major order. For every additional twelve
vertices add one to every cell. If the current order is m, the increment
in edges is 6m+36, exactly the increment of m²/4. The sum on each pair of
common cells grows by two. A formerly empty endpoint can now become active,
so the finite check bounds the page count even for pairs with an empty
endpoint. Positivity is required for active edges only. At k>0 both common
cells are occupied. These details are in Grid.valid, Grid.score_shift and
Grid.grid. The finite reduction uses kernel evaluation.

The underlying twelve-vertex graph is known as the unique ER(12,6,2) graph.
See [Glorioso, section 3.2](https://etd.auburn.edu/bitstream/handle/10415/6860/Glorioso%20Dissertation.pdf).
The argument does not assume uniqueness of its larger blow-ups.

## What equality forces

For an oriented edge e write c(e) for its number of pages, z(e) for the
number of vertices adjacent to neither endpoint, and T = Σ c(e).
The proof of Lower.retained keeps a term discarded by the ordinary bound.

    3 Σ c(e)(b−c(e)) ≤ (6b−n) T

Indeed the number of agreeing pairs of bits among three adjacency bits
is one or three. Sum this over all vertices and triangles to get
nT ≤ 3Σ c(e)(z(e)+c(e)). The degree second moment gives Σ z(e) ≤ T.

At equality n=6b all edges have c(e)=b because c(e)>0. The degree second
moment forces d=3b everywhere and m=n²/4. Now z(e)=b for every edge.
No vertex can see all three or none of any triangle. Otherwise the agreeing
pair count would be strict. Consequently the six nonconstant patterns each
occur b times around each triangle. Lower.classify states an equivalence
with these local conditions on a loopless symmetric graph. It characterizes
exact equality, without enumerating isomorphism types of minimizers for
orders where the lower bound is strict.

In a neighborhood the degree sum is 3b². By parity b is even. This gives
the obstruction for n=12t+6, and the grid realizes the next integer.

## Why edit stability fails

The original quantified Targets.EditTarget is contradicted by edit_failure.
Take x≥4, u=x² and n=24u. In the older prism construction use top and bottom
sizes a=4u−1+4x and b=4u−1−4x, with connector sizes 4,1,1. These meet
quarter density, with cap a. The optimum is 4u, so the normalized error
tends to zero. Across one matched pair of cells every edge has one page.

If the number of changed oriented edges were less than u², some vertex
in the first cell would have fewer than u changes. The other cell has
at least 2u vertices. At least u edges to that cell survive, each requiring
at least u changes at its other endpoint to raise its book to 4u. This
contradicts the total budget. Thus every exact minimizer differs by at least
u²/2 = n²/1152 unordered edits. The comparison allows any graph on the
same vertices and so includes every relabeling.

## Reproduction

Run bash check.sh. Both Python modes check the weighted examples and the
earlier census. Lean then builds all modules with warnings as errors and
audits dependencies before fresh kernel replay. Run python3 package.py,
unpack EvenDensity.zip and repeat the check. The PR workflow performs
both replays and compares the two archives byte for byte.

## Earlier clone results and targets

1. **Targets.Optimal k u.** pair_growth and heavy_edge imply half_cost.
   An edge has endpoint degree sum D≥4m/n. Cloning each endpoint k times
   adds k(D+k) edges. Two new pages on one edge in a single round would form
   a K4 with that edge. The argument iterates because projection preserves
   K4-freeness. When k>0, exact density preservation at the input density
   requires m=n²/4 and D=n, by subtracting the density target.
   Equality in the degree-square lower bound requires regularity when D is maximal.
   The unrestricted optimum needs control of saturated edges opposite the chosen pair.
2. **Targets.Above p q.** The graph statement above 1/4 remains open; the
   gain mechanism is now classified exactly (Above.lean, stacked on Grid).
   With P=2p and successive integral gains d,e, for P<q either the gains
   strictly clear the two-step target 2(Pn+P), or e=d+1
   (gain_classification). Equality holds exactly in the second case with
   2qd+q=2(Pn+P) (gain_equality); at the quarter q=2P this is e=d+1 with
   qd=Pn tight (gain_quarter_equality). Above the quarter the target is
   missed by at most 2P-q in gain units, i.e. density p/q at order n and
   level r gives level r+2 at n+2 up to a miss of 2(4p-q) in q*A units
   (gain_deficit, above_quarter_deficit; at q=4p-1 the miss is at most 2).
   The deficit is sharp for gains alone: at density s/(4s-1), order 4s-1,
   gains d=2s, e=2s+1 satisfy both degree-step inequalities, the first
   tight, yet miss the target by exactly one (gain_sharp). That falsifies
   any gain-only extension past 1/4, not the graph statement. Conversely
   any graph failure above 1/4 must have e=d+1 with gain sum below target
   (above_quarter_wall): a rewiring gain beyond cloning is the exact wall.
   Small exact equality cases: cost rises by exactly two over two vertices
   at c=1/3 from n=3 and at c=3/8 from n=4 (controls.py).
3. **Targets.Odd p q k.** three_density and offset_density give every offset j≥2
   for 9p≤2q. With P=2p and successive gains d,e,f, if f≤min(d,e) the last
   average forces qf≥P(n+2). Otherwise either both e,f exceed d, or d≥e
   and f exceeds e. The second case forces qe≥P(n+1). These alternatives
   give 2q(d+e+f)≥6Pn+9P. The minimal ladder 16→20→25→30 on orders 8 to 11
   misses the quarter by one edge. It bounds the inference from averages only.
4. **Targets.Pattern p q n len inc.** jump_shadow bounds each later signed
   difference after an initial rise. jump_deficit forces nΔ−2m<n/4 in every
   optimal witness before a rise of at least two. More than three quarters of
   vertices have maximum degree. Test rewiring among those vertices first.
   No periodic realization follows from inequalities alone.
5. **Targets.Vanish p q.** Below 1/4 the normalized limit zero follows from
   Fox–Loh for each fixed positive density. Monotonicity extends that limit
   to sequences tending to zero at feasible orders. grid_upper supersedes quarter_limit at the
   endpoint. The logarithmic lower bound below the endpoint needs a different argument.
6. **Targets.ExactRow n row.** small_exact proves book one at five feasible inputs.
   controls.py independently derives page counts via triangle incidence and
   common neighborhoods on all labelled graphs of orders 1 through 6.
   Cumulative maxima for positive caps through n−2 are [3], [3,6], [6,8,10],
   [6,12,12,15] for orders 3 through 6. The full table uses Python.
   The drop from 2 to 1 at density 1/5 from order 4 to 5 rules out monotonicity.
   Test whether strict drops recur infinitely often at that density.
7. **Targets.EditTarget.** The degree deficit controls jumps. For quarter stability,
   retain the slack in the last displayed lower-bound chain and classify edges
   with intermediate c. The exact-minimizer edit target is refuted above.
8. **Targets.GapPlan r and RatioPlan r, r≥2.** Plan only. Compare a heavy clone
   at order n−1 with a deletion loss at n using the same level r. A useful
   uniform estimate has to leave a growing surplus after deletion. For the
   ratio direction budget the reverse repair relative to A r n + 2.

## Verification and scope

Run bash check.sh in this directory. Both Python modes run before a fresh
warning-as-error compilation, dependency audit and independent kernel replay.
Re-run python3 package.py and the same check inside the resulting archive.
The repository workflow checks out the PR SHA and compares archive bytes.
Stop a lane on an equivalent existing result, record its source and use it as input.
No novelty or priority claim. No external submission.

Background includes Fox and Loh, [On a problem of Erdős and Rothschild on edges in triangles](https://www.math.cmu.edu/~ploh/docs/research/20110821-erdos-rothschild.pdf)
and the classical Edwards and Khadžiivanov–Nikiforov book inequality.
