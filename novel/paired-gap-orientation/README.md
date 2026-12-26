# Joint signed-gap orientation feasibility

Actual finite integer-pair graphs, building on #558 MarginalShadow. Use canonical strictly increasing non-loop support; any single zero-gap loop is fixed and can be accounted for separately.

Write x_e=1 for low→high and 0 for high→low. For every vertex, the finite out-degree and in-degree are exactly the corresponding incidence sums of x_e or 1−x_e. Two different unordered edges give equal signed differences exactly when they have the same positive gap and the same orientation. Hence each paired gap demands x_e+x_f=1; three edges with one positive gap are automatically impossible. `binary_feasible_iff` proves the equivalence between an actual oriented Finset edge graph with both specified marginal histograms and injective difference projection, and the rational incidence equations with x_e∈{0,1} plus all paired constraints. No global hardness or total-unimodularity assertion.

## Exact parity obstruction

Triangle vertices 0,1,2 with edges 01,12,02; outdegree=indegree=1 at each vertex. The two directed cycles meet the degree demand, and each edge can have either sign under a degree-feasible orientation. Equal-gap matching alone works (one unit-gap edge up, the other down). Absolute gap capacity≤2. Even the joint relaxed rational constraints all hold at x_e=1/2. But the degree equation at vertex1 gives 1−x01+x12=1, while gap1 gives x01+x12=1. Thus 2x01=1, impossible binary. Lean certifies the parity identity and actual graph infeasibility. It also verifies that #558's two concrete shadow graphs share the same canonical support and each is a true orientation of it.

Independent exhaustive exact checks over all canonical lattice supports on [0,N) with positive gap multiplicity≤2 (and at most eight edges for N=5) gave:
| N | degree profiles | joint failures | failures with both signs individually available on every edge |
|---|---:|---:|---:|
|2|3|0|0|
|3|26|5|1|
|4|463|195|7|
|5|14011|8410|124|

The robust minimum found is the three-edge triangle. Separately, the elementary written reason no nonempty loopless simple support with ≤2 edges could be robust is a degree-one endpoint fixing its incident sign. The minimum beyond the stated scan is not a separate Lean declaration.

This is a primal binary-relaxation obstruction, not a falsification of owner #103's actual square criterion or any published exponent bound. Mathlib's native Digraph.Orientation only provides orientation-forgetting maps; this exact integer signed-gap coupling is the additional ingredient. Classical incidence equations and parity reasoning, no novelty claim. Lean 4.36.0 / pinned Mathlib; reuse immutable MIT donor and the previously certified #550/#551/#558 source modules.
