# How many Goldberg sites must move?

Lean 4.36.0 verifies `ProofAtlas500.Heilbronn.nine_fixed` in PairProof.lean.
Run `bash pairs.sh` here. The statement uses integer numerators and any
positive common denominator d in the 6 by 9 rectangle. If nine original
points remain and two distinct rational replacements preserve minimum
area 1/27 in the unit square, they are exactly the missing pair, in either
order. All 55 deletions are covered. No literature priority claim.

For each deletion, intersect the square with the disjunction of the two
closed half-planes imposed by each retained pair. The generated case files
prove containment of one replacement by splitting selected signs and using
integer linear arithmetic. In 51 cases only the two original sites survive.
The other four cases have these additional possibilities in rectangle units.

* Deleting (0,2) and (2,4) allows y=x+2 for 0≤x≤1/2. With the retained
  (4,4), the joint determinant has magnitude twice the horizontal separation,
  which must therefore be at least 2. Reflection covers the right-hand case.
* Deleting (3,7) and either (1,9) or (5,9) allows x=3 and 43/5≤y≤9.
  Two vertical candidates fail against (2,0). A segment candidate and the
  deleted top point fail against the other top point.

The real extension is written only. Each fixed choice of the signs
for one replacement gives a compact rational polytope. Its rational points
are dense by convex combination of rational vertices. The indicated finite
unions of points and segments are closed, so containment holds for real
coordinates too. The joint determinant arguments above apply unchanged.

## Computational extension for strict improvements

Run `python3 anchors.py`. Of 462 six-site subsets, only three have all
fixed triangles strictly above threshold. Clip the rectangle by every fixed
pair's two possible closed inequalities. Discard a sign only if strict
feasibility fails even at its maximizing vertex. Enumerate multisets of
five remaining polygons, allowing repetitions. A determinant on three
polygons is affine separately in each point, so its absolute maximum occurs
at a vertex triple. Every pair or triple of selected polygons must therefore
pass the vertex test with appropriate fixed sites. Recursively bisect a
surviving polygon and retest every triangle affected by the split.
Floating-point comparisons only choose the cut. Integer homogeneous
coordinates decide all exclusions. Both children cover the parent.

The last pruning rule invokes Rigidity.lean's unit_square_rigidity whenever
all eleven disjoint Goldberg neighborhoods have a whole candidate polygon
or fixed point inside them. This gives a bijection since there are eleven
points. The neighborhood widths in rectangle units are 1/20 and 1/10
on either side. The replay returns 6 3 2392 2392. A work limit raises an
exception. This is a computational exclusion, outside the Lean theorem.
The five-site run exceeded the limit.

## Unrestricted search

`OPENBLAS_NUM_THREADS=1 python3 hunt.py` uses NumPy and SciPy SLSQP.
Each of 4,000 starts fixes its own triangle signs. Coordinates are free in
the square. After rounding to denominator 54,000,000 the best minimum
absolute determinant numerator was 216,000,000,000,000, giving area 1/27.
The search is heuristic. Neither the global optimum nor uniqueness among
all eleven-point configurations follows.
