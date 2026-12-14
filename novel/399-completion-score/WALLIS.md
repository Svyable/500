# The exact degree bound and its limiting coefficient

For each integer m ≥ 1 there is a trifferent code of length 4m with

$$
|C|\ge \sqrt{\pi/2}\,(9/5)^m.
$$

The same construction gives a stronger finite estimate, even for m = 0,

$$
(25^m+4-3\cdot9^m)|C|^2\ge(\pi/2)81^m.
$$

The previous coefficient in [DENSITY.md](DENSITY.md) was 1.2518112125. The new one is approximately 1.2533141373. The exponential base per coordinate remains the fourth root of 9/5. This result does not establish the larger exponential rate in the completion-score candidate.

## Why the cutoff can be removed

[Uniform.lean](Uniform.lean) works over the rationals. Set

$$
f(0)=1,\quad f(n+1)=\frac{2n+2}{2n+3}f(n),\quad b(n)=f(n)-f(n+1).
$$

For a 3-uniform hypergraph with vertex degrees d(x), the proof constructs an independent set of size at least the sum of f(d(x)). This is the degree bound of Caro and Tuza, *Improved lower bounds on k-independence*, J. Graph Theory (1991), specialized to triples. Remove a maximum-degree vertex of degree n+1. The other vertices lose 2(n+1) incidences in total, with multiplicity. The increments b decrease, so the increase in their contributions is at least 2(n+1)b(n), exactly the removed contribution f(n+1). This proves the estimate by induction. No independence assumptions about incident edges are needed.

Every tangent of this discrete convex sequence is a lower bound. Thus average degree at most d gives an independent set of size at least v f(d) on v vertices. On all nine-symbol words, the [ordered count](Exact.lean) and the six orderings of a support give

$$
D_m=(25^m-3\cdot9^m+2)/2,\qquad |C|\ge9^m f(D_m).
$$

The parity and nonnegativity of the numerator are checked in Lean. This argument uses the entire product directly and has no thinning parameter.

## Where the coefficient comes from

[WallisBound.lean](WallisBound.lean) identifies the Wallis product W(d) in Mathlib with (2d+1) f(d)². Mathlib's two bounds for W give

$$
(2d+1) f(d)^2\le \pi/2\le(2d+2) f(d)^2.
$$

The right inequality gives the displayed finite correction. For positive m its denominator is at most 25^m. The left inequality proves a converse, formalized as `wallis_ceiling`. If c ≤ 25^m f(D_m)² for every sufficiently large m, then c ≤ π/2, since

$$
(1-3(9/25)^m)c\le \pi/2
$$

eventually. The square of the normalized unrounded formula therefore approaches π/2. The ceiling concerns only this formula. It gives no upper bound on the true extremal size, or on other deletion strategies. No priority claim is made.

## Lean declarations

- `uniform_delete` and `mean_delete` prove the hypergraph estimates.
- `uniform_product` produces the rational code bound for every block count.
- `wallis_corrected` and `wallis_product` give the two code-size inequalities.
- `wallis_ceiling` takes an eventual comparison with the rational formula as its hypothesis.

Run `bash lean-check.sh` from this directory for the build, axiom checks and kernel replay.
