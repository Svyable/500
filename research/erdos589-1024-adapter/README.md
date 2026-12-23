# Phelps–Rödl for Erdős 1024 and the comparison with 589

Write L(n) for the minimum independence number of a linear triple system
on n vertices, and g(n) for the guaranteed general-position subset size
of n points in the plane with no four collinear.

* `Erdos589Adapter.erdos_1024_lower` proves √(n log n) = O(L(n)).
* `Erdos589Adapter.linear_le_planar` proves L(n) ≤ g(n) for every natural
  n, including zero. Label the points by Fin n and pull their collinear
  triples back along this labeling. The no-four condition implies
  linearity. Map an independent set of size L(n) back to the points.
* `worst_case` and `guaranteed` witness both sides of the finite extremum.
  The empty family is always admissible. A maximizer of the deficit
  n − α(H) realizes L(n), since α(H) ≤ n.

Choose the constants of Duke–Lefmann–Rödl **once on ℕ**, before n is
quantified. Relabel Fin n into ℕ, preserving intersections, degrees and
independent sets. Use d = n in the degree theorem. For n ≥ 1 this gives
√(log n / n) · n = √(n log n) exactly. The older half-degree estimate
in Erdos589Adapter.lean is still available separately.

## Reproduction

Run `lake exe cache get` and `bash verify.sh` in this directory with
Lean v4.36.0. The script fetches four pinned Apache-2.0 sources into
.lake/sources, checks the bridge files with warnings as errors, audits
the named declarations, runs leanchecker and exercises the finite controls.

* [Gonzalo Olivares Velázquez, lean-aportes](https://github.com/GurdjieffTrader/lean-aportes/tree/2da8a33b0fae7b4f896e24e275fbebf557ee4403/LeanAportes/Furedi589)
  supplies linear_indep, colSys_linear and the Füredi lower bound.
  We import Solution with its copy of g, and never import Challenge.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/51d7a0b5e7a2eb5d4bfdccd1d7600adb05382079/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean)
  supplies the actual linearIndependenceNumber definition and its dependencies.

## Upper bound by counting linear packings

`Erdos1024.erdos_1024` proves L(n) = Θ(√(n log n)). Both estimates are
classical. The upper estimate concerns L(n) only. The exact order of
g(n) remains open.

For n positive put x = 1/(3n). For a set A of allowed triples, let Z(A)
sum x raised to the number of edges over all linear subfamilies of A.
The empty family contributes 1. On adding a fresh triple e,

    Z(A ∪ {e}) = Z(A) + x Z(B),

where B deletes the triples meeting e in at least two vertices. There
are at most 3n deletions, by choosing a pair from e and a third vertex.
Each insertion increases Z by at most a factor 1+x. Thus Z(A) ≤
(1+x)^(3n) Z(B) ≤ 3 Z(B). The same identity now gives a lower factor
1+1/(9n) for every insertion.

A fixed k-set is independent exactly when all its triples are absent.
Consequently some linear family has independence number below k whenever

    choose(n,k) < (1+1/(9n))^choose(k,3).

Otherwise the sum of the weights of the avoiding families over all
k-sets would be both at least and strictly below the total weight.
For n ≥ 3 take k = floor(32 √(n log n)) + 1. Use choose(k,3) ≥ k³/48,
log(1+1/(9n)) ≥ 1/(10n), and choose(n,k) ≤ n^k. This yields the
explicit bound in `small_independence` without divisibility restrictions.

The answer and theorem statement in Erdos1024.lean are copied from
the pinned FC problem modulo metadata. The upper argument is independent
of the existing [plby formalization](https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1024.md).
No priority claim.

## Füredi’s sublinear upper bound for Erdős 589

`Erdos589.erdos_589.variants.sublinear` proves g(n) = o(n). This is the
classical Füredi variant. The sharper Balogh–Solymosi exponent and the
exact order are outside this result.

### The projection argument

Take the words of length d over the digits 0 through k−1. Choose a linear
coordinate x that separates the words. For each ordered triple a,b,c of
distinct words, x determines the only possible affine parameter t for
c to lie on the line through a and b. Choose y to detect every nonzero
residual t(b−a)+a−c. Hence a projected triple is collinear only when its
original words are. On a line through two different words, any digit on
which they differ determines the parameter uniquely. There are at most k
points on that line. Combinatorial lines survive by linearity.

Both coordinates can be chosen integral. To keep a functional nonzero
on a list of M nonzero vectors, add one coordinate at a time. Each test
with a nonzero entry rules out one coefficient, so one of 0 through M
works. Previously detected vectors with zero entry stay detected.
For N = k^d words, at most N³ tests suffice per coordinate. The resulting
points lie in the integer square with coordinates from 0 through d k N³.

### The density argument

For k ≥ 2 and ε > 0, `density_configuration` works for every integer

    n ≥ k ^ ack(4 k, k + ceil(k / ε)).

Use d = floor(log base k of n) + 1, so n < N ≤ k n. Restrict the
projected grid to any n words. Every subset of size at least ε n has
density at least ε/k in the whole grid. Density Hales–Jewett supplies
k collinear points. Taking k = 3 proves the sublinear variant.

The density input comes from Gabriel Dahia's Apache-2.0 repositories
[DensityHalesJewett](https://github.com/gdahia/DensityHalesJewett/tree/3c6da9d0aadb653d44410ead321f86ca1e2b5b57)
and [ShelahHalesJewett](https://github.com/gdahia/ShelahHalesJewett/tree/ff6a03d77a4933514d47e7dac3f5a631493508e3).
The build imports DensityHalesJewett.Main directly.

## Why the ternary construction cannot give a power saving

The following results restrict candidate upper-bound constructions for
Erdős 589. They do not improve the known bounds on g itself.

Write α(S) for the largest size of a general-position subset of S.
A collinear triple has height at most H if it can be ordered as x,y,z
with p x + q z = (p+q) y for positive integers p,q with p+q ≤ H.
Triples with irrational gap ratio have infinite height.

* `ternary_barrier` gives α(S) ≥ (3/16)n exp(−4√(log n)) for every
  n-point restriction of a ternary projection satisfying the affine
  reflection property of `project`. All its triples have height two.
* `grid_barrier` allows a growing alphabet. For every η > 0 there is
  δ > 0 such that, for all sufficiently large n, every n-point
  restriction of a faithful projection of a k-letter digit grid,
  k ≤ n^δ, has α(S) ≥ n^(1−η). The dimension is unrestricted.
* `ratio_pressure` applies to arbitrary planar sets. Fix 0 ≤ a < 1
  and ε > 0. For some δ > 0 and all sufficiently large n, if
  α(S) ≤ n^a then S contains a subset T with at least n^(1−ε) points,
  no triples of height ≤ floor(n^δ), and more than n^(3−2a−ε)
  collinear triples. No assumption on four-point lines is needed.

### Counting argument

1. Separate the real coordinates by a linear functional. To compress n
   distinct real labels, choose a scale by summing one term per ordered
   pair of different labels. Each term is an independent digit modulo
   4n divided by the corresponding difference. For a fixed pair, varying
   its digit makes the floor of the scaled difference uniform modulo 4n.
   At most n/4 directed differences hit zero for a suitable choice.
   Delete their first endpoints. Any bucket collision would have caused
   a hit in at least one direction.
2. Average translates of a doubled progression-free set of integers.
   Common parity removes the one-unit rounding error of a midpoint.
   This gives a Komlós–Sulyok–Szemerédi type transfer with factor 3/16
   for arbitrary real labels. Mathlib supplies Behrend's Roth bound.
3. For all ratios of height ≤ H at once, encode a d-dimensional digit
   sphere with digits below k in base Hk. No carries occur in weighted
   sums. Strict convexity forces all three digits to agree at every
   coordinate. Space the labels by H to absorb rounding. When
   H²(Hk)^d ≤ n, the extracted subset has size at least
   3 k^d / (16 d k²). Choosing d large and then H as a small power of n
   gives `ratio_growth`.
4. Color the points with r colors. A triple is monochromatic with
   probability 1/r². On a midpoint-free subset, remove one point for
   each monochromatic triple. Each remaining class has size at most
   α(S). Optimizing r gives the exponent in `skew_exponent`.
   Apply this inside the high-ratio subset to obtain `ratio_pressure`.
5. In a faithful digit projection any three collinear points can be
   parameterized by three distinct digits of a single coordinate.
   Sorting those digits bounds the height by k. This proves the grid
   obstruction. In particular the previous sublinear construction is
   compatible with the obstruction because it gives no fixed power saving.

The carry control uses the three unit vectors in dimension three.
Encoding them in base two creates the spurious relation 2·1+4 = 3·2.
Base six eliminates it. The transfer and sphere arguments use classical
ideas. No priority claim is made.
