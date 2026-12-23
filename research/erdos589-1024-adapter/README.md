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
