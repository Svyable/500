# Erdős 589 and 1024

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
Lean v4.36.0. The script fetches two pinned Apache-2.0 sources into
.lake/sources, checks the bridge files with warnings as errors, audits
the named declarations, runs leanchecker and exercises the finite controls.

* [Gonzalo Olivares Velázquez, lean-aportes](https://github.com/GurdjieffTrader/lean-aportes/tree/2da8a33b0fae7b4f896e24e275fbebf557ee4403/LeanAportes/Furedi589)
  supplies linear_indep, colSys_linear and the Füredi lower bound.
  We import Solution with its copy of g, and never import Challenge.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/51d7a0b5e7a2eb5d4bfdccd1d7600adb05382079/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean)
  supplies the actual linearIndependenceNumber definition and its dependencies.

`erdos_1024_iff` makes the remaining construction precise. One constant
must bound all independent sets in the chosen system for each sufficiently
large n. The system may depend on n.

The lower estimate is classical. No priority claim. The upper estimate
in the Phelps–Rödl Θ statement requires constructing a linear triple
system of small independence number for each sufficiently large n.
The comparison alone gives no matching upper estimate for g(n).
