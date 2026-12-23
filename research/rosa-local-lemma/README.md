# Conditioning and collision separation

This development formalizes reusable mechanisms in David Rosa's
[22 December 2026 written proof for Erdős #1186](https://github.com/davidautentico/erdos_problems_from_jaen/blob/9f4d599/problems/1186/proofs/bound.md),
especially §§3–5, building on OpenAI's September van der Waerden construction.
This is an independently written formalization of the mechanisms, not a
formalization of the asymptotic bound and not a priority claim.

## Exact interfaces

* `local_loss`: if forbidden-event probabilities are bounded by b_i
  after avoiding arbitrary sets of non-neighbors, and every neighboring
  subset has sum 2b_j ≤ 1/2, then the conditional event mass is at most
  2b_i times the conditioned avoidance mass. The proof inducts on the
  number of forbidden events and telescopes the actual neighboring budget.
* `finite_local_loss`, `finite_avoidance_positive`: the abstract mass
  laws are proved for finite weighted event spaces, including positivity
  of simultaneous avoidance. Only the stated local non-neighbor
  independence bounds remain hypotheses.
* `query_budget_exact`, `finite_query_budget`: keep the actual
  neighboring cost c = Σ 2b_j instead of replacing it by 1/2:
  (1-c) P(E ∩ avoid S) ≤ P(E) P(avoid S) under the stated query budget
  and independence hypotheses. For c < 1 this yields inflation ≤ 1/(1-c).
  The separate factor-two form follows when c ≤ 1/2.
* `collision_center_width` and `grid_collision_count`: the quadratic
  distance difference in a coordinate is affine in the center. If
  coordinate separation is at least one, the center's collision interval
  has diameter less than one. On an integer grid there is at most one
  collision center in each fiber of the other coordinates.
* `ray_band_separation`: unit-spaced points on the same ray have
  squared-distance separation at least one.

For reuse, first prove the non-neighbor independence hypotheses for the
actual variables of the target. The proof does not assert that unrelated
constraints are independent. The rational finite-grid statement is not
by itself a continuous box-volume calculation. The word catalog, continuous
center sampling, and asymptotic inequalities in Rosa's construction
remain to be formalized.
