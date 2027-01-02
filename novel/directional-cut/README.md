# Directional information–cut geometry

Finite sites `V`, information groups `Sᵢ` of size `bᵢ`, a network with capacities `cₑ`.
The demand across a cut `A` is the total size of the groups that `A` splits. An allocation
is *cut-feasible* when every cut carries at least its demand. Lean project pinned to
`leanprover/lean4:v4.38.0-rc2` and Mathlib `v4.38.0-rc2`.

Mechanism credit: the slicing is the Crofton/Cauchy mean-width argument made finite; the
mean-width diversity is Bryant–Tupper's; the source problem is OpenAI's
[Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026),
whose per-index cost is half the convex-hull perimeter. Nothing here is a lower bound
for arithmetic tensor complexity.

## Results

| Statement | Declaration |
|---|---|
| Width is an exact gap-weighted count of splitting threshold cuts | `Cutgeo.slice_width` |
| `∑ bᵢ Wₚ(Sᵢ) ≤ ∑ cₑ Wₚ(Tₑ)` from the ≤ \|V\| threshold cuts only; no sign hypotheses, hyperedges allowed | `Cutgeo.directional_cut` |
| Euclidean edge form `∑ cₑ \|⟨u, xₑ − yₑ⟩\| ≥ ∑ bᵢ Wᵤ(Sᵢ)` | `Cutgeo.directional_cut_euclidean` |
| Cut-packing weak duality | `Cutgeo.cut_packing_weak_duality` |
| Weighted multi-direction certificate | `Cutgeo.weighted_certificate` |
| Triangle: feasible at ½ and tight in every direction | `Cutgeo.triangle_feasible`, `Cutgeo.triangle_tight` |
| `K_n`, common unit demand: fractional optimum `n/2` (singleton dual, Hamiltonian cycle at ½) | `Cutgeo.Complete.frac_lower`, `cycle_feasible`, `cycle_cost` |
| `K_n`: integral optimum `n − 1` (connected support, star) | `Cutgeo.Complete.integral_lower`, `star_feasible`, `star_cost` |
| Integrality ratio `2 − 2/n` | `Cutgeo.Complete.integrality_ratio` |
| Trees: edge demands are cut-feasible | `Cutgeo.Tree.tree_feasible` |
| Trees: every feasible allocation carries at least the edge demand | `Cutgeo.Tree.tree_lower` |
| Trees: optimum `∑ₑ wₑ Deₑ = ∑ᵢ bᵢ w(Fᵢ)` | `Cutgeo.Tree.tree_optimum` |
| `Fᵢ` is the union of tree paths inside `Sᵢ`; every connecting subgraph contains it | `Cutgeo.Tree.splits_iff_mem_path`, `splits_needed` |
| Triangle + centre at distance `r ≥ ½`: cut optimum exactly `1 + r` | `Cutgeo.Centre.centre_optimum` |
| The slice-visible cuts are met by the triangle at ½ (cost 3/2); only `{3}` fails | `Cutgeo.Centre.sides_only`, `sides_fail`, `sides_cost` |
| Equilateral centre: `1 + √3/3 > 3/2` | `Cutgeo.Centre.equilateral_gap` |
| `∫₀^π \|cos\| = 2`; Cauchy's segment formula `(1/2)∫₀^π \|⟨u_θ, v⟩\| dθ = ‖v‖` | `Cutgeo.Planar.integral_abs_cos`, `integral_abs_proj`, `half_integral_proj` |
| Isotropic inequality `∑ bᵢ (1/2)∫₀^π W_θ(Sᵢ) dθ ≤ ∑ cₑ ‖xₑ − yₑ‖` | `Cutgeo.Planar.isotropic_cut` |
| Three points: `(1/2)∫₀^π W_θ` is half the perimeter (collinear included) | `Cutgeo.Planar.half_integral_width_triangle` |
| Width is 2-Lipschitz in projected positions, sharp | `Cutgeo.Robust.width_lipschitz`, `width_lipschitz_sharp` |
| Directional bound after known edge failures | `Cutgeo.Robust.robust_directional` |
| Cycle, one hidden failure: committed optimum `n` | `Cutgeo.Robust.committed_lower`, `committed_upper` |
| Cycle, one known failure: adaptive optimum `n − 1`; gap `n/(n−1)` | `Cutgeo.Robust.adaptive_lower`, `adaptive_upper`, `adaptive_upper_cost`, `adaptivity_gap` |
| Mixed-error adapter: entry error `< 2^{-b}` vanishes, and every minor of `Y` nonzero mod 2 is a nonzero minor of the dyadic `Z` | `Cutgeo.Arith.below_grid`, `adapter` |
| Adapter falsifiers: error `= 2^{-b}`; `q = 0`; Frobenius error `‖Y‖_F/√d` drops rank of `I_d` | `Cutgeo.Arith.threshold_sharp`, `divisible_needs_q`, `frobenius_falsifier` |
| Euclidean and 2-adic smallness are independent | `Cutgeo.Arith.not_two_adically_small`, `divisible_not_small` |

## Scope and open walls

* General Cauchy formula (`(1/2)∫W_θ` = half the hull perimeter for any finite set) is
  proved here only for three points.
* The adapter is the entrywise (ℓ∞) version. Under the Frobenius hypothesis of OpenAI's
  Theorem `thm:robust-cut-rank` exact rank transfer is false (`frobenius_falsifier`); only
  a fractional bound can survive. The first missing implication to any tensor lower bound
  is the tensor-network flattening bound (rank ≤ product of bond dimensions across a cut).
* Correlated (entropy) demands and tensor-power laws are not formalized.

## Dependency receipts (self-reuse, not external adoption)

Made private, `Cutgeo.directional_cut` breaks `Planar.isotropic_cut` and
`Robust.robust_directional`; withdrawn, `Cutgeo.cut_packing_weak_duality` breaks
`Centre.centre_optimum`. Restoring either one rebuilds green.

`lp_check.py` is the HiGHS computation that found the centre certificate.

## Replay

`sh replay.sh` builds warning-fatal, checks that every audited declaration uses only
`propext`, `Classical.choice` and `Quot.sound`, exports the full dependency closure with
`leanexport`, and replays it with `leanchecker` and `leanchecker-paranoid`.
