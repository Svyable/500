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

`lp_check.py` is the HiGHS computation that found the centre certificate.

## Replay

`sh replay.sh` builds warning-fatal, checks that every audited declaration uses only
`propext`, `Classical.choice` and `Quot.sound`, exports the full dependency closure with
`leanexport`, and replays it with `leanchecker` and `leanchecker-paranoid`.
