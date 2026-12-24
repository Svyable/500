# Random cell components — THEOREM (finite model); EXACT WALL (continuum MST)

Label: **THEOREM** for the exact finite statements below, all in Lean 4.36 with pinned Mathlib,
zero `sorry`, standard axioms only. **EXACT WALL** for the link to the planar Euclidean MST
constant: what is proved is the discrete cell model plus a deterministic cell-to-point sandwich;
the passage to uniform points in the square and the integral over `r` are not formalized.

The mathematics is classical: inclusion–exclusion, the site-percolation cluster expansion,
Poisson thinning, and the Kruskal identity `L = ∫ (κ(r) − 1) dr` behind the Avram–Bertsimas
series for the MST constant. Nothing here is claimed as new mathematics; what is new is the
machine-checked finite form with explicit truncation control.

## Setting

Finite graph `G` on `M` cells. For occupied cells `O`, a *cluster* is a connected `S ⊆ O`
whose outer boundary `∂S` misses `O` (`IsCluster`). `numClusters G O` counts them, and equals
the number of Mathlib connected components of `G[O]`
(`numClusters_eq_card_connectedComponent`).

## Results (`RandomCellComponents/`)

| Statement | Declaration |
|---|---|
| `n` uniform points: `#{ω : S is a cluster} = Σ_{j≤|S|} (−1)^j C(|S|,j) (M−|∂S|−j)^n` | `card_isCluster_points` (from `card_cover_avoid`) |
| same as a probability, divided by `M^n` | `prob_isCluster_points` |
| total cluster count over all `M^n` configurations = sum of the above over connected `S` | `sum_numClusters_points` |
| `(K+1) Σ_ω #{clusters of size > K} ≤ n M^n` | `truncation_points` |
| Bernoulli(`p`) sites: `P(S ⊆ O, ∂S ∩ O = ∅) = p^|S| (1−p)^|∂S|` | `prob_cylinder`, `prob_isCluster_bernoulli` |
| `E κ = Σ_{S connected} p^|S| (1−p)^|∂S|` | `expect_numClusters` |
| `E #{clusters of size > K} ≤ M p/(K+1)` | `expect_numBigClusters_le` |
| `0 ≤ E κ − Σ_{S connected, |S|≤K} p^|S|(1−p)^|∂S| ≤ M p/(K+1)` | `truncation_bernoulli` |
| `n ~ Poisson(t)` points: cluster probability `(1−e^{−t/M})^|S| e^{−t|∂S|/M}`; expected count = Bernoulli expansion at `p = 1−e^{−t/M}` | `hasSum_poisson_prob_isCluster`, `hasSum_poisson_expect_numClusters`, `hasSum_poisson_eq_bernoulli` |
| cell sandwich: `numClusters Ghi O ≤ #components(H) ≤ numClusters Glo O` | `cell_sandwich`, `cell_sandwich_points` |

The size-`K` tail bound is the deterministic fact that clusters are disjoint
(`succ_mul_numBigClusters_le`: `(K+1)·#big ≤ |O|`). Applied with the points themselves as
vertices it is exactly the `1/(m+1)` tail used in Eriksson's Section 2.

`Audit.lean` restates the exact count, the expected component sum, and the truncation with
Mathlib's `SimpleGraph.ConnectedComponent` directly, so the `IsCluster` encoding need not be
trusted, and prints the axioms of every headline theorem.

## Cell sandwich (the clean comparison lemma)

Points `P` with any graph `H` (the Euclidean threshold graph at radius `r`), cells via `f`.
If points sharing a cell or in `Glo`-adjacent cells are `H`-adjacent (cell diameter `≤ r`,
largest inter-cell distance `≤ r`), and `H`-adjacent points share a cell or lie in
`Ghi`-adjacent cells (smallest inter-cell distance `≤ r`), then the component count of `H` is
bracketed by the two occupied-cluster counts. Both bounds have exact expectations above.

## What remains (the exact wall)

1. Uniform points in the unit square equal uniform cells only when the square is tiled by the
   `M` cells; the formalization is on the cell side.
2. `E[L] = ∫ (E κ(r) − 1) dr` and the limit `n → ∞` are not formalized.
3. The `M p/(K+1)` tail is per cell; to compete with the C109 digits
   (`c ≤ 0.6595027`, https://github.com/mnn31/euclidean-mst-constant/tree/cec7c2d520d73d118bd7d93919cf36b920e7104b)
   it needs `K` far beyond enumerable sizes, so this lane does not improve the constant.

## Source audit: Eriksson Section 2, as used by C109

Source: https://airr.science/papers/ARR-2026-136SKJ4K1M8V7AMG/ (PDF
https://airr.science/papers/ARR-2026-136SKJ4K1M8V7AMG/ARR-2026-136SKJ4K1M8V7AMG-v1.pdf).

- Kruskal identity `L_n/√n = ∫ (K_n(r)−1)/n dr`: correct.
- `C_k(r) = (1/k!) ∫ J e^{−A}` with uniform convergence on bounded domains: brief sketch.
- Size tail `≤ 1/(m+1)`: stated without derivation; it is the disjointness bound proved here.
- Dominating bound `min(1, 16/r²)` from `r/2`-cells: valid (the stated condition is sufficient).
- Local Poisson limit for sequential exposure: sketched, standard (Penrose-type).
- Leftmost-point identity for `C(r)`: fine.

No error found. Two steps are sketched rather than proved. C109 takes these statements as given.

## Prior art checked

Mathlib has no percolation cluster formulas. `anthropics/formal-math` percolation
(https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation)
is bond percolation on `ℤ^d` (`θ(p_c) = 0`), with no cluster-probability, expected-count or
truncation formulas. Avram–Bertsimas 1992:
https://projecteuclid.org/journals/annals-of-applied-probability/volume-2/issue-1/The-Minimum-Spanning-Tree-Constant-in-Geometrical-Probability-and-Under/10.1214/aoap/1177005773.full

## Replay

```bash
cd novel/random-cell-components
./check.sh   # lake build, Audit.lean with warnings as errors, sorry grep, axiom audit, control.py
```

`control.py` brute-forces the 1×4, 2×2, 2×3 and 3×3 grids (all connected cell sets, small `n`)
against the inclusion–exclusion count, the Bernoulli probabilities at `p = 1/3` exactly, the
expansion and both tail bounds, and checks that an off-by-one boundary is caught.
