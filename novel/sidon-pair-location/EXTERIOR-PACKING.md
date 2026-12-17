# Exterior Sidon insertion — integral dual packing, rho = rho*

Stacked on the exterior forest theorem (`EXTERIOR-REPAIR.md`). Unconditional
variant with intrinsic exterior hypothesis; not a resolution of parent
conjectures and no novelty/priority claim.

## Theorem (Lean, `ExteriorPacking.lean`)

For a Sidon list `A`, exterior candidate `x ∉ A` (all of `A` strictly on one
side of `x`), and any list `L` of valid mixed certificates with minimum
repair budget `k` (`Budget L k`, and `k = 0` or not `Budget L (k-1)`), there
exist `k` pairwise label-disjoint certificates in `L`
(`exterior_packing_of_minimal`, `exterior_rho_eq_packing`). Weak duality
(`packing_le_cover`, no exterior hypothesis) bounds every cover below by any
packing size.

Mechanism: leaf induction consuming the same step as the exact budget
recurrence. A leaf certificate `p` with shared label `v` is label-disjoint
from every residual certificate in `avoid v L` — a residual certificate
sharing any label with `p` would be a neighbor of `p`, hence hit by `v`,
contradicting residual membership. So the residual's optimal packing extends
by `p`.

## Fractional corollary (written sandwich, not formalized LP)

Let rho be the minimum repair budget and rho* the fractional cover optimum
(weights `w ≥ 0` on labels, weight at least `1` on each certificate's label
set). The `k` packed certificates have pairwise disjoint label sets, so any
fractional cover has total weight at least `k`; the integral cover of size
`k` is a fractional cover. Hence rho = rho* for exterior candidates: the
fractional relaxation does not underprice exterior repair. The Lean content
is the integral dual packing plus weak duality; the LP sandwich above is the
only non-Lean step and is labeled written.

## Controls

- Falsifier (interior): triangle certificates `(0;2,2), (2;3,3), (3;0,7)`
  for `A={0,2,3,7}, x=4` — every packing has size ≤ 1, budget 1 impossible,
  budget 2 attained (`interior_packing_gap`). Integrality is exterior-only.
- Boundary: empty certificate list, budget 0, empty packing
  (`packing_boundary`).
- Positive/exhaustive: `packing_crosscheck.py` brute-forces rho vs max
  packing for every Sidon `A ⊆ [0,13]` and exterior `x ∈ [0,14]\A`, plus
  the three controls above; guards survive `python3 -O` by refusal.

## Residual / next flip

Single exterior candidate only. The many-hole joint budget — several
exterior holes repaired simultaneously, where certificates of different
holes interact — is the remaining wall for the Sidon uniform-epsilon lane;
this packing does not address it. AI-assisted research; no external code
copied.
