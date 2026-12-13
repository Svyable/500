# Sidon break 2√2/3 · Pair-location reduction (weighting retired)

**Verdict: NOT SOLVED, no coefficient below `2√2/3 ≈ 0.9428090416`
claimed.** Unconditional reduction: the two-band owner-block budget
collapses to **one finite inequality in one band**. Band weighting
`(θ,φ)` is retired — it detects an excess iff a single band already
has one (Lean `weight_retirement`). A lag-filled control with pooled
occupied lags unchanged is rejected iff its collision excess exceeds
band slack, equality being the exact passing boundary (Lean
`lagfilled_rejects_iff`, `pooled_unchanged_still_rejected`).

## Reduction

Owner blocks `L/M/R` by left endpoint, lag bands `(0,W/2]`, `(W/2,W]`.
Sidon capacity per band: block counts sum `≤` band width (distinct
lags). Hence (Lean `block_demand_within_capacity`,
`demand_excess_refutes_capacity`): block demands dominated by actual
counts exceed capacity **iff** their block sum exceeds the width in
one band. The ε-flip is therefore exactly: a uniform demand excess
`Σ_block demand ≥ width + η√N`, `η > 0` fixed, in **one** band, for
near-ceiling profiles. No weighting, no pooling, no second band can
substitute — that part of the mechanism is retired, not merely
unproven. Pair-location itself survives as separator: homometric
Sidon pair `{0,1,4,10,12,17}` vs `{0,1,8,11,13,17}` has identical
lag multisets (pooled blind) but owner counts 4 vs 1; lag-filled
control `[0,1,2,3,20,21,22,23]` at `W=3` has pooled occupied
`{1,2,3}` unchanged yet 12 short pairs `> 3`, rejected; boundary
`{0,1,3}` has exactly 3, passes.

Empty-arc `λ=3/2` note: gap-distinctness surplus `→5/4` is classical
territory (prior-art risk); it is a lower-bound lane and does not
touch the upper coefficient. Not used here.

## Verification

| Check | Result |
|---|---|
| Lean 4.36.0 core, `-DwarningAsError=true` | exit 0 |
| `sorry/admit/native_decide/axiom` | none |
| Axioms (5 theorems) | ⊆ {propext, Classical.choice, Quot.sound} |
| Independent checker `../cook3-check_all.py` (+`-O`) | homometric 4 vs 1; control 12>3 rejected, pooled unchanged; boundary equality passes; weight-retirement brute force; greedy Sidon band capacity |
| Falsifiers | non-Sidon control rejected; equality boundary passes (sharp) |

## Residual / next attack

Open flip, finite per profile: prove one-band block-summed demand
excess `η√N` from near-ceiling profile forcing (shared-point/triple
or subrange demand — occupancy convexity alone dualizes to the
symmetric floor), or exhibit a profile-realizing family with demand
`≤ width + o(√N)` in both bands, retiring pair-location for ε.
Finite-k staircase / gap-side arguments do not substitute: they are
lower-bound surplus, not upper-coefficient demand.
