# Sidon #30: nonnegative shadows vs. residue curvature

**THEOREM (finite transport and exact obstruction), not a better Sidon coefficient.**
This isolates a missing geometric constraint in scalar-energy residue relaxations.

Source and credit: Aleksei Voskresenskii, [all-N Sidon bound and modular variance](https://github.com/patators-commits/erdos-30-sidon-5a-all-n/tree/ed78ad7005ea20604655b1de0acbea874f965ca6), in particular the donor `simplex_psd_gram_lift` and triangular smoothing field. [Tao's tracker](https://teorth.github.io/optimizationproblems/constants/5a.html) records that work. We use its published mathematical setup, not its code. Neither their coefficient nor donor proof replay is claimed here; priority of the two refinements is not independently established.

## 1. Nonnegative partition lift

Suppose a nonnegative scalar field F has energy E, and the desired q-class
energy caps are trace <= H/q+B and each fixed-point-free diagonal sum <= H/q,
where q≥1, E,H,B≥0, E≤H+B. Set a=min(E,B).
If E=0 take all fields zero. Otherwise refine each point by an independent
finite auxiliary coordinate: with probability 1-a/E use the uniform vector
(1/q,...,1/q); with probability a/E use a uniformly chosen coordinate vector.
Multiply the resulting vector by F.

The row marginals equal F/q in expectation, the sum is F pointwise, and the
Gram matrix is entrywise nonnegative with an explicit nonnegative factorization:
q² M_rs = E-a + qa·1_{r=s}. Hence trace = (E-a)/q+a ≤ H/q+B and each
fixed-point-free sum = (E-a)/q ≤ H/q. The row sums are E/q.
Every common integrable linear test, applied to any scalar cell, gives equal
marginals; finite rational cells can be refined by splitting their weights.

This proves feasibility even with equal marginals and nonnegative profiles
on the refined space, not just PSD. In the regime E≥B it realizes the donor's
matrix; E<B needs the clipping. It does NOT imply the lift can be represented by
an actual Sidon set, by the same unrefined interval, or by translated ramps.
The division-free natural arithmetic, including arbitrary q, zero weights,
all caps and pointwise partition, is checked in ResidueLift.lean.
Rational weights follow by clearing denominators; the continuous statement
above is a written product-measure interpretation, not a Lean analysis theorem.

## 2. Curvature is the missing liftability invariant

For integer width W>0 let K(d)=W-d when 0≤d<W, and 0 otherwise.
This is the donor's triangular ramp sampled on the grid and scaled by W/2.
Its second backward difference is exactly

    Δ²K(d) = W·1_(d=0) - (W+1)·1_(d=1) + 1_(d=W+1).

If b_r(t) counts integer marks of residue r mod q at time t,
and F_r=K*b_r, linearity gives

    Δ²F_r(t) = W b_r(t) - (W+1)b_r(t-1) + b_r(t-W-1).

When W is divisible by q, the last two impulses occupy the same residue.
Thus the residue field has *zero* curvature whenever neither t nor t-1
is r modulo q. At a start time (with predecessor in a different residue),
Δ²F_r(t)=W b_r(t). This constraint directly tests actual liftability.
For a Sidon set the b_r are binary, which supplies an additional
integrality constraint not needed for the present identity.

The concrete ghost: for q=W=3, a scalar field from just mark 0 cannot be
split pointwise into three identical fields from the three residue classes.
At t=0 the r=1 field must have zero curvature; one-third of the scalar ramp
has nonzero curvature there. The impossible equality is kernel-checked in
`RampLaw.uniform_split_not_liftable`, even allowing repeated marks.

## 3. Exact own-residue curvature energy

The start identity sums with no cancellation. For a duplicate-free mark
set in one residue class modulo `q ≥ 2`, with width `H` divisible by `q`,
`CurvatureEnergy.curvature_energy_marks` proves

    sum over marks a of (Δ²F_r(a))² = H² · |marks|,

because at a start time `a` the curvature is exactly `H` (successor and
expiry impulses live on residue `r+1`, so nothing cancels the start
impulse). With repeated marks the energy is at least `H²` per listed mark
(`curvature_energy_ge`). Summing over residues, any genuine residue
decomposition of a binary mark set `A` carries total own-residue curvature
energy exactly `H²|A|`. The uniform-split ghost `F/q` has curvature
`Δ²F/q` at start times, a factor `q²` below in energy
(`ghost_energy_gap` is the `q=H=3` instance: energy 9 vs 1). The `q ≥ 2`
hypothesis is sharp (`q_one_boundary`).

## 4. Poincare transfer of curvature into deviation energy

The discrete second-difference operator on a zero-padded window satisfies
the sharp comparison

    ||Δ² u||₂² ≤ 16 ||u||₂²,

proved as `PoincareTransfer.delta2_energy_le` by factoring `Δ² = Δ∘Δ` and
`||Δ u||₂² ≤ 4 ||u||₂²`. The constant 16 is sharp among integers:
the length-13 Nyquist window has curvature energy 196 > 15·13
(`sixteen_sharp`). Equivalently,

    ||u||₂² ≥ (1/16) ||Δ² u||₂².

This is the only unconditional inverse-Laplacian lower bound available
from curvature alone. A windowed Poincare inequality in the opposite
direction, `||u||₂ ≤ C ||Δ² u||₂`, upper-bounds the field; it cannot
improve a lower bound. Support restriction can only decrease the operator
norm, which strengthens the lower bound by a constant, not by a power of `H`.

At an own-residue start of a duplicate-free mark set, the `q`-scaled
deviation `q F_r - F` has curvature at least `H(q-1)-1`
(`start_dev_curvature_ge`). Summing those start squares and applying the
operator bound gives the transfer

    [H(q-1)-1]² · |A_r|  ≤  16 · ||q F_r - F||₂²

(`deviation_energy_ge_start`). Unscaled, this is an `Ω(H² |A_r| / q²)`
lower bound on `||F_r - F/q||₂²`. In particular `(1/16) H² |A|` is a
genuine, if lossy, lower bound on the total deviation energy after the
`q`-scaling is restored. The comparison is checked on Singer and Ruzsa
Sidon profiles in `controls.py`.

## Falsifier: the Poincare route loses a factor of H

A single triangular ramp has field energy `∑_{k=1}^H k² = H(H+1)(2H+1)/6`
and full curvature energy `H²+(H+1)²+1`. For every `H ≥ 1`,

    H · (H²+(H+1)²+1)  <  16 · ∑_{k=1}^H k²

(`ramp_poincare_lossy`). The Poincare lower bound recovered from
curvature is therefore `Θ(H²)`, while the ramp mass is `Θ(H³)`. The same
gap appears for deviation energy: one mark at width 12 and modulus 3 has
`q`-scaled residue-0 deviation energy `4·650`, while the start-curvature
energy is only `24²` (`one_mark_deviation_H12`). Singer and Ruzsa
profiles show the same scaling: start-time deviation curvature stays
`Θ(H² |A|)`, actual `||F_r - F/q||₂²` stays `Θ(H³ |A|)`, and the ratio
of actual deviation energy to the Poincare lower bound grows with `H`.

High-frequency impulse localization is exactly why the constant 16 is
sharp and why it is lossy on ramps. The start impulse saturates a
Nyquist-scale comparison, which can only see `Θ(H²)` of `L²` mass. The
remaining `Θ(H³)` is low-frequency ramp content, invisible to `Δ²`.

## Scaling ledger versus 2√2/3

The smoothing argument that attains the coefficient `2√2/3` works with a
normalized kernel at width `H ~ N^{3/4}` and cardinality `k ~ N^{1/2}`.
Unnormalized triangular energy is `Θ(H³ k)`. The Poincare transfer
produces only `Ω(H² k)` of deviation energy. After normalization by the
ramp mass `Θ(H²)`, that deficit is `O(k / H²) = O(N^{-1})`. The
second-order Sidon term is driven by corrections of size `N^{-1/4}` in
the normalized energy. An `N^{-1}` deficit cannot move the coefficient
below `2√2/3`. Even the true deviation energy `Θ(H³ k)` is visible at
the critical scale after normalization, but converting that mass into a
coefficient improvement needs a covering comparison, not a curvature-to-
`L²` operator-norm bound.

No improvement of `2√2/3` is claimed.

## Exact wall

The naive chain

    H² |A| curvature  →  Poincare / inverse Laplacian  →  ||F_r - F/q||²

is now a theorem, and it is quantitatively insufficient. The remaining
gap is a single missing implication: a low-frequency comparison that
recovers the `Θ(H³)` ramp mass from residue imbalance, or a covering
argument that charges that imbalance against the Sidon energy ledger.
Local curvature-to-`L²` Poincare alone cannot close it.

The relaxed profiles live on a refined space; the finite nonnegative lift
is not a counterexample to the original Sidon problem.

## Replay

Lean 4.36.0 core only. Run `bash verify.sh` with the pinned Lean and
leanchecker on PATH. All four modules compile with fatal warnings, named
declarations have standard axioms only, independent kernel replay and
exact arithmetic controls are required. The negative control changes the
coefficient W+1 in the recurrence and must fail to compile. The constant
15 is rejected by the Nyquist window.
