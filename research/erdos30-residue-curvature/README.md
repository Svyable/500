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

## Exact wall

No improvement of 2√2/3 or resolution of #30. The next quantitative target
is an energy loss lower bound combining these residue curvature constraints
with Sidon difference uniqueness; at W ~ N^(3/4), a loss of order N^(1/2) in the field energy (equivalently N^(3/4) in the squared-cardinality inequality) would move the second-order coefficient. Curvature energy alone is not that bound: converting the `H²|A|`
own-residue curvature energy into a field-energy deficit needs an
inverse-Laplacian (Poincare) comparison on the ramp window, and that
comparison is exactly where the smoothing loss may re-enter.
The relaxed profiles live on a refined space; the finite nonnegative lift
is not a counterexample to the original Sidon problem.

## Replay

Lean 4.36.0 core only. Run `bash verify.sh` with the pinned Lean and
leanchecker on PATH. All three modules compile with fatal warnings, named
declarations have standard axioms only, independent kernel replay and
exact arithmetic controls are required. The negative control changes the
coefficient W+1 in the recurrence and must fail to compile.
