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

## Exact wall

No improvement of 2√2/3 or resolution of #30. The next quantitative target
is an energy loss lower bound combining these residue curvature constraints
with Sidon difference uniqueness; at W ~ N^(3/4), a loss of order N^(1/2) in the field energy (equivalently N^(3/4) in the squared-cardinality inequality) would move the second-order coefficient. Curvature alone is not that bound.
The relaxed profiles live on a refined space; the finite nonnegative lift
is not a counterexample to the original Sidon problem.

## Replay

Lean 4.36.0 core only. Run `bash verify.sh` with the pinned Lean and
leanchecker on PATH. Both modules compile with fatal warnings, named
declarations have standard axioms only, independent kernel replay and
exact arithmetic controls are required. The negative control changes the
coefficient W+1 in the recurrence and must fail to compile.
