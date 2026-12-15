# Balanced projection errors from length 484

For a ternary trifferent code write μ = |C|(2/3)^n and let D be the
sum of |degree−4|³ over empty boxes divided by 2·3^n. For n ≥ 484,
`Balanced.lean` gives

    n (((n−16)μ + 16)² − 32(n−8)) + n(n−16)D < (36/37)^(n−484).

This extends the explicit −256/n² correction to n ≥ 484.
The argument replaces the two local projection costs U,V in
`SizeMoment.lean` by 3U,V/3. Their product stays fixed, so the same
projection lemma applies. The resulting quadratic and linear errors
have coefficients A and B. At 484 their scaled values n(n−16)A and
n(n−16)B are below 9.89 and 2.051, respectively. Each summand has
successive ratio at most (485/484)²(469/468)(29/30) < 36/37.
The quadratic gives μ ≤ 0.23 and 9.89·0.23² + 2.051·0.23 < 1.

The improvement to 484 holds even for D = 0. At 483, D ≥ 1/9000000
suffices for the unit remainder. Conversely μ = 2297393758/10^10
with D = 1/20000000 satisfies the new scalar relaxation and violates
that remainder. No such code is asserted. The argument leaves open
whether actual codes satisfy the unit remainder at 483.

## Previous estimate from length 534

For a trifferent ternary code put μ = |C|(2/3)^n. For n ≥ 534 we prove

    n (((n−16)μ + 16)² − 32(n−8)) < (35/36)^(n−534).

This extends the unit remainder in `square_bound` down from 768.
This was the earlier threshold for the −256/n² correction.
The simpler −223/n² estimate retains its original threshold of 768.

Write A and B for the coefficients of μ² and μ on the error side of
`finite_bound`, and S = n(n−16). Dropping the nonnegative defect
bounds the displayed left side by S(Aμ² + Bμ). At 534, SA ≤ 2.15
and SB ≤ 4.058. Each summand decreases by at least 1/36
per step since its successive ratio is at most
(535/534)² (519/518) (29/30). In particular both A and B are below
0.01. The resulting quadratic excludes μ > 11/50, so the prefactor
is at most 2.15(11/50)² + 4.058(11/50) < 1.

The cutoff is sharp for this scalar argument. At n = 533 the rational
μ = 219757875/1000000000 satisfies the zero-defect relaxation, yet the
left side exceeds 1. This witness need not come from a code. The
geometric decay concerns the error term only. The exponential base
for the code size is unchanged.


The explicit estimates use the unit square remainder.
With x=n, r=4√2, use the nonnegative majorant r(x−4−511/(64x))
for √n times the shifted expression. The 1/x term in its square is
saturated exactly; all further terms in its square are nonnegative.
The two concrete bounds follow by clearing denominators.

The algebraic lemmas were replayed locally under Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, standard axioms.
The code-level endpoints are checked by the existing Lean 4.36.0 workflow
and have their own axiom targets. This proves a finite estimate, not a new
exponential rate, nor the actual optimal next asymptotic coefficient.
The isolated Palomar snapshot and its Comparator targets are unchanged.
