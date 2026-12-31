# Erdős 241: Tyler reflection tariff

**Held research draft; Lean certification pending exact-head CI.** No change to the previous counting/histogram transfer, no unconditional improvement of the White bound, no claim of novelty or registration.

For a normalized nonnegative profile on L cells, reflect around its center and write f=e+o with e even, o odd. For an even kernel W, the finite four-index pairing is

`B(P,Q) = Σ_{a,b,c,d} W(x_a+x_b-x_c-x_d) P(a,b)Q(c,d).`

Write tensor products ee, eo, oo. In the cross term B(ee,oo), reflect the middle indices and interchange them. This preserves the argument of W and changes exactly one sign, so B(ee,oo)=-B(eo,eo). Simultaneously reflecting all indices gives B(ee,eo)=B(oo,eo)=0. Hence E(f)=E(e)+2B(eo,eo)+E(o). This works for ordinary energy (W=δ₀) and hat energy (W(0)=2/3, W(±1)=1/6, otherwise zero).

The exact finite hat-cell form is H(a,b)=(a²+ab+b²)/3; its bilinear pairing is the polarization. For any finite cell profiles g,q, weighted Cauchy gives H(g)≥B(g,q)²/H(q) when H(q)>0. In the centered L-cell convolution grid, g=e*o has zero endpoint knots, q_x=x for x=-L,...,L, and direct finite evaluation gives B(g,q)=μ (the centered mean of normalized f), H(q)=2L³/3. Therefore the dimensionless charge is 2L H(g)≥3(μ/L)². This would strengthen the existing #460 histogram transfer on off-center profiles while not changing the unrestricted White constant. The two grid evaluations and regrouping from the four-index pairing into actual histogram knots remain separate adapter obligations, not asserted as completed by the abstract Cauchy theorem.

The companion exact checker enumerates 5,451 nonzero integer profiles with 2≤L≤6, entries 0..3. It verifies the reflection split in both energies, sign, parity, ordinary and hat centroid inequalities, and a dropped-hypothesis control (symmetrization does not preserve energy). Integers are doubled to avoid rational approximation. There are 5,130 noncentered controls, 14 ordinary centroid equalities.

For a two-cell probability profile ((1+d)/2,(1-d)/2), the ordinary convolution energy is exactly 3/8+d²/4+3d⁴/8, versus 3/8 after symmetrization. Normalized hat energy is 2/3+d²/3+d⁴/3. At d=1 the endpoint mass falsifies equality of energies. The hat centroid inequality is deliberately not called sharp for finite L.

No Fourier or analytic hypotheses enter the proposed finite reflection proof. The existing `B3Histogram.global_hat_energy` and `unit_histogram_energy` (#460) are the intended adapter, not reproved. The continuous lower-energy certificate and B3 asymptotic transfer (#476) remain their owners' work.
