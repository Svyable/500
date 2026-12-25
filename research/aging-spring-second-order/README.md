# Aging spring: exact normalization, mechanical invariants, second-order response seam

Scope: held research draft. No Physlib change or Palomar registration. The exact
identities credit Krisner–Troy, *Oscillations of an aging spring*, DOI
[10.3934/dcds.2025102](https://www.aimsciences.org/article/doi/10.3934/dcds.2025102),
and Long, [Paper I](https://hexagonmath.org/2612.07724v1), which already treats
the sharp threshold, first Bessel correction, and connection matrix.
The scaling is inspired by Chen, Goldenfeld and Oono (1996),
[10.1103/PhysRevE.54.376](https://doi.org/10.1103/PhysRevE.54.376).
No priority claim for classical ODE identities. Corey Leander, [When does an aging spring stop oscillating?](https://github.com/coreyman317/aging-spring/blob/9f1a72e788a5adee396a82faf1c48f5c45cb4606/aging-spring.txt), dated December 25, 2026, gives the energy quotient and ordered-simplex Volterra iterate estimate, plus second-order amplitude/phase and varied-order Bessel analysis. We cite that work (no licence established; no source code copied). His freeze convention is twice the decay rate, not the convention used here. The factorial estimate motivates the exact finite and exponential abstract residual certificates below; the physical operator bound itself is not claimed here.

## Certified target scope (candidate pending exact-head CI)

* `AgingSpring.lean`: exact freeze normalization for any positive solution of
  the freeze rule; exact normalized stiffness on the physical domain; exact
  p=1 exponential profile; positive-time derivative (does not require
  differentiability at t=0); energy derivative and antitonicity; Wronskian
  constancy, terminal velocity and crossing identity with explicit terminal
  limit premises. Energy quotient derivative, forced Wronskian variation, and quotient derivative.
* `VolterraResponse.lean`: the abstract operator norm residual bound,
  exact second-order response defect, finite-h solution error certificate,
  factorial iterate Neumann certificates with finite and exponential norm bounds (no direct smallness of K), algebraic root-jet cancellation, p=1 zero jet, and the tail-shoulder area
  control.
* `check.py`: exact rational finite tests of the response factorization and
  root-jet coefficients. No floating point approximate proof.

The exact weighted Volterra contraction is **not** established for the
physical family in this slice; neither existence of the terminal solution,
the Bessel last-zero selection, weighted Taylor remainder for physical
coefficients, nor the asymptotic threshold is claimed as a theorem here.
The second-order conjectured new contribution is the actual profile's
explicit second-order and all-finite-order weighted expansion; these are
written mathematics with specialist priority audit outstanding. The operator
certificate is a reusable seam for the next Lean transport. The shoulder
control is continuous, not a smooth-tail Sturm theorem. It establishes
that exact agreement before M alone permits an unchanged unit of tail mass.

Mathlib pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Lean 4.36.0.
A future Bessel ODE donor candidate is documented in
[CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Analysis/SpecialFunctions/BesselIntegrals.html)
at 57deffba5aa1438aa6968467c097315681bf5033, but its Lean 4.38.0-rc2 pin
is different and license was not established; cite only, no code copied.
Pinned Mathlib's Bessel definitions do not yet prove the differential equation.

* `VolterraIntegral.lean` adds the actual finite-interval integral recursion: exact FTC tail-power identity, continuity of the Volterra iterates, factorial bound C M(u)^n/n! on every [a,b] with local re-anchoring at u, and a sharp constant-potential n=1 control. The infinite-ray limit/weighted Taylor and root transport remain separate.

* `VolterraRay.lean` is the actual continuous half-line kernel candidate from one weighted moment: improper-integral tail-power FTC identity including integrability, ordinary Q-integrability derived from the weighted density plus continuity, and the real half-line iterate bound with continuity and local re-anchoring. Long Paper I §6 also uses alternating iterates, polynomial-exponential recurrences and nodal budget; cite as overlap. No weighted Taylor or root conclusion from these bounds alone.

* `VolterraSolution.lean` candidate constructs the actual continuous solution of b+K_Q b=f for any continuous input bounded on each finite-start ray, via absolutely summable alternating iterates and dominated integration on Ioi u. For f=1 it constructs the terminal branch, gives the exponential bound and convergence to one. Physical coefficient derivatives and actual root expansion remain outstanding. All finite/infinite integral results are distinct from the written asymptotic headline.

* `VolterraCertificate.lean` candidate proves actual uniqueness and the actual half-line residual certificate from factorial iterates; differentiates the actual improper integral, proving normalized terminal ODE and terminal derivative convergence. `UniversalProfile.lean` candidate computes exact exponential kernel action and universal terminal series with no imported Bessel ODE. Long §6 credited for polynomial-exponential recurrence. No physical coefficient remainder or last-zero claim yet.

* `AgingProfile.lean` candidate proves actual physical family uniform positive-tail envelope with MVT and Gamma moment integrability, instantiating terminal ODE for fixed p>0 and 0≤h≤1. `VolterraSensitivity.lean` candidate constructs actual continuous coefficient responses and gives an exact second-order response error certificate using the physical weighted remainder moment rather than a local jet. The weighted Taylor O(h^3) of the actual profile and last-root transport remain separate.

* `UniversalRoot.lean` candidate uses exact alternating series brackets, uniformly summable derivative series on (-2,2), and derivative bound F'≤−1/4 on [0,3/2], to isolate actual simple last zero and positive terminal slope without imported Bessel theorem. Prior exact source/kernel receipt 57b3c7a, run 51816269865: 78 standard-only audits, nine modules.

* Actual universal last-zero exact source/kernel receipt 81f3a945, run 51818281303: 84 standard-only audits, ten independent modules. New physical Taylor candidate: exact real-power/exp Lagrange points, integrable polynomial times stretched-exponential positive-tail envelope, uniform compact interval estimate with base≥1/2, weighted O(h³) physical kernel remainder, and actual uniform response expansion by the existing residual certificate. Final perturbed root transport still separate. All new claims pending exact-head CI.

* Actual physical weighted Taylor and terminal response: green pin 4789720, run 51823260206, all 99 standard-only audits and 13 independent module replays. `PhysicalRoot.lean` candidate now supplies genuine strict bracket last-zero selection, positive physical-domain base, and separately differentiated actual coefficient-response equations. The explicit second-order root coefficient transport remains separate.

* Actual physical last zero and coefficient derivative equations fully certified at 530722d, run 51825158034, 104 named audits and 14 independent module replays. `RootExpansion.lean` candidate now composes the actual bounds with radial MVT, simple-root slope and exact scalar price to give second-order last-zero displacement, with actual coefficients and cubic error. Pending exact-head source and replay.

* Actual normalized physical last-zero expansion: verified pin f2c9124, run 51826970922, 110 audits and 15 independent module replays. `physical_last_zero_expansion` proves explicit r1,r2 from actual Volterra responses, normalized displacement error O(h³), and positive physical-domain base/strict positivity after the last zero. `PhysicalTime.lean` candidate transports this to the original freeze scale, physical ODE and terminal limits, and p=1 exact profile/correction controls. No priority claim until specialist audit.

* Physical-time theorem verified at 1b26843, run 51829223932, 116 audits and 16 independent module replays. Includes actual original ODE/terminal data, positive physical last zero and O(ℓh³) second-order displacement under named freeze and small-h conditions. `FreezeInverse.lean` candidate identifies the exact inverse ε(z), proves existence of a large-z freeze for every sufficiently small positive ε, uniform divergence of bounded-below late parameters, and explicitly identifies the early branch for p<1 that small ε alone cannot exclude.

* Exact inverse freeze and small-h existence fully certified at 2512a1e, run 51831168619, 124 audits and 17 independent module replays. Final direct small-ε physical theorem is now a candidate composition in `FreezeInverse.lean`. `Dimensionless.lean` candidate adds the actual response linearity, p-independent curvature factors, p=1 zero root coefficients, both terminal Wronskian integrals, and exact quartic/iterated/cross integral decomposition. Long's first-order coefficient is prior art; not a novelty claim. No numerical approximations claimed.
