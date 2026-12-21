# Atlas 469 (status correction 5): critical angular boundary uniqueness

**Status: written restricted uniqueness theorem; formalized scalar contraction and all-order angular hierarchy.**
Not a full solution, not a Palomar submission, and not a claim of priority.
The current Atlas #469 is inverse backscattering injectivity for real
smooth compactly supported potentials on R³ (former correction-4 rank #493).
Exact target: equal A(-β,β,k) for every direction β and k>0 implies q1=q2.
See https://www.proofatlas.ai/open-problems/ and
Rakesh–Uhlmann, Inverse Problems 30 (2014), 065005,
https://arxiv.org/abs/1307.0877 (v2, Proposition 1, section 4).

## Imaginary frequency and Mellin comparison

[WaveKernel.md](WaveKernel.md) gives an exterior rigidity result when the
first background is invariant outside a ball and the orbit average of
the difference there is nonpositive. A separate signed multiplier argument
excludes all the explicit blocks in WeightedRecords.md for arbitrary
backgrounds. The full problem remains open.

## Series criterion at weighted maxima

[WeightedRecords.md](WeightedRecords.md) keeps the exponential weight and
compares its maximizers after doubling the penalty. The resulting series
test excludes the disjoint bumps from SpectralShell.md as candidates for
equal data. A second smooth construction passes the weighted projection
test on the convergent side. It has no demonstrated scattering equality.

## Stronger spectral conclusion

[Angular mass near the outer support sphere](SpectralShell.md) gives a written
proof that for each fixed A and every power m, degrees up to
A log(1/h)/√h have norm at most C(A,m) h^m times the maximum norm
on the outer shell of relative width h. In particular uniqueness follows
if √h G/F is O(log(1/h)) even along a sequence of shell maxima approaching
the boundary. The argument uses signed Legendre inversion and a common
radial exponential weight. It leaves the unrestricted case open.

## Written theorem

Put p=q2-q1, and suppose p≠0. Take its actual outer support radius
R=sup{|x|:p(x)≠0}>0, about any fixed origin. For r>0 define
F(r)=||p(r·)||_{L²(S²)} and G(r)=||∇_S[p(r·)]||_{L²(S²)}.
If the two potentials have equal full backscattering data, then for every
δ∈(0,R) and every finite K≥0 there must be some r∈(R-δ,R) with
    (R-r) G(r)^2 > K² F(r)^2.
Equivalently, a sufficient condition for uniqueness is G(r)≤K F(r)/sqrt(R-r)
on just one outer shell of the support of the difference, with no smallness
assumption on K or control of the interior angular derivatives.

The novelty claim is provisional: the targeted search recovered the
uniform angular control theorem and related stability work, not this
boundary-critical version. A detailed specialist priority audit is outstanding.

## Proof (written, not Lean-certified PDE)

Rescale to place both potentials inside a ball. The time-domain
backscatter identity of Rakesh–Uhlmann, Proposition 1 and equation (37),
gives for positive plane offset τ
    P(τ,ω)=∫_{τ}^{R} ∫_{x·ω=t} p(x) k(x,τ,ω) dSx dt,
where P is the unweighted plane Radon transform and k, ∂τk are bounded
on the relevant compact domain. R is the radius of p, not necessarily
the radius of either potential; integrals outside R vanish. The usual
frequency/time equivalence is the one in their introduction. No unknown
smallness bound on k is needed.

For a function h on S² let M_z h(ω) be its normalized average on the
circle ν·ω=z. By Jensen and rotational invariance (the marginal of ν
under uniform ω and uniform circle point is uniform),
    ||M_z h||₂ ≤ ||h||₂.
Differentiating the circle parameterization ν=zω+sqrt(1-z²)e with
e⊥ω, |e|=1, gives |∂zν|=(1-z²)^(-1/2) and a tangent vector.
The same Jensen argument therefore gives
    ||∂z M_z h||₂ ≤ (1-z²)^(-1/2)||∇_S h||₂.
These estimates hold for -1<z<1.

The plane Jacobian in radial coordinates is r dr dθ, so
    P(τ,ω)=2π∫_τ^R r M_{τ/r}[p(r·)](ω) dr.
Differentiating yields P'=-2πτ p(τ·)+2π∫_τ^R ∂zM_{τ/r}[p(r·)] dr.
For τ>0 the apparent singularity at r=τ is integrable; justify by
truncation and dominated convergence (smooth p and r bounded away from
zero; derivative has the displayed inverse-square-root bound).
Minkowski and the derivative bound give
    τ F(τ) ≤ ||P'(τ,·)||₂/(2π)
                 + ∫_τ^R r G(r)/sqrt(r²-τ²) dr.

Differentiating the backscattering identity gives the negative boundary
plane integral with kernel k and the integrated plane integral with
kernel ∂τk. For any bounded weight a,
    || ∫_{x·ω=t} p(x) a(x,ω) dSx ||_{L²_ω}
    ≤ 2π ||a||∞ ∫_t^R r F(r) dr.
Indeed bound the integrand by |p| and invoke the same circle averaging
contraction. Applying this to both terms and swapping the nonnegative
radial integrals gives
    ||P'(τ,·)||₂ ≤ C ∫_τ^R F(r) dr
for τ near R. Thus for τ≥R/2,
    F(τ) ≤ C₁∫_τ^R F(r) dr + C₂∫_τ^R G(r)/sqrt(r-τ) dr.

Assume G(r)≤K F(r)/sqrt(R-r) on the outer shell and reduce δ≤R/2.
The two terms combine (sqrt((R-r)(r-τ))≤δ/2) to give a constant C,
independent of τ and of all later polynomial weights, such that
    F(τ) ≤ C∫_τ^R F(r)/sqrt((R-r)(r-τ)) dr.             (*)

All spatial derivatives of smooth p vanish on |x|=R (p vanishes
outside that sphere). Taylor along each radial ray, uniformly on the
sphere, gives for every integer n≥0 a finite constant M_n with
F(r)≤M_n (R-r)^n. Let s=R-τ, f(s)=F(R-s) and
H_n=sup_{0<s<δ} f(s)/s^n <∞. Substitution u=R-r in (*) gives
    f(s) ≤ C H_n ∫_0^s u^(n-1/2)(s-u)^(-1/2) du
         = C H_n s^n B(n+1/2,1/2).
Taking supremum gives H_n ≤ Cπ b_n H_n where
    b_0=1, b_{n+1}=b_n (2n+1)/(2n+2).
The beta recurrence gives those coefficients;
b_n²(n+1)≤1 since (2n+1)²(n+2)≤(2n+2)²(n+1).
Take n sufficiently large that Cπ b_n<1. Then H_n=0, hence p
vanishes on the entire outer shell, contradicting the definition of R.
This proves the stated restricted uniqueness result.

## Abel-averaged criterion

The pointwise shell hypothesis can be weakened. Define, for
\(R-\delta<\tau<R\),
\[
  \mathcal A_G(\tau)
    =\int_\tau^R \frac{G(r)}{\sqrt{r-\tau}}\,dr,\qquad
  \mathcal A_F(\tau)
    =\int_\tau^R
      \frac{F(r)}{\sqrt{(R-r)(r-\tau)}}\,dr .
\]
The same proof only uses the bound
\[
  \mathcal A_G(\tau)\le K\,\mathcal A_F(\tau)
  \quad\text{for every }R-\delta<\tau<R.
\]
Indeed, the differentiated Radon estimate and the equal-data Volterra
identity give
\[
 F(\tau)\le C_0\int_\tau^R F(r)\,dr+C_1\mathcal A_G(\tau).
\]
The first term has monomial coefficient
\(\delta/(n+1)\). The second has coefficient
\(K B(n+\tfrac12,\tfrac12)\). Both tend to zero with \(n\), so
support-boundary flatness forces \(F=0\) on the shell.

This is genuinely weaker than pointwise critical angular control. It
allows arbitrarily large pointwise spikes in \(G/F\), provided their
Abel averages remain controlled. Consequently, any nonzero equal-data
pair would have to violate every such averaged estimate on every outer
shell. More explicitly, for every \(\delta>0\) and \(K<\infty\), there
would be some \(\tau\in(R-\delta,R)\) for which
\(\mathcal A_G(\tau)>K\mathcal A_F(\tau)\).

## Angular-jet hierarchy and the remaining wall

Let \(L_{ij}^{\omega}\) be a rotation generator acting on the direction
\(\omega\), and let \(\Omega_{ij}\) be the matching spatial rotation
generator. Rotation covariance of the Radon transform gives
\[
  L_{ij}^{\omega}P_p(\tau,\omega)=P_{\Omega_{ij}p}(\tau,\omega)
\]
up to the sign fixed by the rotation convention. Differentiating the
equal-data identity therefore produces
\[
  P_{\Omega p}=K_0(\Omega p)+K_1(p),
\]
where \(K_0\) is the original weighted Volterra plane operator and
\(K_1\) has a smooth kernel obtained by a simultaneous angular
derivative of \(k\). Repeating this gives a triangular system
\[
  P_{\Omega^m p}
   =K_0(\Omega^m p)+\sum_{j<m}K_{m,j}(\Omega^j p).
\]

This hierarchy records all angular consequences of equal data, but its
kernel constants involve angular derivatives of \(k\) of increasing
order. For arbitrary \(C_c^\infty\) potentials there is no uniform
growth bound across that order. Smooth compact support supplies
flatness in the radial distance to the boundary, while allowing
arbitrarily rapid angular-frequency growth there. Thus the hierarchy
does not currently imply the Abel-averaged criterion.

One remaining route to uniqueness is the following.

> Prove that the triangular equal-data hierarchy bounds
> \(\mathcal A_G/\mathcal A_F\) on some outer shell, or construct two
> distinct real smooth compactly supported potentials satisfying the
> hierarchy and having identical backscattering data.

No known counterexample supplies the second alternative. The scalar
supercritical profiles below only show that radial flatness by itself
cannot prove the first.

The first two expanded levels and the complete raw hierarchy are now formalized in
JetHierarchy.lean. If \(Pp=Kp\) and the data rotation \(D\)
intertwines the principal transform \(P\) with the spatial rotation
\(\Omega\), define
\[
  [D,K]_\Omega=DK-K\Omega.
\]
Then Lean checks
\[
 P(\Omega p)=K(\Omega p)+[D,K]_\Omega p
\]
and
\[
 P(\Omega^2p)=K(\Omega^2p)
   +2[D,K]_\Omega(\Omega p)
   +[D,[D,K]_\Omega]_\Omega p.
\]
At every order Lean also proves
\[
  P(\Omega^n p)=D^n(Kp).
\]
It now expands the right side at every order as well. With
\(\delta K=DK-K\Omega\), define
\[
 E_0(K,x)=Kx,\qquad
 E_{n+1}(K,x)=E_n(K,\Omega x)+E_n(\delta K,x).
\]
Lean proves \(D^n(Kx)=E_n(K,x)\) and hence
\[
  P(\Omega^n p)=E_n(K,p).
\]
This is the exact noncommutative product rule, with all lower-order
iterated defects present.
The same file contains an exact abstract countermodel. Taking
\(P=K=I\) and \(D=\Omega\) satisfies equal data, covariance, zero
defect, and every raw jet identity for any prescribed nonzero element.
Here the principal transform is itself injective. Hence even the
complete hierarchy and principal injectivity cannot imply an angular
bound without a quantitative relation between the principal and
weighted operators.
Any successful unconditional argument must use a property specific to
the scattering kernel, such as a sign, coercivity, decay, or a
cross-direction compatibility condition.

## Analytic-transfer re-audit

A further calculation identifies those defects for the actual kernel.
Using the wave tails in Rakesh--Uhlmann, write the unscaled expression as
\[
 k=(u_1+u_2)(x,2\tau-x\!\cdot\!\omega,\omega)
   +\int_{x\cdot\omega}^{2\tau-x\cdot\omega}
       u_1(x,s,\omega)u_2(x,2\tau-s,\omega)\,ds.
\]
For the simultaneous rotation
\(\mathcal R=\Omega^x+L^\omega\), the characteristic
\(t-x\cdot\omega\) is invariant. Since rotations commute with the
free wave operator, behind the front
\[
  (\partial_t^2-\Delta+q)(\mathcal R u_q)
    =-(\Omega q)u_q.
\]
For the distributional equation replace the tail on the right by the
full incident-plus-scattered field and differentiate the full field on
the left. See [the transfer proof](SpectralShell.md) for the characteristic
trace and the normalization of the cap kernel. The displayed kernel above
is the unscaled wave-tail expression before absorbing the delta Jacobian.

Consequently the first kernel defect contains angular derivatives of
the fixed backgrounds \(q_1,q_2\), but no new highest angular
derivative of \(p\). Iteration is triangular: the order-\(n\)
defects use background derivatives through order \(n\) and lower
angular jets of \(p\). This is favorable at each fixed order, but
arbitrary \(C_c^\infty\) backgrounds provide no uniform growth
bound for those constants. An analytic or quantified Gevrey bound
would control them, while the exact target assumes smoothness only.

The transfer from equal data to the critical Abel inequality was
rechecked against Proposition 1 and equations (31)--(38) of
Rakesh--Uhlmann. Three points that could have invalidated the shell
argument survive the audit:

- equation (37) may be truncated at the actual outer support radius
  \(R\) of \(p\), since all planes with offset \(t>R\) have zero
  \(p\)-mass even when the individual potentials have larger support;
- differentiating the circle-mean representation produces the boundary
  term \(-2\pi\tau p(\tau\omega)\) and an integrable
  \((r-\tau)^{-1/2}\) singularity; truncation away from \(r=\tau\)
  followed by dominated convergence is sufficient;
- after differentiating (37), boundedness of \(k'\) and
  \(\partial_\tau k'\) gives an \(L^2_\omega\) bound by
  \(C\int_\tau^R F(r)\,dr\); no angular derivative of \(p\) enters
  this lower-order term.

This confirms the conditional transfer used here. It does not supply
the missing Abel bound on \(G\). A 2026 fixed-angle uniqueness theorem
(https://arxiv.org/abs/2609.19698) uses all observation directions for
one incident direction, while backscattering supplies only the linked
pair \((-β,β)\), so it does not imply the target. A 2026
Paley--Wiener result (https://arxiv.org/abs/2610.39142) recovers convex
support from backscattering under boundary sign assumptions, not the
potential itself. No unconditional uniqueness theorem or physical
counterexample was located in the targeted audit.

## Strictness and sharpness of the scalar approach

The shell hypothesis is strictly weaker than uniform angular control.
On a smooth coordinate patch of S² let θ be one coordinate with
nonzero gradient, χ a nonzero smooth compact interior cutoff, and
for s=R-r>0 take p(rν)=exp(-1/s²) χ(ν) sin(θ(ν)/sqrt(s)),
cut off smoothly away from the outer shell. Extend by zero beyond R.
All derivatives vanish at R due to the exponential. Integrating the
oscillatory squares in patch coordinates (Riemann–Lebesgue) shows
F(r) comparable to exp(-1/s²) and G(r) comparable to
s^(-1/2) exp(-1/s²). This meets the critical shell condition but
G/F is unbounded. It is NOT an isoscattering pair.

Conversely, for every γ>1/2 the scalar inequality
    f(s) ≤ C∫_0^s f(u) u^(-γ)(s-u)^(-1/2) du
admits nonzero infinitely flat profiles near zero. Set a=2γ-1>0,
f(s)=exp(-s^(-a)). On u∈[s-s^(a+1)/2,s] for all small s,
the mean value theorem bounds u^(-a)-s^(-a) by a constant independent
of s, so f(u)≥c f(s). Also u^(-γ)≥s^(-γ).
Integrating (s-u)^(-1/2) on this subinterval yields a lower bound
c' f(s) s^((a+1)/2-γ)=c' f(s).
Thus arbitrary supercritical angular growth cannot be handled by
this scalar inequality plus flatness alone. This is a barrier to the
method, NOT a scattering counterexample.

## Formal scope

CriticalShell.lean proves:
- the normalized beta coefficient squared bound and arbitrarily
  small coefficients;
- collapse of a bounded nonnegative normalized profile under a
  strict envelope contraction;
- the combined weighted flatness/envelope implication;
- simultaneous contraction of the regular Volterra coefficient
  \(A/(n+1)\) and the critical Abel coefficient \(K b_n\);
- scalar closure for the audited two-term transfer estimate.

JetHierarchy.lean proves:
- the first angular-jet identity;
- the second angular-jet identity with the exact coefficient two;
- the raw angular-jet identity at every order;
- the complete recursive defect expansion at every order;
- an all-order identity-operator countermodel at any prescribed
  nonzero element, showing that hierarchy algebra plus principal
  injectivity supplies no angular coercivity.

The integral substitution, beta integral identity, sphere estimates,
wave/Radon identity and their connection to the exact target remain
written mathematics. The Lean declaration accepts the transfer estimate
as a hypothesis and does not assert injectivity of the scattering map.
The remaining question is to rule out high-frequency escape for actual
equal-data pairs, using the signed sphere means or the PDE-dependent
structure of k; smoothness alone is insufficient. Another possibility
is a support theorem for precisely this coupled plane/volume Volterra
operator, not a generic arbitrary weighted Radon transform.

## Reproduction

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib cached
imports. Run `lake env lean CriticalShell.lean` in a Mathlib project.
SpectralShell.lean adds the scalar cutoff and energy estimates detailed in
[the proof](SpectralShell.md). Run the same Lean command on JetHierarchy.lean
and SpectralShell.lean. LegendreSymbol.lean uses Std alone and proves the rational inverse identity
from the coefficient recurrence. WaveTest.lean adds variational and multiplier comparisons. The workflow checks thirty-two printed axiom
sets against the allowlist propext, Classical.choice, Quot.sound. No full scattering formalization or comparator claim is
made.


