# A second-order last-zero law for an aging spring

**Sven Hardy Benson — research note, December 25, 2026.**

### Result

Fix \(p>0\). Consider
\[
x''(t)+e^{-\varepsilon t^p}x(t)=0
\]
and choose a late positive freeze time \(t_f\) satisfying
\[
e^{-\varepsilon t_f^p/2}=\frac{\varepsilon p}{2}t_f^{p-1}.
\]
Write \(z=\varepsilon t_f^p\), \(h=1/z\), \(\ell=e^{z/2}\),
\(u=(t-t_f)/\ell\).
The exact rescaled stiffness is
\[
Q_h(u)=\exp\!\left(-\frac{(1+2hu/p)^p-1}{h}\right),\quad Q_0=e^{-2u}.
\]

For each fixed \(p\), the actual terminal branch \(b_h\) satisfies
\(b_h''+Q_hb_h=0,\ b_h(\infty)=1,\ b_h'(\infty)=0\).
Its last zero in the positive physical domain satisfies
\[
u_h=u_0+h r_1(p)+h^2r_2(p)+O_p(h^3).
\]
The physical last zero is therefore
\[
T=t_f+\ell\,[u_0+h r_1(p)+h^2r_2(p)]+O_p(\ell h^3).
\]

The universal profile and last zero are explicit:
\[
b_0(u)=F(e^{-2u}/4),\quad F(x)=\sum_{k\ge0}\frac{(-1)^kx^k}{(k!)^2},
\quad u_0=-\tfrac12\log(4x_*),
\quad F(x_*)=0,\quad 1<x_*<3/2.
\]
Here \(d=b_0'(u_0)>0\).  We prove this directly from the power series,
without importing any Bessel differential equation or root theorem.

Define the half-line Volterra kernel \(K_Q f(u)=\int_u^\infty(s-u)Q(s)f(s)\,ds\)
and its actual response
\(R_Q f=\sum_{n\ge0}(-1)^nK_Q^n f\).
If \(a=(p-1)/p,\ c=(p-2)/p\), the potential coefficients are
\[
q_1=-2au^2e^{-2u}, \qquad q_2=(2a^2u^4-\tfrac43 ac u^3)e^{-2u}.
\]
Put \(b_0=R_{Q_0}1,\ y_1=-R_{Q_0}K_{q_1}b_0\) and
\(y_2=-R_{Q_0}(K_{q_1}y_1+K_{q_2}b_0)\). The exact root coefficients are
\[
r_1=-y_1(u_0)/d,\quad
r_2=-[y'_1(u_0)r_1+y_2(u_0)]/d.
\]
For \(p=1\), the entire normalized profile is exactly \(Q_0\) at every
\(h\), not merely asymptotic.

### Dimensionless integral coefficients

Let \(q=e^{-2u}\), \(q_A=-2u^2q\), \(q_B=2u^4q\), \(q_C=-\tfrac43u^3q\).
Define universal responses
\[
U=-R_qK_{q_A}b_0,\quad V=-R_q(K_{q_A}U+K_{q_B}b_0),\quad W=-R_qK_{q_C}b_0.
\]
Actual response linearity gives \(y_1=aU,\ y_2=a^2V+acW\).
The terminal Wronskians give
\[
W_1=b_0y_1'-b_0'y_1,\quad W'_1=-q_1 b_0^2,\qquad
W_2=b_0y_2'-b_0'y_2,\quad W'_2=-b_0(q_1y_1+q_2b_0).
\]
Their terminal limits vanish; at the universal zero they equal \(-d y_i(u_0)\).
Writing
\[
\begin{split}
I_A&=\int_{u_0}^\infty q_A b_0^2,\\
I_B&=\int_{u_0}^\infty(q_A b_0 U+q_B b_0^2),\\
I_C&=\int_{u_0}^\infty q_C b_0^2,
\end{split}
\]
the exact coefficient formulas become
\[
r_1=a\,I_A/d^2,\qquad
r_2=a^2\left(I_B/d^2-U'(u_0)I_A/d^3\right)+ac\,I_C/d^2.
\]
These are actual convergent integrals: \(I_B\) retains both the quartic
potential term and the iterated first response; \(I_C\) retains the
cross-curvature term. There is no numerical approximation in the theorem.
Long's first-order coefficient is prior art (Paper I, Corollary 7.2).

### Late branch and small \(\varepsilon\)

The exact inverse freeze relation is
\[
\varepsilon(z)=(p/2)^{-p} z^{1-p}e^{-pz/2},
\qquad t_f(z)=(p/2)z e^{z/2}.
\]
For every prescribed lower bound on \(z>0\), every sufficiently small
positive \(\varepsilon\) has a freeze solution with \(z\) beyond that bound.
Moreover \(z\to\infty\) uniformly among freeze branches bounded away from
zero. For \(0<p<1\), the inverse also tends to zero as \(z\downarrow0\),
so the branch distinction is necessary. The small-\(\varepsilon\) theorem
constructs \(t_f,\ell\) and discharges the small-\(h\) hypothesis; it does
not assert uniqueness of every positive freeze solution.

### Proof spine

1. **Exact scaling.** The freeze equation gives
   \(\ell/t_f=2/(pz)\) and \(\ell^2e^{-\varepsilon(t_f+\ell u)^p}=Q_h(u)\).
2. **Actual factorial Volterra estimate.** For \(u\ge A\), set
   \(M_A(u)=\int_u^\infty(s-A)|Q(s)|\,ds\).
   The improper-integral recursion proves
   \(|K_Q^nf(u)|\le\|f\|_{[A,\infty)}M_A(u)^n/n!\).
   This constructs the terminal response and controls residuals by
   \(e^{M_A(u)}\); no small-operator-norm hypothesis is assumed.
3. **Weighted tail, not merely a local Taylor jet.** Real-power and
   exponential Lagrange remainders give \(q_1,q_2\). For \(u\ge1\) the
   actual profile admits a uniform stretched-exponential envelope
   \(e^{-c_pu^{\min(1,p)}}\), with polynomial price for the Taylor remainder.
   On compact windows the power base is bounded below by \(1/2\).
   Hence
   \[
   \int_A^\infty (u-A)|Q_h-Q_0-hq_1-h^2q_2|\,du=O(h^3)
   \]
   for every finite \(A\), and the actual uniform response expansion
   \(b_h=b_0+h y_1+h^2y_2+O(h^3)\) follows.
4. **Simple universal last zero.** Exact exponential-kernel iterates
   yield \(F\). Alternating bounds give \(F(1)\ge2/9\),
   \(F(3/2)\le-23/1024\), and the actual derivative obeys
   \(F'\le-1/4\) on \([0,3/2]\). A strict sign bracket and the uniformly
   positive right ray transport to the perturbed terminal solution.
5. **Cubic root pricing.** At the universal zero \(b_0''(u_0)=0\).
   Radial mean-value estimates supply a cubic remainder for \(b_0\),
   quadratic for \(y_1\), linear for \(y_2\). A positive slope first
   gives \(|u_h-u_0|=O(h)\). At the actual root,
   \((d+h y'_1(u_0))(u_h-u_0-h r_1-h^2r_2)=O(h^3)\).
   The coefficient is at least \(d/2>0\) when \(h\) is small.

### Certified source

Lean 4.36, Mathlib pin fc4f59e5. All audits use only the three standard
axioms (propositional extensionality, classical choice, quotient soundness).

- [Normalized last-zero expansion](https://github.com/Svyable/500/blob/f2c9124c74f382f236eb59a2ff18f4c3358a3407/research/aging-spring-second-order/RootExpansion.lean),
  theorem physical_last_zero_expansion, [CI](https://github.com/Svyable/500/actions/runs/51826970922):
  110 named audits, 15 independent replays.
- [Physical-time expansion](https://github.com/Svyable/500/blob/1b26843323464042d2bdc563d97449ffb148ce12/research/aging-spring-second-order/PhysicalTime.lean),
  theorem physical_time_last_zero_expansion, [CI](https://github.com/Svyable/500/actions/runs/51829223932):
  116 named audits, 16 independent replays.

- [Inverse freeze and explicit small-h existence](https://github.com/Svyable/500/blob/2512a1e79cfb45e81d10fdcfaade13299a796704/research/aging-spring-second-order/FreezeInverse.lean),
  [CI](https://github.com/Svyable/500/actions/runs/51831168619):
  124 named audits, 17 independent replays.
- [Original small-\(\varepsilon\) theorem](https://github.com/Svyable/500/blob/ccdc03825e652f946dae54c7de478ead16f7db8f/research/aging-spring-second-order/FreezeInverse.lean),
  theorem physical_epsilon_last_zero_expansion,
  [independent exact-head core job](https://github.com/Svyable/500/actions/runs/51832699684/job/160244977157):
  9 named audits and independent kernel replay of the final core module.

- [Dimensionless response and Wronskian integrals](https://github.com/Svyable/500/blob/e5504d9a234f5e11b3f080d59d01feadffc44c77/research/aging-spring-second-order/Dimensionless.lean),
  theorem dimensionless_root_integrals, [full exact-head CI](https://github.com/Svyable/500/actions/runs/51833786156):
  143 named standard-only axiom audits, all 18 independent kernel replays,
  and 392,648 exact rational finite controls, run both normally and under
  Python -O. This same head also has the independent physical-ε core receipt.

All development is in held PR [#503](https://github.com/Svyable/500/pull/503).
The theorem concerns the constructed terminal branch and its last zero.
For arbitrary other trajectories, the existing Wronskian crossing identity
requires explicit terminal velocity and product limits. A general zero-count
or all-trajectory terminal-velocity theorem is not claimed here.

### Credit and scope

The original aging-spring equation and threshold analysis are due to
Krisner–Troy, *Oscillations of an aging spring*,
[DOI 10.3934/dcds.2025102](https://doi.org/10.3934/dcds.2025102).
Long [Paper I](https://hexagonmath.org/2612.07724v1) treats the threshold,
first correction, connection matrix and alternating Volterra recurrences.
Corey Leander, [When does an aging spring stop oscillating?](https://github.com/coreyman317/aging-spring/blob/9f1a72e788a5adee396a82faf1c48f5c45cb4606/aging-spring.txt),
gives an ordered-simplex factorial estimate, energy quotient and second-order
amplitude/phase analysis. We cite these as substantive prior work.
Leander's freeze convention is twice the frequency-decay rate, whereas
this note uses the frequency-decay freeze equation above.
AI assistance: OpenAI Codex participated in proof development and Lean formalization. This is a candidate second-order threshold extension; historical priority
is not established. There is no claim of an all-orders theorem, certified
numerical constants, or author endorsement.
