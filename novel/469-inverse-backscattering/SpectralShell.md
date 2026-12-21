# Angular mass near the outer support sphere

This is a written implication for equal backscattering data. The scalar steps
listed at the end have Lean proofs. Unrestricted injectivity remains open.

## Statement

Let $p=q_2-q_1\ne0$ be the difference of two real smooth compactly supported
potentials with identical backscattering amplitudes for every positive frequency
and incident direction. Translate and dilate so the outer radius of $p$ is one.
Translation gives both amplitudes the same phase and dilation rescales the
frequency and multiplies both amplitudes by the same factor. The individual
potentials can extend beyond this sphere.

Write $p_r=p(r\,\cdot)$, $F(r)=\|p_r\|_2$ on the unit sphere,
$M(h)=\max_{1-h\le r\le1} F(r)$ and let $\Pi_L$ project onto degrees at most
$L$. For **every** fixed $A>0$ and integer $m\ge1$, as $h\downarrow0$,

$$
\max_{1-h\le r\le1}\|\Pi_{A\log(1/h)/\sqrt h}p_r\|_2
\le C_{A,m}h^m M(h). \tag{1}
$$

The normalization by the actual maximum matters. Absolute decay to all orders
already follows from smoothness. The conclusion controls the fraction of the
maximum visible in a growing angular band.

Call $r=1-h$ a record if $F(r)=M(h)>0$. Such records approach one by maximizing
on shrinking shells and taking the maximizing point as the new inner edge.
On **every** sequence of records tending to one,

$$
\frac{\sqrt h\,\|\nabla_S p_{1-h}\|_2}{\log(1/h) F(1-h)}\longrightarrow+\infty.
\tag{2}
$$

Indeed Parseval puts a fraction at least $1-C_{A,m}^2 h^{2m}$ of squared mass
above the cutoff there. On those degrees the Laplace eigenvalues exceed
$A^2\log^2(1/h)/h$. Take the lower limit first and then let $A$ grow.
Thus a bounded ratio along even one sequence of records gives uniqueness.
In original coordinates use $h=(R-r)/R$. This includes a logarithmic factor
beyond the previous pointwise critical sufficient condition.

## From frequency data to a smooth cap kernel

We use the characteristic solution of [Rakesh and Uhlmann, Theorem 1 and
Proposition 1](https://arxiv.org/abs/1307.0877). The following gives the
frequency transfer explicitly, including in the presence of bound states.
Use the convention $-\Delta+q-k^2$ and put $a=x\cdot\beta$.
The stationary solution $\psi_i$ with incident wave $e^{ika}$ solves
$(I+G_k q_i)\psi_i=e^{ika}$ on a ball containing both supports, where
$G_k$ has kernel $e^{ik|x-y|}/(4\pi|x-y|)$. The difference of the two
backscatter amplitudes is a nonzero constant times

$$\int p(x)\psi_1(x,k,\beta)\psi_2(x,k,\beta)\,dx.$$

Indeed in the far-field formula replace the incident factor paired with
$q_i\psi_i$ by $(I+G_kq_j)\psi_j$ for the opposite index. The double integrals
cancel by symmetry without conjugation. The restricted free kernel is an
entire Hilbert-Schmidt family, small at large positive imaginary part by
the Schur bound $\|q_i\|_\infty/(\operatorname{Im}k)^2$. Analytic Fredholm
continuation and the identity theorem give zero for this integral throughout
a high horizontal half-plane. No contour through an eigenvalue is required.

There $\psi_i$ is the transform with phase $e^{ikt}$ of
$U_i=\delta(t-a)+H(t-a)u_i$. Indeed the retarded free kernel
$\delta(t-|x-y|)/(4\pi|x-y|)$ transforms to $G_k$, and the retarded
integral equation gives the stationary one. To see convergence on the ball,
the scattered tail is smooth behind the front and bounded on compact time
intervals. After the front passes the ball it solves the homogeneous wave
equation globally (the source $q_i\delta(t-a)$ has stopped). Its Cauchy
data then are smooth and compactly supported by finite propagation.
The usual energy estimate, adding the squared $L^2$ norm and commuting
spatial derivatives, gives at most exponential growth in any fixed Sobolev
norm, sufficient by Sobolev embedding.

Fourier uniqueness after exponential damping gives
$\int p(x)(U_1*_t U_2)(x,T)\,dx=0$. At $T=-2\tau$, $\beta=-\omega$,
the delta-delta term is half the plane integral. In particular, writing
$P$ for the plane Radon transform,

$$
P(\tau,\omega)=\int_{x\cdot\omega\ge\tau}p(x)k(x,\tau,\omega)\,dx,
\quad k=-2\left[(u_1+u_2)(x,T-a,\beta)+
\int_a^{T-a}u_1(x,v,\beta)u_2(x,T-v,\beta)\,dv\right].
$$

The factor here absorbs both the change of sign and the delta Jacobian.
Only bounded smooth derivatives up to the cap boundary are needed.
Simultaneous rotation of the tail satisfies the interior commutator equation
in the README, **with** characteristic trace
$-\frac12\int_{-\infty}^0(\Omega q_i)(x+s\beta)\,ds$.
For the global distribution the source is $-(\Omega q_i)U_i$.

## Frequency localization of the forcing

Set $g=-\partial_\tau P/(2\pi)$ and $f(r)=r p_r$. For $1-h\le t\le1$,
$h<1/2$, integers $L\ge0,d\ge1$, and each fixed positive integer $N$,

$$
\|\Pi_L g(t)\|_2\le C_N\int_t^1
  (\|\Pi_{L+d} f(r)\|_2+d^{-N}\|f(r)\|_2)\,dr. \tag{3}
$$

Differentiate the cap identity. The plane term has weight $k$ on the
moving boundary and the volume term has weight $\partial_t k$.
In radial variables both use circle averages at $\nu\cdot\omega=z$,
with $z=t/r$ for the plane and $t/r\le z\le1$ for the volume.
The Jacobians are $2\pi r\,dr$ and $2\pi r^2\,dr\,dz$ for normalized
circle means. A bounded weight costs at most its supremum by Jensen
and rotational invariance.

For each weight take a smooth extension in $(\nu,\omega)$ across the
cap boundary, uniformly for the compact radial and time ranges. This follows
also by extending the smooth wave tails across the front in the displayed
kernel. Truncate its spherical expansion in both variables at degree
$\lfloor d/2\rfloor$. The uniform remainder is $O_N(d^{-N})$ by repeated
application of the two sphere Laplacians and Sobolev embedding on the product.
Each retained separable term multiplies by a harmonic, takes a normalized
circle mean, then multiplies by another harmonic. The mean preserves degree
by Funk-Hecke. Multiplication by degree $j$ shifts degrees by at most $j$,
by polynomial degree and orthogonality applied also to the adjoint.
Hence inputs strictly above $L+d$ cannot reach $\Pi_L$ through the truncation.
Use the original bounded weight for the lower input and the remainder for
the higher one. This proves (3) without any degree-count loss.

## Inverting the signed means

For each degree $\ell$ and order, suppress the indices and write $P_\ell$
for the Legendre polynomial normalized at one. Funk-Hecke and differentiation
give the first identity below. The second is its inverse.

$$
g(t)=f(t)-\int_t^1 P_\ell'(t/r) f(r)\,\frac{dr}{r},\qquad
f(t)=g(t)+\int_t^1 P_\ell'(r/t) g(r)\,\frac{dr}{t}. \tag{4}
$$

Here is a verification of the inverse. In the variable $-\log t$ the
forward convolution kernel is $H(u)=P_\ell'(e^{-u})$ and the inverse correction
is $J(u)=e^u P_\ell'(e^u)$. If hats denote Laplace transforms, then
$\widehat J(z)=-\widehat H(1-z)$ as rational functions by expanding the
polynomial. Integration by parts gives, for $s=z-1$ large,

$$
1-\widehat H(z)=s\int_0^1 x^{s-1}P_\ell(x)\,dx
=\prod_{j=\ell-1,\ell-3,\ldots\ge0}\frac{s-j}{s+j+1}.
$$

For the product, Rodrigues' formula and $\ell$ integrations by parts give
the integral as $\prod_{i=1}^\ell(s-i)\,B((s-\ell)/2,\ell+1)/
(2^{\ell+1}\ell!)$. Cancel the factors using the integer beta recurrence.
Reflection $s\mapsto-1-s$ inverts every factor. Thus
$(1-\widehat H)(1+\widehat J)=1$ on a right half-plane.
Laplace uniqueness gives the convolution identity, which restricts to
every finite interval by causality.

### A second proof of the rational identity, with Lean interface

In [LegendreSymbol.lean](LegendreSymbol.lean) represent a polynomial by
pairs $(k,c_k)$ in descending order. The formal symbol is
$S_p(s)=s\sum c_k/(s+k)$. The correction is $C_p(s)=\sum k c_k/(s+k)$,
so $C_p(z-1)=\widehat H(z)$ and $C_p(-z)=-\widehat J(z)$.
For $D=x\,d/dx$, the recurrence used is

$
(D-d)P_d=(D+d-1)P_{d-2},\qquad P_d(1)=P_{d-2}(1)=1.
$

To check the input from Rodrigues, the coefficient at $k=d-2j$ is
$(-1)^j (2d-2j)!/[2^d j!(d-j)!k!]$. For $j\ge1$ its ratio to the
coefficient at the same power in $P_{d-2}$ is $-(2d-2j-1)/(2j)$,
as required. The leading term vanishes under $D-d$. Start from $1,x$.
For $\operatorname{Re}z>d+1$ all denominators at both arguments are nonzero.

Lean proves that each such step multiplies the symbol by
$(s+1-d)/(s+d)$ in cross-multiplied form and that on any such chain
$(1-C_p(s))(1-C_p(-1-s))=1$. The derivation of the coefficient input
above and the identification with the Laplace transforms are written.
The Lean proof uses only Std and works over a field with the indicated
nonvanishing conditions.

For $x\ge1$, the Taylor coefficients of $P_\ell$ at one are nonnegative
by Rodrigues' formula. The Laplace integral for Legendre polynomials gives
$P_L(x)\le\exp(L\operatorname{arcosh}x)$ and the Taylor coefficients
increase with degree. In particular
$\int_t^1\max_{\ell\le L}|P_\ell'(r/t)|\,dr/t=P_L(1/t)-1$.

## One weight for the whole iteration

Write $\|v\|_\lambda=\sup_{1-h\le t\le1}e^{-\lambda(1-t)}\|v(t)\|_2$.
In (4) the inverse correction costs at most
$\int_t^1 e^{-\lambda(r-t)}\,dP_L(r/t)$ by Minkowski and the derivative
comparison. Since $\operatorname{arcosh}(r/t)\le2\sqrt{r-t}$, we have

$$
e^{-\lambda(r-t)}P_L(r/t)
\le e^{2L^2/\lambda}e^{-\lambda(r-t)/2}.
$$

Integrating by parts, the lower endpoint cancels the identity term, the
upper endpoint costs at most $e^{2L^2/\lambda}$ and the integral costs
at most twice that amount. Thus (3) and (4) imply

$$
\|\Pi_L f\|_\lambda
\le \frac{3C_N e^{2L^2/\lambda}}{\lambda}
\big(\|\Pi_{L+d}f\|_\lambda+d^{-N} M(h)\big). \tag{5}
$$

Fix $A,m$. Put $T=\log(1/h)$, $B=8(A+1)^2$, $\lambda=BT/h$,
$d=\lceil h^{-1/2}\rceil$, $L_j=\lfloor AT/\sqrt h\rfloor+jd$.
Choose a fixed integer $n>2(B+m)$ and $N>2(B+m)$.
For sufficiently small $h$ all $j\le n$ satisfy $L_j\le(A+1)T/\sqrt h$.
The coefficient in (5) is at most $3C_N h^{3/4}/(BT)\le\sqrt h$.
Set $X_j=\|\Pi_{L_j} f\|_\lambda$. Then $X_n\le M(h)$ and
$X_j\le\sqrt h X_{j+1}+h^{N/2} M(h)$ for $j<n$.
For $\sqrt h\le1/2$ this yields

$$
\max_{1-h\le r\le1}\|\Pi_{L_0}p_r\|_2
\le 2 h^{-B} X_0
\le 2 h^{-B}(h^{n/2}+2h^{N/2}) M(h).
$$

This proves (1). Each requested power uses only finitely many derivatives
of the weight. The constants need no uniform bound as $m$ increases.

## Scope and remaining difficulty

In SpectralShell.lean, exponent_budget proves the square completion,
cutoff_iteration and shell_escape prove the finite recurrence and removal
of the weight given the displayed bounds, and record_energy proves the
energy inequality given the orthogonal split and spectral gap.
The scattering transfer, harmonic analysis, integral estimates and parameter
selection above are written proofs. No priority claim is made.

Even (1) is compatible with smooth functions. Take disjoint radial bumps
$\chi(2^j(1-r))$ with $\chi$ supported strictly inside $(1,3/2)$,
multiply each by $e^{-4^j}$ and a real unit spherical harmonic of degree
$2^j$, and sum for $j\ge2$. Every derivative extends by zero at radius one
by polynomial growth of each fixed derivative of the harmonics. On a shell
of width $h$ each contributing degree exceeds $1/h$, so the projected
profile in (1) vanishes for small $h$. This example has no demonstrated
equal-data property. A full proof still needs to control the high degrees
that survive (5), or to show a further incompatibility with the wave kernel.
