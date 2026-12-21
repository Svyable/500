# Two restrictions on equal-data differences

Write $p=q_2-q_1$ for real smooth compactly supported potentials with equal
backscattering amplitudes at all positive frequencies and in all directions.
These are written arguments, with the Lean boundary specified below.
Neither argument proves unconditional uniqueness.

## 1. The distorted waves detect the outer radius

Let $p\ne0$, let $R$ be its outer support radius about any fixed origin and
take normalized spherical measure in $\omega$. Put
$u_i(x,\omega)=\psi_i(x,i\kappa,-\omega)$ in the convention of
[SpectralShell.md](SpectralShell.md). The incident wave is
$e^{\kappa x\cdot\omega}$. Then for sufficiently large $\kappa$,

$$
E_\kappa(\omega)=\int p u_1^2\,dx>0,\qquad
\lim_{\kappa\to\infty}\frac{\log\int E_\kappa\,d\omega}{2\kappa}=R. \tag{1}
$$

The same statement holds with $-p,u_2$ in place of $p,u_1$.

**Proof.** The analytic continuation in the linked note gives
$\int p u_1u_2=0$. On a ball of diameter $D$ containing both supports,
conjugating the Yukawa integral equation by the incident wave gives a
kernel bounded in absolute value by

$$
\|q_i\|_\infty\frac{\exp[-\kappa(|y-x|-(y-x)\cdot\omega)]}{4\pi|y-x|}.
$$

Its row integral is at most $\|q_i\|_\infty\int_0^D
(1-e^{-2\kappa r})/(2\kappa)\,dr$. Thus the real solutions satisfy
$u_i=e^{\kappa x\cdot\omega}(1+O(1/\kappa))$ uniformly on the ball.
This proves the upper exponential bound.

Let $B$ be the real quadratic form of $-\Delta+\kappa^2+q_2$ with its
associated symmetric bilinear form. It is coercive for large $\kappa$.
The incident parts cancel in $w=u_1-u_2$, which belongs to $H^1$ by the
Yukawa representation with compact sources. The subtracted equation is
$(-\Delta+\kappa^2+q_2)w=p u_1$. Hence

$$
E_\kappa=\int p u_1 w=B(w,w),\qquad
0\le E_\kappa-2t\int p u_1\phi+t^2 B(\phi,\phi)
$$

for every real $t$ and smooth compactly supported $\phi$, by testing
$w-t\phi$ in the quadratic form. The source is nonzero, so this is strict
positivity of $E_\kappa$ even when $p$ changes sign.

For any $0<a<R$, choose a small open patch where $p$ has fixed strict
sign and $x\cdot\omega>a$ for a fixed open set of directions. Take one
nonzero smooth test supported there with $p\phi\ge0$. The average of
$L=\int p u_1\phi$ is at least $c_a e^{\kappa a}$ because all directions
contribute nonnegatively. Averaging the test inequality before optimizing
$t$ gives $(\int L)^2\le B(\phi,\phi)\int E_\kappa$. Since
$B(\phi,\phi)=O(\kappa^2)$, the lower rate is at least $a$. Let $a$ tend
to $R$. This proves (1).

### Exterior rigidity without an angular derivative bound

Suppose for $|x|>r_0\ge0$ the first potential is radial and the spherical
mean of $p$ is nonpositive at each such radius. Then $p=0$ outside $r_0$.
For a radial first potential and zero spherical mean difference at all
radii this gives equality everywhere. The conclusion also works with
invariance under a compact subgroup of rotations and nonpositive orbit
averages, using normalized Haar measure.

Indeed suppose $R>r_0$. Average $q_1$ under the group to obtain $q_*$,
unchanged outside $r_0$. Its wave $u_*$ has group-invariant directional
mean square by covariance. Thus $\int\!\int p u_*^2\,dx\,d\omega$
is bounded above by $C e^{2\kappa r_0}$, since the exterior contribution
is nonpositive. The difference $u_1-u_*$ is the decaying resolvent of
$-\Delta+\kappa^2+q_1$ applied to $(q_*-q_1)u_*$. Its $L^2$ norm is at most
$C\kappa^{-2}e^{\kappa r_0}$ by coercivity and the uniform incident bound.
On the support of $p$, the $L^2$ norm of $u_1+u_*$ is at most
$C e^{\kappa R}$. Cauchy-Schwarz now bounds the averaged $E_\kappa$ above by
$C(e^{2\kappa r_0}+\kappa^{-2}e^{\kappa(R+r_0)})$, contradicting (1).

This uses the dependence on the actual potentials twice, in the direction
of the coercive difference equation and in the comparison with the
symmetrized background. A freely chosen smooth cap weight need not obey it.

## 2. Every fixed multiple of the weighted cutoff escapes

Here the common background can be arbitrary. Normalize $R=1$. Use the
Mellin norm
$\|p\|_\lambda^2=\int_0^1 r^{2\lambda+4}\|p_r\|_2^2\,dr/r$.
For every fixed $A>0$ and $m\ge1$, with
$L=\lfloor A\sqrt{\lambda\log\lambda}\rfloor$, one has

$$
\|\Pi_L p\|_\lambda\le C_{A,m}\lambda^{-m}\|p\|_\lambda. \tag{2}
$$

The gain over [WeightedRecords.md](WeightedRecords.md) is the arbitrary
constant in the cutoff, here in a weighted integral norm. Keep the signed
angular multiplier on **both** sides before division.

### Exact transformed identity

Write $s=\lambda+i\xi$, $z=\nu\cdot\omega$ and
$T_s f(\omega)=(s/2\pi)\int_{z>0}z^{s-1}f(\nu)\,d\nu$ with ordinary
surface area. For a two-variable weight $b$, write $T_s[b]$ for insertion
of $b(\nu,\omega)$ in this integral. Multiply the cap identity of
SpectralShell.md by $s t^{s-1}/(2\pi)$ and integrate in $t>0$.
The plane delta gives $(rz)^{s-1}$ for $z>0$. On the right use $t=rzu$.
With $P_s=\int_0^1 r^{s+2}p_r\,dr/r$ this yields

$$
T_s P_s=\int_0^1 u^{s-1}\int_0^1
 r^{s+2} T_s[b_{r,u}]p_r\,\frac{dr}{r}\,du,\qquad
 b_{r,u}(\nu,\omega)=rz\,k(r\nu,rzu,\omega). \tag{3}
$$

All changes are absolutely convergent for $\lambda>1$ at fixed $\xi$.
The wave tails are smooth up to the front on this compact region.
Extending them smoothly across the front as in SpectralShell.md gives
uniformly smooth angular weights on the product of spheres, including at
$z=0$. No decay estimate for a time derivative of the kernel is needed.

### Relative multiplier bound

The degree $l$ multiplier $M_l(s)$ of $T_s$ is
$s\int_0^1 z^{s-1}P_l(z)\,dz$, where $P_l$ here denotes a Legendre polynomial.
Use the rational product in SpectralShell.md. For $a_l=|M_l|^2$,

$$
a_0=1,\quad a_1=u_0,\quad a_{l+2}=u_{l+1}a_l,\qquad
u_j=\frac{(\lambda-j)^2+\xi^2}{(\lambda+j+1)^2+\xi^2}.
$$

Thus $a_l\le1$ always. Up to degree $N<\lambda/2$ the factors are
nonincreasing and $1-u_j\le 6(N+1)/\lambda=:\delta$ for $j<N$.
Induction interlaces the parities, $u_j a_j\le a_{j+1}\le a_j$.
Consequently $a_l\ge(1-\delta)^N$ through $N$. For
$N\le(A+2)\sqrt{\lambda\log\lambda}$ the inverse norm there is at most
$\lambda^{C_A}$ for large $\lambda$, by $\log(1-\delta)\ge-2\delta$.
More importantly for $|j-l|\le d=\lfloor\lambda^{1/4}\rfloor$ within
this band we have $a_j\le 2a_l$, since $d\delta\le1/2$ eventually.
All estimates are uniform on the vertical line.

### Summing the angular couplings

Expand $b_{r,u}$ into orthonormal spherical harmonics
$\sum c_{ab}(r,u)Y_a(\nu)Y_b(\omega)$, using a real basis with degree
indices $i=\deg a$, $j=\deg b$. Repeated integration by parts with
$1-\Delta_\nu-\Delta_\omega$ gives
$\sup_{r,u}|c_{ab}|\le C_K(1+i+j)^{-K}$ for every $K$.
The harmonic sup norms are $O(\sqrt{1+i})$ and $O(\sqrt{1+j})$ by the
addition formula. These bounds allow arbitrary polynomial factors in
the absolutely convergent sum, including the multiplicities.

For each term place $c_{ab}$ inside the radial Mellin transform, before
the angular operators. With $D_s$ the diagonal inverse through output
degree $L$ and zero above, the remaining operator is

$$
D_s\,Y_b\, T_s\,Y_a
$$

where harmonics act by multiplication. For $i+j\le d$, an output degree
$l\le L$ only sees intermediate degrees $k$ with $|k-l|\le j$, and input
degrees at most $L+d$, by polynomial degree and adjoint orthogonality.
Each intermediate-to-output block after division costs at most
$\sqrt2\|Y_b\|_\infty$ by the relative bound. Group by $k-l$. For a fixed
shift the input blocks are orthogonal and so are the outputs. Summing the
$2j+1$ shifts and multiplying by $\|Y_a\|_\infty$ therefore suffices.
For $i+j>d$ use the crude $\lambda^{C_A}\|Y_b\|_\infty\|Y_a\|_\infty$
bound. The tail after summation is $O_{A,H}(\lambda^{-H})$ for any $H$.

Now take $L^2(d\xi/(2\pi))$ norms. Mellin Plancherel is Fourier Plancherel
in $\log r$, extending by zero for $r>1$. For each coefficient it bounds
the transformed input by $\sup_r|c_{ab}(r,u)|$ times the corresponding
weighted norm of $p$. Minkowski in $u$ supplies $\int_0^1 u^{\lambda-1}
du=1/\lambda$. Hence

$$
\|\Pi_L p\|_\lambda\le C_{A,H}\lambda^{-1}
(\|\Pi_{L+d}p\|_\lambda+\lambda^{-H}\|p\|_\lambda).
$$

Iterate $m$ times with $H=m$, increasing the cutoff by $d$ each time.
All required degrees, including intermediate ones, stay within $N$ chosen
with the extra slack above. This proves (2).

### Exclusion of the previous family

Use the exact blocks $w_j=1/(j b_j)$, $a_j=\sum_{k>j} w_k$,
$\ell_j=\lceil\sqrt{B2^j j^2 b_j}\rceil$ of WeightedRecords.md, with
$\log b_j=O(j)$. Set $\lambda=2^j/(16w_j)$. Then
$\ell_j^2\le C_B\lambda\log\lambda$, and all preceding degrees are smaller.
Fix $A$ large enough to cover these degrees. We show they carry almost
the full weighted norm along this sequence.

Write $r_*=1-a_j$, the outer radius of the interval of block $j$.
On a fixed positive fraction of that interval around its midpoint,
$\chi\ge1/2$. There $r\ge r_*-w_j$ and, for large $j$,
$\log(r_*/r)\le 2w_j$. This gives the lower bound
$c\sqrt{w_j}\,r_*^{\lambda+1}\exp(-5\,2^j/4)$ for the norm of block $j$ since $f=r p_r$. For block $j+t$, $t\ge1$, the depth decreases by
at most $t w_j$ relative to $a_j$ because widths decrease.
Its norm is at most
$C\sqrt{w_j}\,r_*^{\lambda+1}\exp[-(2^t-t/4)2^j]$ for large $j$,
using $\log(r/r_*)\le 2t w_j$ and $f=r p_r$.
Since $2^t-t/4\ge 7/4+(t-1)$, the sum of all later norms is negligible.
Orthogonality or disjoint supports now give
$\|\Pi_L p\|_\lambda/\|p\|_\lambda\to1$, contradicting (2).

The argument allows arbitrary choices of real unit harmonics within each
specified degree. It uses neither a sign of the potential difference nor
a symmetry of the background. A faster growing sequence of degrees can
evade this particular cutoff. No equal-data pair follows from evasion.

## Formal scope

[WaveTest.lean](WaveTest.lean) proves positivity from the variational test,
the mixed-integral subtraction, the averaged strict inequality by Fubini
and the quantitative lower bound from a common spatial test. It also
proves interlacing for the two-parity recurrence and the short-shift
comparison from the one-step bounds. The Schrödinger and wave equations,
the analytic continuation, coercivity, the harmonic and Mellin transforms,
the multiplier estimates supplying the recurrence hypotheses and the
asymptotic consequences are written arguments. No priority claim is made.
