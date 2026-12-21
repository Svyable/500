# A series test at weighted angular maxima

Assume the smooth real equal-data setting and the normalization of
[SpectralShell.md](SpectralShell.md). Suppose the difference $p$ is nonzero.
Write $F(r)=\|p(r\,\cdot)\|_2$, $G(r)=\|\nabla_S p(r\,\cdot)\|_2$,
$H(r)=rF(r)$ on $[1/2,1]$. Choose $C>e\max H$ and put
$S(r)=\log(C/H(r))$ where $H>0$. Write $J(S)=\lceil\log_2 S\rceil$.

**Written uniqueness criterion.** Let $b_j\ge1$ be nondecreasing, $j\ge1$,
with $\sum_{j\ge1}1/(j b_j)=\infty$. If near the outer support sphere

$$
(G/F)^2 \le K S J(S)^2 b_{J(S)} \tag{A}
$$

at positive outer records of $F$, the data force equality. Only records
selected by the dyadic weights below are needed. Examples include $b_j=1$
and $b_j=1+\log j$. No lower bound on how fast the amplitude vanishes is
required. The convention is to test a proposed nonzero difference at its
own support radius.

## Keeping the radial weight

Set $f(r)=r p(r\,\cdot)$, $\|v\|_\lambda=\sup_{1/2\le t\le1}
e^{-\lambda(1-t)}\|v(t)\|_2$, and $M_\lambda=\|f\|_\lambda$.
Use (3) and (4) of the linked note on this fixed annulus. Their constants
are uniform down to $t=1/2$ since all factors $1/t$ are bounded by two.
For the full-input error in (3) use

$$
e^{-\lambda(1-t)}\int_t^1 H(r)\,dr
\le M_\lambda\int_t^1 e^{-\lambda(r-t)}\,dr \le M_\lambda/\lambda.
$$

Thus (5) holds with $M_\lambda$ in place of the unweighted maximum.
In particular for $L=\lfloor\sqrt{\lambda\log\lambda}/4\rfloor$ and every
fixed integer $m\ge1$,

$$
\|\Pi_L f\|_\lambda\le C_m\lambda^{-m} M_\lambda. \tag{B}
$$

Indeed take $d=\lceil\sqrt\lambda\rceil$, $2m+2$ steps and $N=2m+2$.
All cutoffs through the last are eventually at most
$\sqrt{\lambda\log\lambda}/2$. The factor in (5) is then at most
$3C_N/\sqrt\lambda$. The last norm is bounded by $M_\lambda$.
The finite geometric sum of leakage terms is bounded by $2d^{-N}M_\lambda$
for sufficiently large $\lambda$. No removal of the exponential weight occurs.

Take any maximizer $r_\lambda$ of the weighted amplitude. It exists by
continuity, has positive amplitude, and tends to one by comparison with
any fixed positive point closer to one than a proposed limit below one.
Since $r e^{-\lambda(1-r)}$ is strictly increasing, this is an outer
record of $F$. At this point (B) bounds the low fraction by $1/2$ for large
$\lambda$. Orthogonality and the spherical eigenvalues imply

$$
(G/F)^2(r_\lambda) \ge \tfrac34 (L+1)(L+2)
\ge \tfrac{3}{64}\lambda\log\lambda. \tag{C}
$$

## The comparison between scales

Take $\lambda_n=\lambda_0 2^n$ with $\lambda_0$ sufficiently large.
Set $h_n=1-r_{\lambda_n}$, $S_n=S(r_{\lambda_n})$, $D_n=S_n/\lambda_n$.
These records minimize $S(r)+\lambda_n(1-r)$. Testing the previous minimizer
at twice the penalty gives

$$
D_{n+1}+h_{n+1}\le D_n/2+h_n,\qquad
\sum_{n<N}D_n\le 2(D_0+h_0). \tag{D}
$$

This holds through ties and jumps in the maximizing radius. In particular
$S_n\le (D_0+h_0)\lambda_n$, hence $J(S_n)\le n+c$ for a fixed positive
integer $c$. Combining (A) and (C) gives, for large $n$,

$$
D_n\ \gtrsim\ \frac{n+1}{(n+c)^2 b_{n+c}}
\ \gtrsim\ \frac1{(n+c)b_{n+c}} .
$$

This contradicts (D). In particular the earlier example of disjoint bumps
with amplitude $e^{-4^j}$ and degree $2^j$ cannot be an equal-data difference.
It has $(G/F)^2=O(S)$ everywhere positive, despite escaping every fixed
multiple of the previous shell cutoff.

## Testing the converse of the projection argument

For each nondecreasing $b_j\ge1$ with $\log b_j=O(j)$ and
$\sum 1/(j b_j)<\infty$, there are smooth nonzero profiles satisfying both
(A) and (B). This shows a limitation of these estimates. It does **not**
produce identical data.

Take $w_j=1/(j b_j)$, $a_j=\sum_{k>j}w_k$, starting at an index so large
that all intervals $[a_j,a_j+w_j]$ lie inside $[0,1/2]$.
In depth $h=1-r$ put

$$
f(1-h)=\sum_j e^{-2^j}\chi((h-a_j)/w_j)\,Y_{\ell_j},\qquad
\ell_j=\left\lceil\sqrt{B 2^j j^2 b_j}\right\rceil .
$$

Here $\chi$ is a nonnegative smooth bump supported inside $(1/4,3/4)$
with maximum one at $1/2$, and $Y_\ell$ is a real unit harmonic.
Take $p_r=f(r)/r$ on the annulus and zero elsewhere. Every fixed derivative
of the rescaled bump and the harmonic grows at most exponentially in $j$
by the growth assumption and sphere Sobolev estimates. The factor
$e^{-2^j}$ gives uniform convergence of every derivative, including at
the accumulation sphere. With $C=e$ one has $S\ge 2^j$ on block $j$,
so (A) follows from $\ell_j(\ell_j+1)=O(2^j j^2 b_j)$.

To verify (B), choose a constant $T$ so large that
$\log(16\,2^j j b_j)\le T j$ throughout the construction, and fix $B>T$.
A visible block $\ell_j\le L$ must satisfy $\lambda>16\,2^j j b_j$,
by monotonicity of $\lambda\log\lambda$ for $\lambda>1$.
Compare it to the peak of block $j+1$, shallower by at least $w_j/4$.
Its weighted norm relative to $M_\lambda$ is at most

$$
\exp(2^j-\lambda w_j/4)\le \exp(-3\lambda w_j/16).
$$

Visibility implies $j=O(\log\lambda)$. If $j\ge\delta\log\lambda$
then $\lambda w_j>16\,2^j\ge16\lambda^{\delta\log2}$.
For smaller $j$, use $j b_j\le e^{Tj}$ and take $\delta=1/(2T)$ to get
$\lambda w_j\ge\sqrt\lambda$. Thus the bound is smaller than every inverse
power uniformly over visible blocks. Disjoint supports give (B) directly.
These profiles also pass the previous unweighted shell test, since a
contributing block has shell width at least $w_j/4$ and
$\ell_j\sqrt{w_j/4}\ge\sqrt{B 2^j j}/2$, whereas $\log(4/w_j)=O(j)$.

## Formal boundary

In SpectralShell.lean, compare_minimizers derives the adjacent inequality
from optimality and record_budget proves (D). escape_charge combines it with the normalized spectral split
for every divergent nonnegative charge sequence. harmonic_block,
harmonic_unbounded and harmonic_escape discharge the harmonic case.
Use low and tail fractions at the record and divide $G/F$ by
$\sqrt{(L+1)(L+2)}$ for the normalized angular variable. The Lean conclusion
says its square exceeds $K(n+1)D_n$ somewhere for every fixed $K\ge0$,
contradicting the upper bound obtained from (A) with $b=1$.
The transfer, the passage to these variables, and the construction are
written mathematics. To settle the original problem one still has to
exclude the faster angular growth using the actual wave kernel or exhibit
a pair solving the scattering identity.
