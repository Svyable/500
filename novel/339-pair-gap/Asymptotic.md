# The limiting density of the pair relaxation

**Written argument.** The finite rank-56 theorem in [Gap.lean](Gap.lean)
is independent of this note. The Lean proof covers the feasible point
for an arbitrary boundary. The probability argument here has not been
formalized.

Let $n=3r+1$ and let $L_r$ be the optimum in
[Bence-Muk, Question 6.2](https://arxiv.org/pdf/2612.17085v1).
Then

$$
\lim_{r\to\infty}\frac{L_r}{\binom{3r+1}{r}}=\frac23,
\qquad
\lim_{r\to\infty}\frac{L_r}{U(3r+1,r)}=\frac65.
$$

The upper bound follows by choosing a uniform random permutation
and taking three successive blocks of length $r$. Each is a uniform
$r$-set, and their three weights sum to at most two by (M).

For the lower bound, fix $0<\varepsilon<1/3$. We will choose a **fixed
finite window** of prefix lengths before taking $r$ to infinity. First
use independent Bernoulli variables $B_i$ of mean $1/3$. Write

$$
H_t=\sum_{i=1}^t B_i,\qquad
Z_t=3H_t-t,\qquad
a_t=\sqrt{4t\log\log t}\quad(t\ge3).
$$

The increments of $Z$ are centered with variance two. The
[law of the iterated logarithm, Theorem 4.10](https://www.math.chalmers.se/Stat/Grundutb/GU/MSF200/S18/LectureNotesExpanded.pdf)
applied to the increments divided by $\sqrt 2$ gives almost surely

$$
\limsup Z_t/a_t=1,\qquad \liminf Z_t/a_t=-1.
$$

Choose a deterministic $m\ge3$ large enough that with probability
at least $1-\varepsilon$, $Z_t>-3a_t/2$ for every $t\ge m$.
This follows by continuity from below since the eventual lower bound
holds almost surely. For this fixed $m$, choose $M\ge m$ large enough
that with probability at least $1-\varepsilon$, some $m\le t\le M$
has $Z_t\ge3a_t/4$. The upper crossings occur infinitely often almost
surely.

Set $b(t)=\lceil(t+3a_t/4)/3\rceil$ on this window and $b(t)=t+1$
elsewhere. Outside the window the lower test is automatic. Inside,
$Z_t>-3a_t/2$ gives $H_t>t-2b(t)$, and an upper crossing gives
$H_t\ge b(t)$ by integrality. Hence with probability at least
$1-2\varepsilon$ the two window tests hold, earning weight $2/3$
under the rule in [the proof](README.md). The joint event used here
requires the lower test only through $M$.

Now take a uniform $r$-set of the $3r+1$ vertices. For any prescribed
membership string on the first $M$ vertices with $s$ ones, its
probability is

$$
\frac{\binom{3r+1-M}{r-s}}{\binom{3r+1}{r}}
=\frac{(r)_s(2r+1)_{M-s}}{(3r+1)_M}
\longrightarrow (1/3)^s(2/3)^{M-s},
$$

where the parentheses denote falling factorials. Summing over the
finitely many successful strings transfers the probability bound in
the limit. Theorem `feasible` applies to this boundary at each rank.
The limiting lower density is therefore at least
$(2/3)(1-2\varepsilon)$. Letting $\varepsilon$ decrease to zero proves
the first limit. For the second, divide by the two-star density

$$
1-\frac{(2r+1)2r}{(3r+1)3r}\longrightarrow\frac59.
$$

Thus a proof by this LP alone would have to overcome a relative
excess tending to 20%. The claim concerns the fractional relaxation
only and gives no counterexample to the integral matching conjecture.
