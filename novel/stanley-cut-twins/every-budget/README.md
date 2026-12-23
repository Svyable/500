# A unit difference at every cut budget and every sufficiently large order

**Theorem.** For every integer $m\ge2$ and every integer
$n\ge N(m)$ there are two trees on $n$ vertices of maximum degree at most
seven with equal restricted $U_m$. At exactly $m+1$ cuts one component-size
partition occurs **once more** in the first tree. Thus they are nonisomorphic
and $U_{m+1}$ separates them even modulo every integer greater than one.

Put $k=m+2$ and take the power of two $d$ with $2d\le k<4d$. Then
$$
3N(m)+2=
\begin{cases}
9kd-10d^2 & k\le3d,\\
15kd-28d^2 & k\ge3d.
\end{cases}
\qquad N(m)\le \frac{27}{40}(m+2)^2-\frac23.
$$

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $N(m)$ | 10 | 16 | 22 | 32 | 42 | 54 | 66 | 170 |
| Proposed minimum | 10 | 16 | 22 | 34 | 46 | 70 | 94 | 766 |

Consequently [Aliste-Prieto, de Mier and Zamora, Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11)
fails at **every** $m\ge5$. This consequence is not new:
[Ali Romman](https://github.com/aliromman/math/pull/7) proved it in Lean on 26 November
2026, with the same pairs at $m=5,6,7,8$ and $\Phi(m)\le3(m+1)^2$. What is added here is
the explicit threshold for every $m$, the unit gap, degree at most seven and every larger
order. The bridge construction follows their Theorem 12.
The 11-vertex seed and the 32- and 42-vertex cases come from
[Svyable/500 #307](https://github.com/Svyable/500/pull/307).
See also the [quadratic determinant tower](https://github.com/Svyable/500/pull/309).
Here the new steps relative to those constructions are balanced mixing at
every level, a surviving unit coefficient and extension to every larger order.
No minimality, historical priority or unrestricted Stanley claim.

This is the lead Conjecture 15 package in this repository; the subcubic
quadratic tower in #309 is a retained specialization (degree at most
three, m >= 13), not a competing lead. Ashton William Allen's unreviewed
November 2026 large-k refutation (189,905 vertices at k = 30, and
Phi(k) = O(k^4 (log k)^2)) is earlier for large k and is credited in
[AUDIT.md](AUDIT.md), which records the full reconciliation matrix and
the exact wall (no Mathlib `SimpleGraph` equivalence theorem).

## Rooted invariant

For each edge subset deleted, record $t$ per deletion, $z^{s-1}$ for
the root component of size $s$, and $x_j$ per other component of size $j$.
Sum over subsets. Identifying roots multiplies these polynomials.
Closing a root applies $H(z^{s-1})=x_s$ linearly over the other variables.
On a tree, the coefficient of $t^i$ after closing counts precisely the
ordinary partitions into $i+1$ components with multiplicity.

For index $k\ge2$ construct a rooted pair of order $f(k)$ whose difference
starts at degree $k-1$ in $t$. In this first nonzero coefficient let $R$
be the largest root size. Among terms with root size $R$, take the largest
detached monomial in lexicographic order of exponents, largest sizes first.
It has coefficient $+1$. Write $M$ for the largest detached size anywhere
in the first coefficient.

Brackets list root children, $L=[]$ and $P=[L]$. The seeds are

| $k$ | first | second | $f$ | $R$ | $M$ | leading detached sizes |
|---|---|---|---:|---:|---:|---|
| 2 | $[L,L]$ | $[P]$ | 3 | 2 | 2 | 1 |
| 3 | $[L,L,[P]]$ | $[P,[L,L]]$ | 6 | 2 | 3 | 1,3 |
| 4 | $[[L,L,L,L],[P,P]]$ | $[[L,L,P],[L,L,P]]$ | 11 | 6 | 5 | 1,1,3 |

These finite entries follow by enumerating subsets of at most $k-1$ edges
as in check.py. For index 3 the entire first difference is
$x_3(zx_1-x_2)$. At index 4 the root-size-six part is
$z^5(x_1^2x_3-x_1x_2^2)$.

## The coefficient that survives closing

Use indices $i=\lfloor k/2\rfloor,j=k-i$ for $k\ge4$.
Let $a,b$ and $c,d'$ denote the two pairs of polynomials, with first
differences $U,V$ (coefficients only). Put $h=f(i)+f(j)-1$.

**Claim.** $H(UV)$ has a lexicographically largest monomial with coefficient
$+1$. Its parts are the two leading detached lists together with
$R_i+R_j-1$.

Indeed if $R_i+R_j-1>\max(M_i,M_j)$ this new largest part forces
both maximal roots. Lexicographic order is multiplicative, so the two
leading coefficients multiply. For $k=4$ the inequality holds. For
$k=5,6$ first factor out the fixed $x_3$ from each index-3 input.
All remaining detached sizes are at most two, below the new part three.
For $k=7$ the new part is seven, exceeding five. For larger $k$ both
indices are at least four and satisfy $R>M$ by the induction below.

## Two ways to join the same halves

Compare $ac\mid bd'$ with $ad'\mid bc$. Each half identifies roots.
For the rooted step attach both halves to a fresh root by two edges.
A child contributes $J(p)=zp+tH(p)$ according as its edge stays or goes.
For the ordinary step join the halves directly by one edge.

Here is the cancellation in detail. For bilinear $B$ the expression
$B(ac,bd')-B(ad',bc)$ is linear in each of the four inputs and vanishes
when $c=d'$, and also when $a=b$ if $B$ is symmetric. Thus for symmetric
$B$ replace $a,c$ by $a-b,c-d'$ without changing it. Both edges kept
cancel identically by commutativity. In the rooted step one edge deleted
uses $B(p,q)=z(pH(q)+qH(p))$ and two use $H(p)H(q)$, with factors
$t,t^2$ respectively. Hence nothing survives before grade $k-1$.
At that grade only the one-edge term contributes, with $a,c$ replaced by
$U,V$ and $b,d'$ by $b_0=z^{f(i)-1},d_0=z^{f(j)-1}$. This gives
$$
z^h H(UV)+z UV x_h
-z U d_0 H(b_0 V)-z b_0 V H(U d_0).
$$
Only the first summand reaches root size $h+1$, since each of $U,V$
has positive detached mass. All detached sizes are at most $h$.
This proves the invariant with $R=h+1>M$ for $k\ge5$ using the claim.
The same computation works for the fresh-root join at $k=4$, used only
for padding. Root degrees of inputs are at most three, so a half-root
has degree at most seven after joining. Seed internal degrees are at most five.

For the direct bridge, keeping it contributes $H(zabcd')$ on both sides.
Deleting it uses $tH(p)H(q)$. At grade $k-1$ the difference is
$$
x_h H(UV)-H(Ud_0)H(b_0V).
$$
The second product has no part $h$ since both factors have detached mass
before closing and each comes from a half of order $h$. Hence the part
$h$ together with the claimed list has difference $+1$.

This proves the threshold case $N(m)=2h$. For $n=2h+1+\ell$ with
$\ell\ge0$, use the fresh root and attach a path adding $\ell$ vertices.
Any deletion in the path leaves a lower grade on the rooted pair and
cancels. With the path intact, closing gives a unique largest possible
part $h+1+\ell$ from the maximal root, larger than every detached part.
The same list with that part has difference $+1$.

## Counting

For $k\ge5$, $f(k)=2f(i)+2f(j)-1$ and $N(k-2)=f(k)-1$.
The latter also holds at four by direct count. Thus $g=3f-1$ satisfies
$g(k)=2g(i)+2g(j)$ with initial values $8,17,32$.
Linearly interpolate these values on $[2,4]$ and dilate the argument by
$d$ and the values by $d^2$. This gives exactly the two formulas above.
Indeed for $d\ge2$ the two children lie in the same closed linear interval
at scale $d/2$ since the breakpoints are integers and the children round
$k/2$ down and up. Their average value equals the interpolant at $k/2$,
and multiplying by four proves the recurrence. The endpoint values agree.

Dividing by $3k^2$, the two expressions are $3u-10u^2/3$ and
$5u-28u^2/3$ for $u=d/k$. Completing squares bounds these by $27/40$
and $75/112$ respectively. Finally the proposed minimum plus two is
$6\cdot2^{m/2}$ for even $m$ and $9\cdot2^{(m-1)/2}$ for odd $m$.
It exceeds $27(m+2)^2/40+4/3$ at five and six and doubles every two
steps, while the latter grows by a factor less than two for $m\ge5$.

## Replay

Run `python3 check.py` with assertions enabled. The independent tree recursion
tracks each child edge kept and deleted and checks total counts against
binomial coefficients. It tests complete ordinary decks through the first
unequal grade for budgets 2–8, plus 1, 2 and 5 added vertices at budgets
2–6, and arithmetic through 4096.

## Lean verification and registration files

[Challenge.lean](Challenge.lean) puts the statement definitions first.
[Solution.lean](Solution.lean) proves the result from Lean core. The formal
representation uses the inductive presentation of ordinary trees by joining
roots and adding edges. Each deleted edge is represented by one Boolean.
See [AUDIT.md](AUDIT.md) for the dictionary, earlier results, priority caveats
and the limits of the representation.

* `UnitGap.uniform_refutation` supplies a smaller pair at every budget from five.
* `UnitGap.unit_coefficient` gives the threshold formula, quadratic inequality
  and a pair at every order above or equal to the threshold.
* `UnitGap.once` checks that every mask occurs with multiplicity one.

From this directory run `bash verify.sh`, then `lake comparator` on a Linux
host with bubblewrap. The optional Python replay uses only the standard
library. The metadata and Comparator configuration are for review.
Registration and publication require separate decisions.
