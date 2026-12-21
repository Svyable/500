# Erdős 327: do the extremal densities converge?

**Written result, pending independent review.** For each fixed positive integer
$k$, let $f_k(N)$ be the maximum size of a subset of $[1,N]$ containing no
distinct $x,y$ with $x+y\mid kxy$. Then $f_k(N)/N$ has a limit.
We give an infimum formula with finite rational approximations below.
This does not identify a simple closed form or give new numerical decimals.

**Proof status.** [Edge.lean](Edge.lean) proves the change of variables.
[Limit.lean](Limit.lean) proves the finite comparison and convergence from
two explicit premises. Sections 2–4 below give a written proof of the sparse
cover premise. Section 5 gives a written proof of the fixed-height premise.
These premises remain outside the Lean verification.

## 1. What needs to be deleted?

Write $x=gu,y=gv$ with $g=\gcd(x,y)$, and call $\max(u,v)$ the height.
As $u+v$ is coprime to $uv$, the forbidden relation is equivalent to
$u+v\mid kg$. In particular there is a positive integer $t$ with

$$kx=tu(u+v),\qquad ky=tv(u+v).$$

Keep only edges of height at most $B$ and write $F_B(N)$ for the new
independence number, with $k$ fixed. A cover of the omitted edges by $c$
vertices gives
$F_B(N)-c\le f_k(N)\le F_B(N)$ by deleting those vertices from an optimizer.
We will obtain $c=o_{B\to\infty}(N)$ uniformly in $N$.
The point is to discard rare vertices **before** counting edges.

Throughout, logs are natural unless marked otherwise. The only prime
estimate needed is Mertens' theorem
$\sum_{p\le z}1/p=\log\log z+O(1)$.

## 2. A uniform exceptional set

Write $\Omega_z(n)=\sum_{p\le z}v_p(n)$ and let $\omega_z$ count just
the distinct primes up to $z$. For $1<r<2$,

$$\frac1N\sum_{n\le N}r^{\Omega_z(n)}
\le \prod_{p\le z}\left(1+\frac{r-1}{p-r}\right)
\ll_r (\log z)^{r-1}.$$

Indeed, expand each factor on the left as 1 plus the sum of
$(r^a-r^{a-1})1_{p^a\mid n}$ over $a\ge1$, then bound the frequency
of each divisor $d$ by $1/d$. This also works for $z>N$.

For $j\ge J\ge 2$ put $U=2^j$. Discard every $n\le N$ violating

$$\Omega_{4U}(n)\le 1.02\log j$$

at **any** such scale. In a block $2^h\le j<2^{h+1}$ use the largest
cutoff and the smallest right side. Markov's inequality with $r=1.02$
bounds the discarded fraction in this block by
$O(2^{-h\eta})$, where $\eta=1.02\log(1.02)-0.02>0$.
Summing costs $O(J^{-\eta})$ uniformly in $N$. A direct union bound over
individual $j$ would lose this conclusion.

## 3. Two elementary weighted estimates

For integers $U\ge 2,T\ge 1$, set $L=\min(U,T)$ and $z(W)=\exp((\log W)^{0.99})$.
With uniform averages over the indicated integer boxes, we have

$$
\mathbb E_{u,v\le 2U}
2^{-\omega_{z(U)}(u)-\omega_{z(U)}(v)-2\omega_{z(U)}(u+v)}
\ll (1+\log U)^{-1.7325},
$$

$$
\mathbb E_{t\le T}4^{-\omega_{z(L)}(t)}
\ll (1+\log L)^{-0.7425}.
$$

Here and below boxes start at 1. For clarity, the following argument
justifies multiplying local means without assuming independence in a
short box.

Write each weight as $\prod_{p\le z(W)}(1-b_p)$ with $0\le b_p\le1$,
where $W=U$ or $L$ respectively. The complete residue mean $\beta_p$
of $b_p$ is $7/(4p)+O(p^{-2})$ in the first case: the lines $u=0$,
$v=0$, $u+v=0$ modulo $p$ have losses $1/2,1/2,3/4$ off their common
origin. In the second case $\beta_p=3/(4p)$ exactly.

Take $R$ the least even integer at least $100\log\log W$ for sufficiently
large $W$. Bonferroni through degree $R$ gives an upper bound, by applying
inclusion-exclusion to independent events of probabilities $b_p$ at each
point. For a set of primes with product $d$, the mean of the product
of the $b_p$ in a complete box modulo $d$ is $\prod\beta_p$ by CRT.
The error in the actual box is $O(d/W)$ from incomplete boundary strips.
There are at most $z(W)^R$ distinct products, by unique factorization.
The total error is $O(z(W)^{2R}/W)=W^{-1+o(1)}$.

Extending the local expansion to all degrees costs at most
$\sum_{i>R}(\sum\beta_p)^i/i!\ll(\log W)^{-10}$, since
$\sum\beta_p\le 2\log\log W$ eventually and $i!\ge(i/e)^i$.
Now $\prod(1-\beta_p)\le\exp(-\sum\beta_p)$ and Mertens give exactly
the stated exponents $0.99(7/4)$ and $0.99(3/4)$. Enlarge constants
for bounded $W$.

## 4. Why the long edges cost a vanishing fraction

For surviving endpoints and $U\le\max(u,v)<2U$, the identities in
Section 1 force $t\le T=\lfloor kN/U^2\rfloor$. Ignore empty boxes.
Since $z(L)\le z(U)\le4U$, additivity with multiplicity gives

$$
\omega_{z(U)}(u)+\omega_{z(U)}(v)+2\omega_{z(U)}(u+v)
+2\omega_{z(L)}(t)
\le 2.04\log j+2\Omega(k).
$$

Here $\Omega(k)$ counts all prime factors with multiplicity. Both shared
factors $t$ and $u+v$ are charged twice, even if they share primes.
Thus the product of the two weights from Section 3 is at least
$4^{-\Omega(k)}j^{-2.04\log 2}$ on every surviving edge. Each triple
specifies at most one ordered pair. Drop coprimality and sum the positive
weights over the full box. As $U^2T\le kN$, the edge count divided by $N$
is at most

$$
O_k\left(j^{-a}(1+\log L)^{-b}\right),\quad
a=1.7325-2.04\log 2,\quad b=0.7425.
$$

We have $a>0$, $0<b<1$, and $a+b>1.06$. When $T\ge U$ the sum for
$j\ge J$ is $O_k(J^{1-a-b})$. Otherwise put $M=\frac12\log_2(kN)$.
Then $2M/3<j\le M$ and $1+\log T\gg 1+M-j$ even after flooring.
So this part costs at most
$O_k(M^{-a}\sum_{0\le i\le M}(1+i)^{-b})=O_k(J^{1-a-b})$
when nonempty. This last step handles $t$ of bounded size.

Take the exceptional vertices and one endpoint per remaining edge of
height at least $2^J$. Their total fraction is
$O_k(J^{-\eta}+J^{1-a-b})$. This proves the sparse cover assertion.
The decay is slow. This argument is for convergence, not efficient
numerical evaluation.

## 5. A finite rational approximation and the limit

Fix $B\ge1$, put $D=\prod_{p\le 2B}p$, and decompose each vertex as
$ms$ where $m$ is coprime to $D$ and $s$ has all prime factors dividing
$D$. Call the possible $s$ smooth, including 1. Every edge of height
at most $B$ has both endpoints in the same $m$-class, since $u,v\le B$.
Within a class the forbidden test is unchanged on removing $m$:
$u+v\le2B$ is coprime to $m$, so it cancels from the test in Section 1.

List the smooth numbers increasingly as $s_1,s_2,\ldots$. Write $a_i$
for the independence number of the height-restricted graph on the first
$i$ smooth vertices, $a_0=0$, and $e_i=a_i-a_{i-1}\in\{0,1\}$.
The exact finite maximum is the sum of the separate maxima. Hence

$$F_B(N)=\sum_{i:s_i\le N} e_i\,\#\{m\le N/s_i:(m,D)=1\}.$$

After division by $N$, each term tends to $e_i\varphi(D)/(Ds_i)$ by
periodicity and is dominated by $1/s_i$. Their majorant sums to
$D/\varphi(D)$ by finite geometric products. Thus
$d_B=\lim_N F_B(N)/N=(\varphi(D)/D)\sum_i e_i/s_i$.
For $B=0$ there are no edges and $d_0=1$.

For each $B$ the limit is an upper bound for the limsup of $f_k(N)/N$.
The cover gives a matching lower bound up to an error tending to zero
as $B$ increases. Therefore

$$
\lim_{N\to\infty}\frac{f_k(N)}N=\inf_{B\ge1}d_B
=\inf_{B,R\ge1}\left[1-\frac{\varphi(D)}D
\sum_{i=1}^R\frac{1-e_i}{s_i}\right].
$$

Every term in brackets is rational and can be obtained by finite search.
The error for a fixed height from stopping at $R$ is at most
$1-(\varphi(D)/D)\sum_{i=1}^R1/s_i$. No numerical claim about the
unknown constants in the height error is needed.

## 6. The original smooth graphs also converge

We can even remove the height test inside each smooth graph. Let $a'_i$
be the exact independence number on the same prefix with **all** forbidden
edges present, and define $e'_i=a'_i-a'_{i-1}$ starting at zero.
For any admissible set, the selected vertices in each $m$-class pull
back to an admissible smooth set: a forbidden pair stays forbidden after
multiplication by any positive integer. The converse can fail. With $B=1$,
the edge $(3,6)$ pulls back to the nonedge $(1,2)$.

Thus, for every $N$, summing the $a'_i$ over the classes gives an upper
bound for $f_k(N)$ and a lower bound for $F_B(N)$. Taking limits as in
Section 5 puts $d'_B=(\varphi(D)/D)\sum_i e'_i/s_i$ between the desired
limit and $d_B$. This argument compares **prefix optima**. The individual
increments need not be ordered.

For a single sequence of finite rational upper bounds, take $X=2^{B^2}$
and compute

$$U_B=1-\frac{\varphi(D)}D\sum_{s_i\le X}\frac{1-e'_i}{s_i}.$$

Then $0\le U_B-d'_B\le X^{-1/2}\prod_{p\le2B}(1-p^{-1/2})^{-1}
\le 2^{-B^2/2}4^{2B}$. The first inequality on the error uses
$1/s\le 1/\sqrt{Xs}$ above $X$. Consequently $U_B$ converges to the
exact extremal density. This proves asymptotic completeness of optimizing
each smooth prefix exactly. It does **not** prove completeness for clique
packings, or that this choice of $X$ is practical.

[check.py](check.py) tests the finite identities and inequalities for
$1\le k\le6$, $1\le B\le9$, $1\le N\le48$ using independent-set search.
These checks are finite evidence only.

## Background

The smooth-factor decomposition follows [Yu Leon Liu, Theorems 6 and 19](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos327.pdf).
The prime-factor approach is inspired by [Will Sawin](https://arxiv.org/abs/2607.15419)
and [Donald Della Pietra](https://github.com/donalddellapietra/erdos-327-proof).
This AI-assisted argument addresses convergence of the maxima for finite
intervals. It makes no claim about a single infinite set attaining the limit
or about priority.
