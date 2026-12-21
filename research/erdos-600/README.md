# Erdős 600 — unbounded gaps along a subsequence

For fixed $r\ge2$, write $F(n)=e(n,r)-1$ and $H(n)=e(n,r+1)-1$.
These are the largest edge counts on $n$ vertices subject to every edge
lying in at least one and at most $r-1$ (respectively $r$) triangles.
Write $g(n)=H(n)-F(n)$.

**Result.** For each fixed $r\ge2$ the gaps are unbounded on every tail.
In fact, for every $\epsilon>0$ there are arbitrarily large $n$ with
$g(n)>n^{1-\epsilon}$. This leaves the full limit and ratio in
[Erdős 600](https://erdosproblems.ai/problems/600) open.

## One extra page per edge

Clone a maximum-degree vertex of an extremizer for $F(n)$,
giving it exactly the old neighbors and no edge to the original.
Each old edge gains at most one triangle. Each new edge has the same
number of triangles as its original. Thus
$nH(n+1)\ge(n+2)F(n)$ by averaging degrees.

Set $p_n=F(n)/(n(n+1))$. Dividing by $n(n+1)(n+2)$ gives

$$p_n \le p_{n+1}+\frac{g(n+1)}{(n+1)(n+2)}.$$

The fixed-level [Ruzsa–Szemerédi upper bound](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/600.lean)
gives $p_n\to0$. Equivalently, triangle removal suffices since there
are $O_r(n^2)$ triangles and deleting one edge hits at most $r-1$ of them.
Summing yields the tail inequality

$$\frac{F(N)}{N(N+1)}\le\sum_{m>N}\frac{g(m)}{m(m+1)}.$$

The weights on the right sum to $1/(N+1)$. Some $m>N$ therefore has
$g(m)\ge F(N)/N$. To see that this grows along a subsequence, take
words of length $t$ on three symbols, joining two words when they differ
everywhere. The graph has $3^t$ vertices, degree $2^t$, and a unique
third word for each edge. Hence some gap after $3^t$ is at least $2^{t-1}$.

## A stronger consequence on paper

If $g(m)\le m^{1-\epsilon}$ eventually, the tail inequality gives
$p_N\le\sum_{m>N}m^{-1-\epsilon}\le N^{-\epsilon}/\epsilon$.
This contradicts the [Behrend–Ruzsa–Szemerédi construction](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Extremal/RuzsaSzemeredi.html),
which gives $F(N)\gg N^2\exp(-4\sqrt{\log N})$ already for $r=2$.
The argument excludes even an eventual constant multiple of that power.
Also, $p_{m-1}\le p_m(1+g(m)/F(m))$ for $m\ge3$.
The product of the factors on any infinite tail must diverge, so
$\sum_{m\ge3}g(m)/F(m)=\infty$. This is consistent with $g(m)/F(m)\to0$.

## A same-order insertion bound from the three-block argument

Reuse the local counting idea of [PR 284](https://github.com/Svyable/500/pull/284).
Take a matching of $s$ nonedges in an $F(n)$ extremizer, each with
between one and $r$ common neighbors. Choose a pair, then discard all
remaining pairs incident to one of its common neighbors. Each common
neighbor identifies at most one matching pair. Each step consumes at most
$r+1$ pairs including the chosen one.

Insert all chosen pairs. A triangle contains at most one new edge.
If an old edge $xy$ gained two triangles, the matching edges would
have to be $xz$ and $yw$, with $yz,xw$ old. Then $y$ is a common
neighbor of $x,z$, and $x$ is a common neighbor of $y,w$.
Whichever pair was taken first discarded the other. This proves
$g(n)\ge\lceil s/(r+1)\rceil$.

Consequently, if $g(n)\le C$, the endpoints of a maximal such matching
give a set of at most $2(r+1)C$ vertices meeting every eligible nonedge.
Outside that set every nonadjacent pair has either zero or at least $r+1$
common neighbors **in the original graph**. This generalizes the single
insertion discussed in the [working report](https://www.erdosproblemaday.com/report/600).
It does not guarantee large matchings in every extremizer.

## Inverse application to Erdős 80

Let $f_c(n)$ be the minimum largest book among graphs with at least
$cn^2$ edges, every edge in a triangle, as in
[the formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/80.lean).
Take $0<c<1/2$ and $n$ large enough for feasibility.
For an optimizer with $m$ edges and maximum degree $\Delta$, cloning gives

$f_c(n+1)\le f_c(n)+1\quad\text{if}\quad m+\Delta\ge c(n+1)^2.$

In particular this holds whenever
$\lceil cn^2\rceil+\lceil 2cn\rceil\ge c(n+1)^2$.
At reciprocal density $c=1/q$ with integer $q>2$, a jump larger than
one forces **every** optimizer to be regular with exactly $n^2/q$ edges.
Indeed, either positive rounding slack $m-n^2/q$ or $\Delta-2n/q$
would be at least $1/q$, enough to pay for the final term.
Both slacks must vanish, and maximum degree equals average degree.
For prime $q>2$ such a jump thus requires $q\mid n$.

The inverse_step lemma gives the count transfer in oriented units.
The rounding corollary is on paper. It restricts upward jumps and does
not prove the open logarithmic lower bound.

## Verification boundary

Run `bash check.sh` with Lean 4.19.0. Only Std is needed for the proofs.
The checker replays the project declarations in a fresh Std environment.

* Erdos600.simultaneous (namespace Erdos600, file Packing.lean) proves the
  actual insertion construction with the size guarantee.
* Clone, Count and Tensor check the clone, directed edge counts, averaging,
  finite density propagation and ternary construction.
* Gap defines the actual maximum A using directed edges, so A is twice
  the ordinary extremal edge count. It proves existence, gap_or_density
  and gap_of_sparse. The last theorem takes the known sparsity bound
  on a subsequence as an explicit hypothesis.
* The identification with the threshold convention, the external sparsity
  result, the infinite series and the near-linear strengthening above
  are mathematical arguments outside this Lean development. No claim of priority.
