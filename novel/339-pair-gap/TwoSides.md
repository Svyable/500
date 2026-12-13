# Integral bounds and a hierarchy of fractional obstructions

We use the three-edge base case $n=3r+1$ from
[Bence-Muk, arXiv:2612.17085v1, Proposition 3.2 and Question 6.2](https://arxiv.org/pdf/2612.17085v1).
The rank-56 counterexample in [Gap.lean](Gap.lean) concerns the original
linear program. Here we test stronger inequalities and the underlying
integral problem separately.

## 1. An exact upper bound on actual families (Lean)

For every $r\ge1$, let $F$ consist of $r$-sets on $3r+1$ vertices
with no three pairwise disjoint members. If two vertices $x,y$ can be
deleted so that the surviving family is intersecting, then

$$
|F|\le U(3r+1,r)=\binom{3r+1}r-\binom{3r-1}r.
$$

This is [Frame.intersecting_bound](Frame.lean), with $k=r-1$.
No shifting assumption is used. The bound is sharp because the family
of all edges meeting the fixed pair has that size and leaves an empty
tail. Throughout this section, deleting vertices discards every edge
meeting them.

**Stronger necessary condition.** By `Frame.rectangle_bound`, a
counterexample must have the following configuration for **every**
choice of $x,y$. In the tail $T$ of $3r-1$ vertices there are disjoint
$(r-1)$-sets $A,B$ and two distinct unused vertices $p,q$. At least
seven of the eight extensions formed by adjoining one of $x,y,p,q$
to one of $A,B$ belong to $F$. Among the four entries using only $p,q$
at least three must occur, giving two disjoint tail edges. This explains
the intersecting corollary.

**Proof.** Partition $T$ uniformly into three labelled cores of size
$r-1$ and two spare points $p,q$. In three rows indexed by the cores
and four columns indexed by $x,y,p,q$, mark membership of each extension.
A transversal of three marks in distinct columns gives a forbidden
matching. If all rows are occupied and the board has at least seven
marks, the sorted row sizes are at least $1,2,3$ respectively. Greedy
selection then produces a transversal. Thus a board with at least seven
marks must have an empty row and the other two rows form the rectangle.

In the absence of that rectangle, every board has at most six marks.
Let $a$ count the tail edges and $d$ count missing edges that meet the
pair exactly once. The expected number of marks in the two spare
columns is $6a/\binom{3r-1}r$. The expected number of blanks in the two
fixed columns is $3d/\binom{3r-1}{r-1}$. The former is at most the latter.
The denominator ratio is exactly two, giving $a\le d$. Even taking all
edges containing both fixed vertices now gives the claimed bound.
`Frame.average` proves the counting step by summing over permutations
and clearing denominators. `Frame.sparse_bound` proves the bound from
the six-mark condition alone.

## 2. A point surviving all four-coordinate tests (Lean)

For $h_e(t)=|e\cap[0,t)|$, put $z_e(t)=3h_e(t)-t$. Choose finitely
many checkpoint times, nonnegative integer weights $w_t$ and a positive
integer $H$. Define

$$
P_e=\sum_t w_t(z_e(t))_+,\qquad N_e=\sum_t w_t(-z_e(t))_+.
$$

Give an edge weight $2/3$ when $P_e\ge H$ and $4N_e<5H$. Give it
weight zero otherwise. Call edges of weight $2/3$ active.

Three edges *fit* when their prefix counts sum to at most $t$ at each
time $t$. By [Cut.pack](Cut.lean) they can then shift to disjoint
edges. If $abc,abd,acd$ fit, then

$$
2P_b+P_a+P_c+P_d\le2N_a+N_c+N_d.
$$

At a time with $z_b>0$ add the first two constraints. Otherwise use
the third. The left side would be at least $5H$ and the right side
strictly smaller for four active edges. Repeated labels are allowed.
This single obstruction gives the following [Lean results](Balance.lean).

* `feasible` checks all four row types of the original LP. Repeating a
  triple of the form $baa$ rules out an active pair violating (P).
* `clique` proves that a set in which every distinct triple fits has
  total weight at most two, regardless of the size of the set.
* `local_four` proves every **nonnegative** linear inequality on at most
  four coordinates valid on all shifted matching-free families. The
  theorem uses natural coefficients and right side, equivalently
  nonnegative rational data after clearing denominators.

For the last claim, discard inactive coefficients. Every pair of active
edges generates a matching-free family under left shifts, as does every
triple unless it fits. This is `hull_free`. If two of the four triples
can be taken, add their inequalities to the inequality for the pair
of omitted indices. Each coefficient occurs twice, giving exactly
the required bound at weight $2/3$. Otherwise at least three triples
are active and fit, contradicting the common-centre obstruction above.
The proof works with repeated coordinates and zero coefficients.

## 3. A larger inequality that cuts this point (Lean)

Index edges by ordered pairs $i\ne j$ of $m$ labels. Require that
$E_{ij},E_{jk},E_{ki}$ fit for each directed triangle of distinct
labels. For any shifted family with no three disjoint members,

$$
\sum_{i\ne j} 1_F(E_{ij})\le\lfloor m^2/2\rfloor.
$$

Indeed the selected arcs contain no directed triangle. If both arcs
between two labels occur, each remaining label has at most two arcs
to or from that pair. Remove the pair and induct. If there is no
such pair there are at most $\binom m2$ arcs. See
[Cycles.digraph and Cycles.cycle_cut](Cycles.lean).

At $r=12,n=37,m=5$, use six consecutive blocks of six positions,
leaving the last vertex unused. At the end of block $s$ (numbered
from zero) prescribe the cumulative count
$2(s+1)+[s=i]-[s=j]$. Fill each block from the right.
At the first five endpoints the deviations are a permutation of
$3,-3,0,0,0$. Thus all twenty coordinates are active with unit
checkpoint weights and $H=3$. All directed triangles fit. Lean checks
the actual layer, the prefix tests and the strict separation

$$
20\cdot\frac23=\frac{40}3>12.
$$

This is a separation of valid inequalities. It does not assert that
the **global** objective of this particular rank-12 point beats the
two-star. [replay_both.py](replay_both.py) independently checks the
board census, distinctness of the twenty sets, all triangle packings
and the exact digraph cap.

## 4. Large ranks (written probability argument)

The strengthened LP here includes (S)–(P), every nonnegative
four-coordinate inequality from section 2 and all its clique
inequalities. This section does **not** add the directed-cycle cuts.
Its optimum divided by $\binom{3r+1}r$ tends to $2/3$, whereas the
two-star density tends to $5/9$. The upper bound follows by averaging
(M) over a uniform ordered disjoint triple.

Here is a quantitative proof of the lower bound. The deterministic
last step is [Balance.energy_gap](Balance.lean). The following
moment estimates and transfer to the uniform layer are **on paper**.

Take $m\ge120000$, $t_j=4^j$, $w_j=2^{m-j}$ for $1\le j\le m$,
$W=2^m$ and $M=4^m$. First sample the first $M$ membership bits
independently with probability $1/3$. The walk $Z_t$ has increments
2 and $-1$ with mean zero, second moment 2 and fourth moment 6.
Expansion gives $\mathbb E Z_t^2=2t$ and
$\mathbb E Z_t^4=12t^2-6t$. Hölder gives
$\mathbb E|Z_t|\ge (2t)^{3/2}/\sqrt{12t^2}$, so
$\mu=\mathbb E P=\mathbb E N\ge mW/\sqrt6$.

For $s\le t$, the conditional mean of $(Z_t)_+$ given $Z_s$
is a 1-Lipschitz function of $Z_s$, by independent increments.
The same is true for the negative part. A 1-Lipschitz map cannot
increase variance, by taking half the expected squared difference of
two independent copies. Cauchy–Schwarz therefore bounds the absolute
covariance of like parts at times $s,t$ by $2s$. After weighting,
the bound at $i\le j$ is $2W^2 2^{i-j}$. Summing gives
$\operatorname{Var} P,\operatorname{Var} N\le6mW^2$.

Set $H=\lfloor9\mu/10\rfloor\ge mW/3$. The expected energy
$(9P-10H)^2+(9N-10H)^2$ is at most $972mW^2+200$.
For $n=3r+1\ge2M^2$, the probability of a particular string with
$s$ ones under the uniform layer divided by its independent probability
is at most

$$
\frac{(1+1/(2n))^M}{\prod_{i=0}^{M-1}(1-i/n)}
\le\frac{\exp(M/(2n))}{1-M(M-1)/(2n)}<2.
$$

This follows by expanding the falling factorials for sampling without
replacement, using $r/n\le1/3$ and $(n-r)/n=(2/3)(1+1/(2n))$.
The uniform-layer mean energy is thus at most $2(972mW^2+200)$.
Six times this is below $H^2$ for the stated $m$, so the point beats
the two-star by `energy_gap`. More generally each inactive edge costs
at least $H^2$ in energy, and the inactive proportion is $O(1/m)$.
Taking $m$ to infinity with $2\cdot16^m\le n$ proves the limit.

The remaining integral problem concerns families forcing the dense
rectangle for every fixed pair. The fractional results motivate testing
the directed-cycle inequalities on that class. No sufficiency claim
for those inequalities is made here.
