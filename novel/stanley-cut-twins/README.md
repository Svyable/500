# Quadratic-size collisions for the restricted U-polynomial

A counterexample to Conjecture 15 of Aliste-Prieto, de Mier and Zamora,
[On the smallest trees with the same restricted U-polynomial and the rooted U-polynomial](https://arxiv.org/pdf/2002.08186), pp. 10–11.
We use their convention that $U_m$ retains terms with at most $m+1$ components.
No claim of priority or of a counterexample to Stanley's full conjecture.

**Theorem.** For every $d\ge1$ there are two nonisomorphic trees of maximum
degree three on $8\cdot4^d-1$ vertices with equal $U_m$ for $m=2^{d+1}-2$.
Thus $\Phi(14)\le511<766=6\cdot2^7-2$. More generally take the first such
$d$ with $2^{d+1}\ge m+2$. For $m\ge2$ this gives $\Phi(m)<8(m+1)^2$.
[Release.lean](Release.lean) checks the all-budget bound and beats the
two parity branches of Conjecture 15 at 13, 14 and every budget from 17.
At 30 cuts the fourth round needs just 2,047 vertices. The fifth round
reaches 62 cuts on 8,191 vertices. See [the review guide](PALOMAR.md)
for the factor bound, the gap at 15–16 and the standalone replay.

## Closing the two missing budgets

[Bridge.lean](Bridge.lean) proves `from_thirteen`. For **every** $m≥13$ the
proposed minimum is too large. At 15 and 16 cuts the same pair has 1,031
vertices, below 1,150 and 1,534 respectively. This concerns Conjecture 15
of Aliste-Prieto, de Mier and Zamora only.

The extra move is $[A,[B,L]]$ versus $[B,[A,L]]$ with a leaf $L$.
If the rooted scores agree below grade $d>0$, they now agree through
grade $d$. At grade $d$ a discrepancy can occur in only one copy, with
all remaining edges intact. Its multiplier is the product of the two
new root weights, the leaf weight and the other copy's common uncut
score, independent of position. So the two contributions cancel.
Equal size and different rooted types keep the results distinct,
since the two children have different orders. [Swap.lean](Swap.lean)
proves this cancellation even with an arbitrary common third branch.

Track (order plus one, first possible disagreement). The swap sends
$(v,d)$ to $(2v+2,d+1)$ and the determinant sends it to $(4v,2d+1)$.
Starting after two determinants gives $(128,7)$, then $(258,8)$ by
swapping and $(1032,17)$ by one more determinant.

The theorem `mixed` gives $Φ(m)<⌊33(m+1)^2/8⌋$ for $m≥2$.
At $m=2$ use 31 vertices. Otherwise choose the power of two $s$ with
$4s≤m+1<8s$. For the successive half-open intervals cut at $5s,6s$,
use the seeds $(66,4),(72,5),(128,7)$ respectively, followed by
$\log_2 s$ determinants. This multiplies order plus one by $s^2$
and grade plus one by $s$. The costs divided by the squared lower
endpoints are $66/16,72/25,128/36$. The first is largest.

## The construction

Write $[X,Y]$ for a new root with children $X,Y$. Let $L$ be a leaf,
$C=[L,L]$, $A_0=[C,C]$, $B_0=[L,[L,C]]$. At each round replace $A,B$ by

$$
A'=[[A,A],[B,B]],\qquad B'=[[A,B],[A,B]].
$$

The initial trees differ in their root branch sizes. If $A,B$ differ as rooted
trees, neither child of $A'$ can match a child of $B'$. Both new roots are
unique centroids since their two branches are equally large. Hence even
unrooted isomorphism is impossible after the first round. Order plus one
quadruples, starting at eight.

## Proof by a two-by-two determinant

Work in the polynomial ring over the integers with variables $t,z,x_1,x_2,\ldots$.
For a rooted tree $T$, sum over all edge deletion sets. Give each deleted
edge weight $t$, the component containing the root weight $z^s$ for its
order $s$, and every other component weight $x_s$. Call the result $F_T$.
Let $D$ replace each $z^s$ by $x_s$ linearly over the other variables
for $s\ge1$. This closes the root. In $DF_T$, the coefficient of $t^k$
is exactly the part of the tree U-polynomial with $k+1$ components.

Write $E=I+tD$. Keeping or cutting each child edge independently gives
$F_{[A,B]}=z(EF_A)(EF_B)$. Suppose $t^r$ divides $F_A-F_B$.
Put $u=EF_A$, $v=EF_B$ and $p=zu^2$, $q=zuv$, $s=zv^2$.
The key identities are

$$ps=q^2,\quad p+s-2q=z(u-v)^2,\quad
t^r\mid p-q,\ s-q.$$

Introduce an auxiliary variable $h$ and write $J=I+hD$.
Expand
$$
(Jp)(Js)-(Jq)^2
=J(p-q)J(s-q)+(Jq)J(p+s-2q).
$$
Every coefficient in $h$ is divisible by $t^{2r}$ since $D$ preserves
$t$-divisibility. The constant coefficient in $h$ vanishes by $ps=q^2$.
Setting $h=t$ gives an extra factor of $t$. Multiplying by $z$ proves
$t^{2r+1}\mid F_{A'}-F_{B'}$. Equal initial orders give $r=1$.
Induction gives $r=2^{d+1}-1$. Closing the root preserves the congruence,
which proves the theorem.

## Lean and the weighted interpretation

Sharp.lean extends the doubling proof in Twins.lean by one grade.
At degree $2r$, all convolution splits except $0,r,2r$ cancel termwise.
The two endpoints contribute the defect of the inner midpoint identity.
The central term supplies its opposite. The edge-cut terms only involve
lower grades, so the same cancellation survives applying the edge operator.
This gives $r'=2r+1$. Control.lean shows that the seed after one round
already disagrees at grade 3 for a fixed root colour and weights 1 and 2.

For each fixed cut size the formal score counts independent component
colourings with colours $0,\ldots,M$, where a vertex of colour $i$ has
weight $w_i$. The open component's colour is prescribed. To see this
inductively, an uncut child inherits its parent's colour, while a cut child
sums over all root colours at one less cut. At a fork the two convolution
orders have the same sum by reversing the split index. Thus the recursion
includes a common factor $2^f$ for $f$ forks. A full binary tree of order
$N$ has $(N-1)/2$ forks, so this factor cancels between the two trees.

Summing over the root colour therefore evaluates the cut polynomial at
$x_j=\sum_{i=0}^M w_i^j$, up to that factor. Equality for all natural
weights implies polynomial equality by the infinite grid principle.
For $k$ cuts take $M=k$ and inspect the coefficient of
$w_0^{s_0}\cdots w_k^{s_k}$ with all exponents positive. Every colour
must occur, so the $k+1$ components use distinct colours. This coefficient
is the number of cuts with the indicated unordered sizes times the product
of the factorials of the size multiplicities, after removing the common
factor. This proves recovery of every deck coefficient without assuming
algebraic independence. PartitionMultiplicity.lean proves the ordinary graph statement by finite
radix recovery and cancellation. RootedGraph.lean identifies the root
by degree. See [ORDINARY.md](ORDINARY.md) for the proof map.

The theorem exponential additionally encodes every length-$l$ binary
word by a tree on $16(l+2)4^d-1$ vertices with the same weighted scores
below $2^d$ cuts. The two top branches are identical copies of a chain
of choices. The tail is always larger than either possible bit tree, so
isomorphism decodes every bit in order. This gives exponentially many
trees at any fixed cut budget.

Run `python3 release.py` with Lean 4.19.0 on PATH. The audit uses
unordered nested tuples, actual edge deletion for the first two rounds
and modular evaluations at two palettes through round five. Those finite
evaluations are regression tests only.
