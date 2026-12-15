# Erdős 1015 · Exact monochromatic clique packing

In a red–blue colouring of the edges of the complete graph on $n$ vertices,
pack disjoint monochromatic copies of $K_t$. Different copies can have
different colours. Let $f(t,n)$ be the smallest number of uncovered vertices
one can guarantee in the worst case. Write $R=R(t,t-1)$ and $D=R(t,t)$.

For every $t\ge 3$, the eventual exact value is

$$
f(t,n)=R-1+\big((n-(R-1))\bmod t\big).
$$

This is the classical theorem of Burr, Erdős and Spencer. The quantitative
question here asks how large $n$ must be. Write $H(t)$ for the least
integer such that the formula holds at **every** order $n\ge H(t)$.

[Adaptive.lean](Adaptive.lean) proves for every $t\ge3$

$$
D+2\left\lfloor\frac{D-R-t}{t-2}\right\rfloor
\ \le\ H(t)\ \le\ t^2 16^t.
$$

In particular, **the threshold has exponential order**. For every $t\ge5$
the lower bound also implies $H(t)\ge 2^{\lfloor(t-3)/2\rfloor}$.
The exact threshold and best exponential base remain undetermined.
The bound improves on the earlier $t^2 27^t$ and $2^{O(t^2)}$
estimates in this directory. At small $t$ one can take the best of the
finite bounds.

## The smaller threshold

The key change is that a reserve need not always have the same size.
Both estimates use a monochromatic clique of order $t-1$ joined in its
own colour to disjoint monochromatic $t$-cliques. The latter form the
pages of the reserve. If a new tile meets both the packed pages and
the outside set, the smaller clique supplies replacements for every
vertex taken from a page.

Suppose we are trying to find a blue reserve in a set with no red
$t$-clique. Suppose also that we still need $b$ vertices to finish the
blue clique of order $t-1$. In a red neighbourhood the forbidden red
clique size drops by one. Write $a$ for the remaining forbidden size.

- With $b=0$, each set of $k=2^{a+t}$ remaining vertices contains a blue
  tile. Greedily pack blue tiles in $tk$ vertices. The packed union
  has more than $(t-1)k$ vertices and inherits the blue-tile property.
  This is exactly what the crossing argument needs.
- The two child budgets at $(a-1,b)$ and $(a,b-1)$ sum to the budget
  $t 2^{t+a+b}$. The case $a=0$ is vacuous. Thus $t 2^{2t+b}$ vertices
  suffice for the original red-tile-free set.
- In the first recursion, with $i,j$ vertices missing in the two
  cliques, use $(t^2+t)2^{2t+i+j}$. At $i=0$ either a red packing covers
  $t^2 4^t$ points or a red-tile-free set of size $t2^{2t+j}$ remains.
  The latter case invokes the second recursion. The case $j=0$ is
  symmetric.

Initially $i=j=t-1$. Each reserve takes at most $t-1+t^2 4^t$ vertices.
This gives the formula whenever

$$
n\ge (t^2+t)2^{4t-2}+(D-R)(t-1+t^2 4^t).
$$

Indeed $D-R\le R\le 2^{2t-1}$ by the diagonal Ramsey recurrence, so the
right side is at most $\frac34(t^2+t)16^t\le t^2 16^t$ for $t\ge3$.
The theorems are `erdos_1015_adaptive`, `erdos_1015_sixteen` and
`onset_sixteen`.

## When does the formula start at the diagonal?

[Diagonal.lean](Diagonal.lean) proves the classification for $t\ge3$

$$
H(t)=D\quad\Longleftrightarrow\quad t=3.
$$

[Moon.lean](Moon.lean) proves Moon's triangle result, including the
eight-vertex step giving two disjoint monochromatic triangles. Thus $H(3)=6$
and $f(3,n)$ equals $n$ below six and $2+((n-2)\bmod 3)$ thereafter.
For every $t\ge3$, at each of $n=D,D+1$ exactly one tile is guaranteed.
One is forced by Ramsey. In the opposite direction, replacing a vertex in
a critical colouring by two or three copies makes every tile use at least
two copies.

For $t\ge4$ the eventual formula fails at $D+1$, so $H(t)\ge D+2$.
[StrongGap.lean](StrongGap.lean) formalizes the Xu–Shao–Radziszowski
construction cited below to obtain $D\ge R+2t-2$ for $t\ge5$.
[FourGap.lean](FourGap.lean) handles $t=4$ using the Paley colouring
on 17 vertices and $R(4,3)\le9$. Here the clone bound gives
$H(4)\ge R(4,4)+4\ge22$.

## Another base-16 proof using private exchanges

[Sixteen.lean](Sixteen.lean) proves a second upper bound for every $t\ge3$.
Set $P=t^2(2t+1)^2+t$, $L=P4^t$ and $M=L+(t+1)4^t+t+3$. Then

$$
H(t)\le 6\cdot 2^t M+3+(D-R)L\le 2P\,16^t.
$$

Use the smaller of the available bounds at any fixed $t$. The proof
allows the marked vertices in the reserve to have **arbitrary** colours
between them.

1. [Exchange.lean](Exchange.lean) joins two vertices if a private set of
   $t-1$ helpers can complete a tile with either endpoint even after
   prescribed deletions. Two such edges through an unused middle vertex
   give an exchange using at most $2t-1$ helpers.
2. [Common.lean](Common.lean) and [Link.lean](Link.lean) find a set of
   $M$ vertices where any pair admits such an exchange after forbidding
   up to $L$ vertices. If the auxiliary graph has no independent triple,
   use the common-neighbour recursion on this graph. Otherwise, group
   the other vertices by a pair in the triple they see in the same
   colour and by that colour. One of the six classes leaves a large
   set free of a tile in one colour after deletions. Run the recursion
   there in the other colour and apply Ramsey inside common neighbourhoods.
3. [Routed.lean](Routed.lean) finds a monochromatic $(t-1)$-clique
   with $t$ possible extensions. Mark one. Pair each remaining extension
   with a different spare via a private exchange. If the mark is needed
   elsewhere, move the corresponding extension to the clique and use
   its spare in the exchange.
4. [Batch.lean](Batch.lean) constructs disjoint blocks for $t^2 4^t$
   marks sharing the same $t-1$ spares. [AnyCross.lean](AnyCross.lean)
   produces a tile meeting the outside and taking at most $t-1$ marks.
   [Return.lean](Return.lean) repairs all affected blocks simultaneously.
   At most $D-R$ reserves must be returned.

The declarations `FCReference.Erdos1015.diagonal_iff`, `triangle_value` and
`base16` also check these conclusions in the local FC definitions.

## The earlier fixed-size packing bound

Let $d=4^t$. A tile is a monochromatic $K_t$. In a red reserve, take a red
clique $A$ of size $t-1$ and a disjoint set $B$ of size $t^2d$, partitioned
into red tiles. All edges from $A$ to $B$ must be red. Edges between
different tiles of $B$ can have either colour.

1. **Find the reserve.** [Book.lean](Book.lean) runs the red and blue
   Ramsey recursion with $a,b$ vertices still needed for the respective
   cliques. With $M=(t^2+1)d$, the budget is
   $M(\binom{a+b+t}{a}+\binom{a+b+t}{b})$.
   At $a=0$, either greedy red packing succeeds or a red-tile-free set
   of size at least $M\binom{t+b}{t}$ remains. On this set a second
   Ramsey recursion has only $b$ blue vertices left to find. A red
   $K_t$ is impossible, so the blue clique wins with enough common
   neighbours to pack blue tiles. The other boundary is symmetric.
   Starting at $a=b=t-1$ costs $2M\binom{3t-2}{t-1}$.
2. **Find a tile meeting the outside.** Let $X$ be any disjoint remainder
   of size at least $R$. If every $td$-subset of $B$ contains a red
   tile, any $x\in X$ with $td$ red neighbours in $B$ extends to a red
   tile. Otherwise each red neighbourhood in $B$ is smaller than $td$.
   Ramsey gives a red tile or a blue $(t-1)$-clique in $X$. The latter
   has a common blue neighbour in $B$ by the union bound. If the initial
   condition fails, take a red-tile-free $td$-subset and interchange
   colours at scale $d$. See [Flexible.lean](Flexible.lean) and
   [AnyCross.lean](AnyCross.lean).
3. **Replace missing vertices.** The new tile takes at most $t-1$ points
   from $B$. Use a different vertex of $A$ to replace each in its original
   tile. [Repack.lean](Repack.lean) handles any distribution of holes.
   In total the new packing covers $|B|+t$, one more than $|A|+|B|$.
   If $|X|<R$, the old tiling of $B$ already leaves at most $R+t-2$.
4. **Return the reserves.** [Packing.lean](Packing.lean) holds back $D-R$
   disjoint reserves, packs the rest greedily, then returns them one at a
   time. Each reduces the excess by at least one. Rounding the remainder
   using its residue modulo $t$ gives the formula. A sufficient order is

$$
2(t^2+1)4^t\binom{3t-2}{t-1}+(D-R)(t-1+t^2 4^t).
$$

The term at $t-1$ in $(1+2)^{3t-2}$ gives
$4\cdot4^t\binom{3t-2}{t-1}\le27^t$. Together with $4\cdot16^t\le27^t$
for $t\ge3$ this gives the stated numerical bound.

## Why the formula can fail beyond the critical order

[Gap.lean](Gap.lean) proves the elementary inequality $D\ge R+t$.
Stronger consecutive Ramsey inequalities are classical. See Xu, Shao and
Radziszowski, [More Constructive Lower Bounds on Classical Ramsey Numbers](https://doi.org/10.1137/10080868X),
Corollary 3 and the preceding discussion.

In a colouring of $D-1$ vertices free of either tile, replace one vertex by
$2j+1$ copies with identical external edges and blue internal edges.
Every tile uses at least two copies, since a tile using at most one
would project back to the original colouring. Thus at order $D-1+2j$
at most $j$ disjoint tiles fit. When $(t-2)j\le D-R-t$, the formula would
require at least $j+1$. This gives the lower bound in
[Clones.lean](Clones.lean) and [Threshold.lean](Threshold.lean).
[Onset.lean](Onset.lean) also gives the elementary exponential lower bound
for both parities using the counting proof in [Variants.lean](Variants.lean).

## Earlier finite bound from small blocks

[Blocks.lean](Blocks.lean) proves `Erdos1015.erdos_1015_blocks`. Choose any
integer $c>(t-1)(t-2)$ with $t\mid c+1$. The exact formula holds whenever

$$
n\ge\max\{R-1,\ R(c,c)+\max(D-R,0)c\}.
$$

Taking $c=t(t-1)-1$ and using the elementary two-colour Ramsey bound gives
the fully numerical sufficient condition proved by `erdos_1015_exp`,

$$
n\ge 2^{2c}+2^{2t}c.
$$

The free choice of $c$ also allows $c=t(t-2)-1$ when $t\ge4$.

1. Remove $m$ disjoint monochromatic $c$-cliques while holding back enough
   vertices to apply Ramsey's theorem. The condition $n\ge R(c,c)+mc$
   suffices. Pack the remaining vertices greedily.
2. Return one block $A$ to the uncovered set $X$. Suppose $A$ is red.
   If $|X|\ge R$, find a red $K_t$ or a blue $K_{t-1}$ in $X$. In the
   second case a vertex with $t-1$ red neighbours in $A$ forms a red
   $K_t$ with them. Otherwise the $t-1$ vertices together have at most
   $(t-1)(t-2)$ red neighbours in $A$, so the blue clique extends.
3. This tile uses some $j$ vertices of $X$, where $1\le j\le t$. The
   block has $c-t+j\equiv j-1\pmod t$ vertices left. Filling it with red
   tiles leaves exactly $j-1$ of them. The net remainder drops by one.
   If $|X|<R$, filling the block alone leaves at most $R+t-2$ uncovered.
   The proof in [Upper.lean](Upper.lean) uses the same congruence with
   a strict inequality and allows further tiles.
4. After returning $m$ blocks, `pack_blocks` bounds the remainder strictly
   below $\max(R,D-m)-1+t$. Taking $m=\max(D-R,0)$ and rounding down
   to the residue of $n$ gives the desired upper bound.

For the lower bound, take $R-1$ exceptional vertices with neither a red
$K_t$ nor a blue $K_{t-1}$. Colour the edges among the other vertices red
and all cross edges blue. Every monochromatic $K_t$ avoids the exceptional
vertices. Since each tile covers exactly $t$ vertices, rounding up gives
the matching lower bound. [Ramsey.lean](Ramsey.lean) proves the Ramsey
facts and this obstruction from the definitions.

## Sharp local threshold

`crosses` and [`crosses_sharp`](Sharp.lean) determine the minimum size
of a red clique forcing a monochromatic $K_t$ to meet a disjoint blue
$K_{t-1}$ inside their union. The answer is $(t-1)(t-2)+1$.

At one fewer vertex, arrange the red clique in $t-1$ rows of $t-2$
vertices and append one blue-clique vertex to each row. A cross edge is
red precisely within a row. A blue clique uses at most one point per row,
and a red clique touching the appended column lies in one row. Both
have size at most $t-1$. This proves sharpness for the local step only.

## Statement fidelity and provenance

- [Erdős problem 1015](https://www.erdosproblems.com/1015) is a question
  of J. W. Moon. The general value is due to S. A. Burr, P. Erdős and
  J. H. Spencer, *Ramsey theorems for multiple copies of graphs*,
  Trans. Amer. Math. Soc. **209** (1975), 87–99, Theorem 6.
- [Variants.lean](Variants.lean) proves all three Formal Conjectures growth
  statements. Greedy packing gives $f(t,n)<D$ for all $t\ge1$. A first
  moment count gives $f(2m+3,n)\ge2^m$ for each $m\ge1$ and sufficiently
  large $n$, refuting the linear and root bounds.
- [Compare.lean](Compare.lean) restates the five definitions and four
  theorem types from the pinned [problem](https://github.com/google-deepmind/formal-conjectures/blob/d7374a80e898669310656782dac731c1739a4665/FormalConjectures/ErdosProblems/1015.lean)
  and [Ramsey definitions](https://github.com/google-deepmind/formal-conjectures/blob/d7374a80e898669310656782dac731c1739a4665/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean)
  in a fresh namespace under Apache-2.0. Lean checks each result against
  its restatement by definitional equality. The main result now uses the
  proof through the adaptive packed reserves. Two further comparisons test the
  numerical bound and the least threshold in these same definitions.
  This is a local comparison.
- Earlier Lean work includes [Discopancakes, JSP #1115](https://github.com/TheJustinSunPrize/awards/pull/1115)
  and [Drag0ndddd1118, JSP #5001](https://github.com/TheJustinSunPrize/awards/pull/5001).
  Their pinned proofs use diagonal Ramsey numbers for a single reserve of
  size [$(t-1)D+(t-1)(t-2)+1$](https://github.com/Discopancakes/jsp-000845-lean/blob/7b691510ee571a4032f2167e5ce6b1be30c5d096/JSP845.lean)
  and [$tD$](https://github.com/Drag0ndddd1118/jsp-000845-formalization/blob/d91249a67ccd4774e7b7060de6b4ce63f46545be/JSP000845/GeneralClique.lean)
  respectively. The earlier block argument in this directory needs a
  diagonal Ramsey number at quadratic clique size. The new bound uses
  the two recursions above. The proof is independently written with AI
  assistance. No priority claim is made.

## Replay

From this directory, run `bash check.sh /path/to/mathlib` with Lean 4.36.0
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The script compiles all 28 modules with warnings fatal, checks 94 named
axiom reports and replays each module with `leanchecker`. The target
axiom set is a subset of `propext`, `Classical.choice`, and `Quot.sound`.
