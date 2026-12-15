# Erdős 1015 · Exact monochromatic clique packing

In a red–blue colouring of the edges of the complete graph on $n$ vertices,
pack disjoint monochromatic copies of $K_t$. Different copies can have
different colours. Let $f(t,n)$ be the smallest number of uncovered vertices
one can guarantee in the worst case. Write $R=R(t,t-1)$ and $D=R(t,t)$.

For every $t\ge 3$, the eventual exact value is

$$
f(t,n)=R-1+\big((n-(R-1))\bmod t\big).
$$

This is the classical theorem of Burr, Erdős and Spencer. The Lean proof
also gives **a sufficient threshold of $2^{O(t^2)}$**, via several small
monochromatic cliques whose colours can differ. The minimum possible
threshold for the formula is not determined here.

## A finite bound from small blocks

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
  its restatement by definitional equality. This is a local comparison.
- Earlier Lean work includes [Discopancakes, JSP #1115](https://github.com/TheJustinSunPrize/awards/pull/1115)
  and [Drag0ndddd1118, JSP #5001](https://github.com/TheJustinSunPrize/awards/pull/5001).
  Their pinned proofs use diagonal Ramsey numbers for a single reserve of
  size [$(t-1)D+(t-1)(t-2)+1$](https://github.com/Discopancakes/jsp-000845-lean/blob/7b691510ee571a4032f2167e5ce6b1be30c5d096/JSP845.lean)
  and [$tD$](https://github.com/Drag0ndddd1118/jsp-000845-formalization/blob/d91249a67ccd4774e7b7060de6b4ce63f46545be/JSP000845/GeneralClique.lean)
  respectively. The block argument here needs a diagonal Ramsey number
  at quadratic clique size. The proof is independently written with AI
  assistance. No priority claim is made.

## Replay

From this directory, run `bash check.sh /path/to/mathlib` with Lean 4.36.0
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The target
axiom set is a subset of `propext`, `Classical.choice`, and `Quot.sound`.
