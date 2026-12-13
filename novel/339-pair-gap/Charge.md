# Counting repeated rectangles and testing directed-cycle covers

The target is the three-edge case at $n=3r+1$ from
[Bence-Muk, Proposition 3.2](https://arxiv.org/pdf/2612.17085v1).
The results here narrow the possible counterexamples. The general
integral bound is still open.

## Two necessary conditions for a counterexample

Let $r\ge2$. Suppose a family $F$ of $r$-sets contains no three pairwise
disjoint members. Fix **any** two vertices $x,y$ and call the remaining
$3r-1$ vertices $T$. Use the following counts.

| Symbol | Count |
|---|---|
| $A$ | members contained in $T$ |
| $D$ | omitted sets meeting $\{x,y\}$ exactly once |
| $G$ | omitted sets containing both $x,y$ |
| $P$ | ordered disjoint pairs of members contained in $T$ |

Write $U=\binom{3r+1}r-\binom{3r-1}r$, so $|F|-U=A-D-G$.
If $|F|>U$, both of the following must hold for every choice of $x,y$.

1. **Total count.** [Charge.many_pairs](Charge.lean) gives
   $P>\binom{2r-1}r G$.
2. **Concentration.** [Charge.heavy_pool](Charge.lean) gives disjoint
   $a,R\subseteq T$ of sizes $r-1,r+1$ such that
   $$
   |\{i\in R:a\cup\{i\}\in F,\ R\setminus\{i\}\in F\}|
      > \frac{(r+1)(r-1)}{2(2r+1)}.
   $$
   This requires at least 2 successful choices at rank 8 and 14 at rank 56.

[Charge.either_bound](Charge.lean) proves the upper bound if either
test fails for even one pair. No shifting assumption is required. The
Lean parameter is $k=r-2$.

**Counting argument.** Partition $T$ uniformly into three labelled
$(r-1)$-sets $a,b,c$ and two points $p,q$. In the three rows of the
[extension board](TwoSides.md) let $W$ count the entries present in the
four columns $x,y,p,q$. Let $H$ count the ordered choices of distinct
rows $u,v$ for which $u+p$ and $v+q$ both belong to $F$.

A mark in either spare column forces two blanks among the other rows
in columns $x,y$, since each of the two opposite assignments would
otherwise give a matching. The binary inequality in
`Charge.arithmetic` gives $W\le 6+H$. Write $L=\binom{3r-1}{r-1}$
and $B=\binom{2r-1}r$. Then
$$
\mathbb E(W-6)=3(A-D)/L,\qquad \mathbb E H=6P/(2LB).
$$
The result follows if $P\le BG$. [Pairs.uniform](Pairs.lean) verifies
the ordered-pair multiplicity, including the orbit transport for both
sets simultaneously. Lean uses finite sums with denominators cleared.

For the second test, hold $a,R=b\cup\{p,q\},c$ fixed and move $p$
uniformly through $R$. If any choice succeeds, every $(r-2)$-set
$d\subset c$ gives an omitted $d\cup\{x,y\}$. If the concentration
test fails everywhere, the conditional success fraction is at most
$(r-1)/(2(2r+1))$ times the indicator of that omission. Averaging
over permutations gives at most $G/(2L)$ for each of the six terms.
This again gives $A\le D+G$. The permutation swaps in
[Charge.lean](Charge.lean) account for repeated uses of the same omission.

## When all eight entries occur

For a shifted family take $x=0,y=1$. At $r\ge5$ the required number of
successful choices is at least two. Pick two such choices $p,q$ and set
$b=R\setminus\{p,q\}$. All four extensions of $a,b$ by $p,q$ occur.
Shifting puts all four extensions by $0,1$ in the family as well.
[Barrier.full_required](Barrier.lean) strengthens the original
seven-of-eight condition for this pair.

The family $F_8=\{e:|e\cap[0,8)|\ge3\}$ is shifted and avoids three
disjoint members. It satisfies **every** directed-cycle inequality.
At every rank $r\ge4$, for every fixed pair, there is a full rectangle
and a pool with at least $r-2$ successes. Six of the first eight
vertices remain available. Reserve three for $a$ and three for $R$.
All points of $R$ outside the reserved three work. These statements
are proved in [Barrier.lean](Barrier.lean).

At rank four Lean gives $|F_8|=350$ against $U=385$. The independent
[Python enumeration](replay_charge.py) additionally checks the global
test on all 78 pairs at that rank.

| Fixed vertices in the first eight | $A$ | $D$ | $G$ | $P$ | $35G$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 115 | 140 | 10 | 400 | 350 |
| 1 | 175 | 176 | 34 | 1960 | 1190 |
| 0 | 238 | 218 | 55 | 5110 | 1925 |

Thus the necessary tests can all hold for a family below the target.
The gap is to control the **joint** cost $D+G$ relative to $A$ when
many complementary pairs occur.

## Why a direct sum of directed-cycle inequalities misses the bound

Consider any valid template from [Cycles.cycle_cut](Cycles.lean) with
$m\ge3$ labels. Mark each off-diagonal arc whose assigned set contains
vertex zero. The prefix of length one prevents a marked directed walk
of length two on three distinct vertices. If a largest row has $d\ge2$
marks, every target of that row is a sink. Thus there are at most
$d(m-d)\le m^2/4$ marks. If $d\le1$ the claim follows for $m\ge4$.
For $m=3$ three marks would partition three vertices into digons.

Give sets containing zero weight 1 and all others weight $1/3$.
Their total weight equals $U$ by [Cover.layer_identity](Cover.lean).
With $M$ marked arcs, every template has strict slack
$$
m(m-1)+2M < 3\lfloor m^2/2\rfloor.
$$
[Cover.no_cycle_cover](Cover.lean) rules out every finite nonnegative
rational combination of these template inequalities and individual
upper bounds covering the layer at cost $U$ or less. It allows repeated
sets, overcoverage and a common denominator. The two necessary coverage
checks count total slots and slots on the first star. Each unit upper
bound gets credit for a slot in both counts, even off the star. Templates
of size two are just sums of individual upper bounds.

This obstruction concerns direct weighted covers. The test weights
need not satisfy the original LP's threshold or pair constraints.
Mixed arguments using those constraints, extra inequalities or
integrality remain possible.
