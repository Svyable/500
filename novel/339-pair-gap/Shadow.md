# An exact reduction to complements of disjoint pairs

**Status.** The equivalence and the reconstruction below are proved in
Lean for every rank $r\ge2$. The resulting shadow inequality is open.
This addresses the $n=3r+1$ base case for three disjoint edges in
[Bence-Muk, Proposition 3.2](https://arxiv.org/pdf/2612.17085v1).
It builds on the [rectangle count](Charge.md). No fractional assumption
or shifting hypothesis enters the equivalence.

## One remaining inequality

Fix a set $T$ of size $3r-1$. Take any family $A$ of $r$-sets on $T$.
Form a family of $(r-1)$-sets
$$
Z=\{T\setminus(a\cup b):a,b\in A,\ a\cap b=\varnothing\}.
$$
Count each complement once, regardless of how many pairs give it.
Let $\partial Z$ be the family of all $(r-2)$-subsets of members of $Z$.
Write $U=\binom{T}{r-1}\setminus Z$ and
$W=\binom{T}{r-2}\setminus\partial Z$.

Call $A$ **closed** here if every $u\in U$ has all its one-point
extensions in $A$. Equivalently, every missing $r$-set has all its
$(r-1)$-subsets in $Z$.

[Hall.shadow_iff](Shadow.lean) proves that the two-star bound for all
matching-free families on $T\cup\{x,y\}$ is equivalent to the following
statement for all closed $A$ on $T$.
$$
\boxed{|A|\le 2|Z|+|\partial Z|.}
$$
The Lean index is $k=r-2$. The functions `blocked`, `avail` and `lower`
are identified with the sets above by `blocked_iff` and `shadow_eq`.

**From a violation to a family.** Take $A$, all $x+u$ and $y+u$ for
$u\in U$, and all $x+y+w$ for $w\in W$, where $+$ denotes adjoining a
point. The family has no three pairwise disjoint members. Its excess
over $\binom{3r+1}r-\binom{3r-1}r$ is exactly
$|A|-2|Z|-|\partial Z|$. See [Hall.realize](Compress.lean) and
[Hall.count_identity](Shadow.lean). Closure is essential to this
argument. For example, a tail consisting of one edge has $Z=\varnothing$
and violates the displayed inequality, but fails closure.

## From an arbitrary violation to a closed one

Start with a counterexample maximizing the number of edges avoiding
$x,y$. Its tail is $A$. Every selected edge $x+u$ forces $u+i\in A$
for every $i\in T\setminus u$. Otherwise shift $x$ towards $i$ on the
whole family, retaining pairs of sets when both are already selected.
This preserves size and matching freedom while strictly enlarging the
tail. The argument also works for $y$. Theorems `compress_size`,
`compress_free` and `force` in [Compress.lean](Compress.lean) check the
simultaneous shift.

A core $u\in U$ has no disjoint pair of tail edges outside it. Two
cores $u,v\in U$ conflict when they are disjoint and some $a\in A$
misses both. Write $N(S)$ for the neighbors of $S\subseteq U$.
Given the selected left cores $S$, we can take all right cores in
$U\setminus N(S)$ and all double cores in $W$. These are precisely
the remaining restrictions because three tail edges cannot fit in
$T$. Theorems `upper`, `fill_free`, `fill_tail` and `fill_lower` in
[Hall.lean](Hall.lean) implement the two directions.

Every selected left core $u$ is full by maximality. If it conflicts
with $v$, there is one point $i$ outside $u,v,a$. Now $u+i$ and $a$
are a disjoint tail pair avoiding $v$, impossible. Thus $N(S)$ is
empty. Take every right core. The family still violates the bound
and still has maximal tail size. By right compression, every core
in $U$ is full. This proves closure. See `maximal_closed` and
`closed_iff`. In particular the proof never assumes that a
counterexample was shifted to begin with.

## A second exact test for arbitrary fixed tails

If one wants to keep $A$ fixed, closure need not hold. Let
$b=|A|+|U|+|W|$. The maximum completion size is
$$
 b+\max_{S\subseteq U} (|S|-|N(S)|).
$$
[Hall.bound_iff_expansion](Hall.lean) checks the comparison with every
integer bound $M$. By Mathlib's finite Hall theorem this is at most $M$
exactly when $b\le M$ and there is an injection from $U$ to its copy
on the right plus $M-b$ dummy slots. A real assignment must follow a
conflict edge. [Hall.safe_count](Defect.lean) shows
$|A|+|U|\le2\binom{3r-1}{r-1}$ by averaging complementary pairs,
so $b$ is automatically at most the two-star target.
[Hall.layer_iff](Defect.lean) gives the resulting single assignment test.

The [rank-four example](Charge.md) previously survived all the local
and global necessary tests. The independent [integer replay](replay_hall.py)
finds a matching and a Hall witness of equal deficiency for each
symmetry class of vertex pairs. It reconstructs and checks a maximizing
family in each case.

| Heads among first eight | Tail size | Available cores | Dummy allowance at 385 | Deficiency | Best completion |
|---:|---:|---:|---:|---:|---:|
| 2 | 115 | 155 | 70 | 35 | 350 |
| 1 | 175 | 119 | 70 | 35 | 350 |
| 0 | 238 | 56 | 91 | 56 | 350 |

## Rank descent and a testable strengthening

For every closed tail, both $U$ and $W$ avoid three disjoint edges.
See [safe_free](Compress.lean) and [lower_free](Shadow.lean).
If the rank $r-2$ two-star bound holds on $T$, applying it to $W$
gives $|\partial Z|\ge\binom{3r-3}{r-2}$. Thus a sufficient estimate is
$$
 |A|-2|Z|\le\binom{3r-3}{r-2}.
$$
[Hall.rank_step](Shadow.lean) keeps both hypotheses explicit. The
estimate is sharp for the tail consisting of the sets meeting a fixed
two-element subset. The lower-rank hypothesis is on $3r-1$ vertices,
five above three times the lower rank.

**Computational evidence.** The replay tested all 1,024 rank-two tails
(263 closed), all 2,431 shifted rank-three tails (496 closed), and
504,999 threshold parameter triples through rank 100. In the last test
$A$ consists of sets meeting a prefix of size $p$ in at least $t$
places, with $1\le t\le r$ and $3t-1\le p\le3r-1$.
A core is blocked precisely when the complement contains at least $2t$
prefix points. Every available core then contains at least $p-2t+1\ge t$
prefix points, which verifies closure. Only $p=2,t=1$ attained equality
in this parameter range. These searches do not settle arbitrary closed tails.

Run `bash check.sh` for the build, axiom checks, kernel replays and all
independent Python checks.
