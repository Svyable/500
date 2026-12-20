# Common complements of integer tiles at a prescribed least period

**Sven Hardy Benson** · Research note · 19 December 2026

## Two counts for one compatibility problem

Let $A$ be a finite set of integers. A complement $C$ tiles with $A$ if
every integer has a unique expression $a+c$ with $a\in A$ and $c\in C$.
For tiles of size $m$, fix $P=m(m+1)$. Call a subfamily compatible if
one complement works with every member and has period group exactly
$P\mathbb Z$. The complement can vary between subfamilies.

Compatibility is closed under taking subsets. A **facet** is an
inclusion-maximal compatible subfamily. A **minimal failure** is an
incompatible subfamily whose proper subfamilies all work. We ask how many
facets there can be and how large a minimal failure can be. These questions
have different answers even on four indices.

For the single-shift family below, both quantities are bounded sharply
by $\omega(m)$, the number of distinct prime divisors of $m$. For general
tiles the bounds fail separately. Four tiles of size 14 have four facets.
Six tiles of size 3990 form a minimal failure. All the examples admit a
common lattice complement. It is the requirement of a *least* period that
produces the obstructions.

| Model | Result | Lean source |
|---|---|---|
| Single shift, $m\ge3$ | Sharp Helly number $\omega(m)$ | [#162](https://github.com/Svyable/500/pull/162) |
| Single shift, $m\ge3$ | Exact facet criterion | [#164](https://github.com/Svyable/500/pull/164) |
| Two shifts, $m=14$ | Four facets, $\omega(m)=2$ | [#223](https://github.com/Svyable/500/pull/223) |
| Grid, $m=3990$ | Minimal failure of size six, $\omega(m)=5$ | [#169](https://github.com/Svyable/500/pull/169) |

## 1. The single-shift model

Write $r=m+1$. For a positive divisor $u$ of $m$, take
$$B_u=\{ri+m\mathbf 1_{u\mid i}:0\le i<m\}.$$
For any indexed family of labels $u_i$, a set $S$ of indices works exactly
when there is a prime $p\mid m$ such that $u_i\mid m/p$ for every $i\in S$.

Here is the mechanism. A marker $0<d<m$ divisible by all selected labels
gives a common complement defined by
$x\equiv d\mathbf 1_{r\mid x}\pmod m$. Its period is exactly $mr$.
Conversely, if some selected label is at least three, cover $x+m+r$
for $x\in C$ using that tile. A shifted index $i$ produces a collision
between the unshifted indices 2 and $i+1$ at $x+2r$. An unshifted index
gives $x+m-rj\in C$ for $j=i-1$. Every selected label must divide $j$,
or the points $m,rj$ collide at $x+m$. If no marker exists then $j=0$
always, forcing the smaller period $m$. If all selected labels are at most
two, take $d=2$. Choose a prime dividing $m/\gcd(d,m)$ to get the test.

Each prime thus gives one candidate group. A failed test has a witness
index for each prime, so at most $\omega(m)$ indices suffice. The labels
$p^{v_p(m)}$ give equality. To realize a prescribed nonempty finite
antichain with at most $\omega(m)$ groups, assign one group $G_p$ per
prime, repeating groups if needed. Give index $i$ the product of full
prime powers for which $i\notin G_p$. The prime test recovers exactly
the desired downward closure.

## 2. Four facets from two shifts

**Theorem.** For $u\in\{2,7\}$ and $s\in\{70,42\}$, put
$$A_{u,s}=\{15i+s\mathbf 1_{u\mid i}:0\le i<14\}.$$
At least period 210, a subfamily works exactly when it selects at most
one tile per shift. Hence the maximal families are the four edges of a
four-cycle. In particular their number exceeds $\omega(14)=2$.

**Proof.** Each tile represents every residue modulo 14 exactly once.
Membership of 70 distinguishes the shifts, and membership of 30
distinguishes the labels. Suppose both tiles of shift $s$ share a
complement $C$. For $x\in C$, cover $x+s+15$ with the label-7 tile.
A shifted index $i=0$ or $7$ puts $x+15-15i$ in $C$. Then the unshifted
indices 2 and $i+1$ collide at $x+30$. Otherwise $x+s-15j\in C$ for
$j=i-1$ between 0 and 12. Each label divides $j$, since otherwise $s$
and $15j$ collide at $x+s$. So $j=0$. This forces $C+s\subseteq C$.
Since $s$ divides 210, iteration under period 210 gives equality, a
contradiction to minimality.

For labels $a,b$ at shifts 70 and 42 respectively, take the complement
$x\equiv f(x)\pmod {14}$, where
$$
f(x)=\begin{cases}
a\mathbf 1_{15\nmid x},&a=b,\\
a\mathbf 1_{3\nmid x}+b\mathbf 1_{5\nmid x},&a\ne b.
\end{cases}
$$
Translation by 70 preserves $f$ modulo $a$, and translation by 42
preserves it modulo $b$. For either tile, test $u\mid t-f(t)$ to decide
whether the shift $e$ is $s$ or zero. Then $i\equiv t-f(t-e)\pmod {14}$
is the unique index covering $t$, since $f$ is 15-periodic. Finally,
zero belongs to the complement. Any period $t$ puts $15t$ and $t$ in
the complement. The first forces $14\mid t$, the second $15\mid t$.
Conversely 210 is a period. This proves the theorem.

## 3. A six-tile minimal failure

The four-cycle has only two-element minimal failures. A different
construction separates the Helly bound. Put $m=3990=2\cdot3\cdot5\cdot7\cdot19$
and $n=3991=13\cdot307$. For $i\in\{2,3\}$ and $j\in\{5,7,19\}$ take
the points
$$nx+9799440\mathbf 1_{i\nmid x}+6120660\mathbf 1_{j\nmid x},\qquad 0\le x<m.$$
After deleting cell $(i,j)$ a common complement is
$$z\equiv(m/i)\mathbf 1_{307\nmid z}+(m/j)\mathbf 1_{13\nmid z}\pmod m.$$
For a remaining cell at least one coordinate differs from the deleted
cell. This fixes one divisibility test independently of the unknown index,
then the other. The complement has least period $mn$.

For the converse, let $d$ be a complement difference with $m\nmid d$.
Coprime dilation by a positive integer congruent to 1 modulo $m$ and
$d$ modulo $n$ excludes simultaneous implications
$i\mid d\Rightarrow13\mid d$ and $j\mid d\Rightarrow307\mid d$ for
each cell. Otherwise the dilated tile difference from zero at index
$d\bmod m$ coincides with $d$ modulo $mn$. Consequently each such
difference is divisible by 6 but not 13, or by 665 but not 307.
All complement points must agree modulo 6 or all agree modulo 665.
Indeed a pair disagreeing modulo 6 agrees modulo 665, and any third
point must agree modulo 665 with at least one of the pair.

In the first case differences divisible by 13 are divisible by $m$.
In the second use 307 instead. Calling this factor $q$, cover
$x\pm mq$ for $x\in C$ with a tile dilated by $n$. Its complement
point agrees with $x$ modulo $q$, hence modulo $m$, forcing index zero.
Thus $mq$ is a smaller period. The full formal proof is in the companion
source.

## 4. Scope and provenance

Section 2 is the registry claim. The six declarations in
`comparator.json` cover residues, distinctness, primes, the subfamily
criterion, exact enumeration and the failure of a prime-indexed bound.
The proofs use integer predicates and explicit finite bijections.
Sections 1 and 3 summarize separate Mathlib proofs in the
[pinned companion tree](https://github.com/Svyable/500/tree/5993a8613d7d3b91cd66bd73bd171d2da2c9e768/novel/426-period-spectrum).
No smallest example, general optimal bound or historical priority is claimed.

[Sands (2004)](https://doi.org/10.1016/j.jalgebra.2003.08.021) concerns
periodicity of individual cyclic factors. Here each tile in Section 2
is itself invariant modulo 210 under translation by $15u$.
[Łaba and Zakharov (2025)](https://doi.org/10.1112/blms.70023) study
minimal tiling periods. [Hu, Wang, Wang and Zhu (2026)](https://arxiv.org/abs/2611.22849)
treat prime-power tile sizes. These are background references.
The questions here concern simultaneous complements for indexed families.

The author directed the research with substantial AI assistance in
construction, formalization and exposition. No independent human review
is claimed. Run `bash verify.sh` with Lean 4.36.0 and Python 3.
