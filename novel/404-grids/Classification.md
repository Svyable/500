# Exact common periods of integer tilings

**Proof manuscript.** The general argument below is written mathematics. The
[Lean template](Grid.lean.in) has separate, concrete instantiations. A successful
run on finitely many inputs is not a formal proof of the universal claim.

## Statement

Fix a cardinality $m\ge2$. Test a finite nonempty family of $m$-element
integer sets for the existence of one common translation complement of
**least** period $P>0$, with unique representations in every tiling.
A Helly bound must be independent of $P$ and the family.

* For a prime power, testing all subfamilies of at most two members suffices.
* Otherwise, for each $k\ge1$ there is a family of $k+2$ distinct tiles
  with no such complement, although each deletion has one for the same $P$.

The first assertion is the [anchor theorem](../426-period-spectrum/Anchor.lean).
We give the second argument here. It extends the
[six-element construction](../404-no-helly/Solution.lean).
The period may depend on the family length. Ordinary simultaneous tiling
is possible throughout.

## The construction

Split $m=uv$ with $2\le u<v$ coprime by taking one full prime-power
factor and the product of the others, swapping if necessary. Choose distinct
odd primes $X,Y,Z,r_1,\ldots,r_k$ outside the support of $m$.
Put $R=\prod r_i$, $N=XYZR$, and $P=mN$. Work in

$$G=\mathbb Z/N\times\mathbb Z/u\times\mathbb Z/v.$$

By CRT this is the integers modulo $P$. Lift each tile point to its
representative in $[0,P)$. A complement modulo $P$ pulls back to the
integers, and conversely a $P$-periodic integer complement descends.
Representation counts agree because each tile point has one chosen lift.
Least period $P$ means precisely trivial translation stabilizer in $G$.

Write $[i=0]$ for a zero indicator and take
$$T(a,b)=\{(a[i=0]+b[j=0],i,j): i\in\mathbb Z/u,\ j\in\mathbb Z/v\}.$$
All tiles have $m$ points. Set
$$A=N/X,\quad B=N/Y,\quad D=N/Z,\quad E_i=N/r_i.$$
Use $T(A,B), T(0,D)$ and all $T(E_i,0)$. The zero graph
$\{(n,0,0)\}$ is an ordinary common complement.

## Graph test

Suppose a common complement exists for the full family. It has $N$
points by counting. No two can lie over the same $n$. Indeed, if their
row labels differ, use $T(0,D)$ and align the rows freely and the columns
using two nonzero column offsets. Such offsets realize every column
difference since $v\ge3$. This gives a collision. If only their columns
differ, $T(E_1,0)$ allows the same row offset on both sides and arbitrary
column offsets, again a collision. Thus write the complement as a graph
$(n,p(n),q(n))$.

Here is an exact test for any graph to complement $T(a,b)$.

1. $p$ has period $a$ and $q$ has period $b$.
2. At every $n$, either $p(n-b)=p(n)$ or $q(n-a)=q(n)$.

For necessity, if $p(n)\ne p(n+a)$, choose row offsets zero and
$p(n)-p(n+a)$ respectively, and align the columns with nonzero offsets.
This is a collision. When $u\ge3$ the symmetric argument gives the
second period. For $u=2$, the second period follows directly for a pure
tile ($a=0$ or $b=0$). For the crossed tile we give the argument below.
We only assert the test when $a$ has odd order, as it does throughout
our odd horizontal group.

If $p(n+b)=p(n)$, align with equal nonzero row offsets. A column
difference would give a collision using column offsets zero and
$q(n)-q(n+b)$. Otherwise the row at $n+b$ differs from those at
both $n+a$ and $n-a$. Then
$$q(n+a)=q(n+b)=q(n-a).$$
Indeed for the first comparison put the nonzero row offset and zero
column offset at $n+a$, and the zero row offset and nonzero column
offset at $n+b$. Both sums have first coordinate $n+a+b$.
For the second comparison put both zero offsets at $n-a$ and both
nonzero offsets at $n+b$. The common first coordinate is $n+b$.
In either case the nonzero offsets are chosen to cancel the label
differences if both are nonzero. The row change persists along the
whole $a$-orbit. Thus $q$ is invariant there under $2a$, hence under
$a$ by odd order. This proves the period $b$ and also the second
condition by applying the row-change argument at $n-b$ and using
the newly proved $b$-periodicity.

Conversely, to represent $(n,s,t)$ the tile offsets must satisfy
$$i=s-p(n-b[j=0]),\qquad j=t-q(n-a[i=0]).$$
These are the original equations after dropping periods. Condition 2
makes one right side constant, so exactly one pair solves them.

## Why the full family fails

The row has periods $A,E_1,\ldots,E_k$, hence their gcd $YZ$.
The column has periods $B,D$, hence their gcd $XR$.
If the row never changes under $B$, then $(B,0,0)$ stabilizes the graph.
Otherwise choose a row change under $B$. It recurs on one residue
class modulo $YZ$. At every such location the graph test forces
column invariance under $A$. Since $YZ$ and $XR$ are coprime, this
class hits every residue modulo the column period $XR$. Consequently
$(A,0,0)$ stabilizes the graph. Both shifts are nonzero in $G$.

## Every deletion works

Factor $N=ML$ with $\gcd(M,L)=1$ and choose $r\mid M$ as follows.

| Deleted tile | $M$ | $L$ | $r$ |
|---|---:|---:|---:|
| $T(A,B)$ | $Z$ | $XYR$ | $1$ |
| $T(0,D)$ | $YZ$ | $XR$ | $Z$ |
| $T(E_i,0)$ | $YZr_i$ | $XR/r_i$ | $r_i$ |

Take $p(n)=[M\mid n]$. Take $q(n)=[L\mid n]$, except set $q(n)=0$
on multiples of $r$ when $r>1$.

For every surviving tile, $M\mid a$, $L\mid b$ and $r\mid b$.
These give the two periods. For a pure tile the other condition
is automatic. When the crossed tile survives, $r>1$.
If $r\mid n$, both column values at $n,n-A$ vanish. Otherwise
both row values at $n,n-B$ vanish. The graph test applies.

Finally, if $(s,i,j)$ stabilizes the graph, iterating $m$ times gives
the horizontal period $ms$. Since $\gcd(m,N)=1$, $s$ itself is a
horizontal period. Comparing the row at zero forces $M\mid s$.
Comparing the column at $L$ forces $L\mid s$ since $q(L)=1$.
Thus $N\mid s$ and a graph cannot have a nonzero purely vertical
stabilizer. The least period is exactly $P$. A repeated tile would
make its deletion witness work for the full family, so all are distinct.

## Scope and provenance

This is a family statement. The individual prime-power period problem
is treated by [Hu, Wang, Wang and Zhu](https://arxiv.org/abs/2611.22849).
No literature priority claim is made here. The elementary graph proof
uses arbitrary auxiliary primes. The executable specializations instead
choose congruences that simplify the explicit integer CRT formulas.
