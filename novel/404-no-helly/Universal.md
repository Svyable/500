# Universal compatibility at every non-prime-power size

Fix a finite labelled vertex set and a downward-closed family of subsets containing the empty set. For **each** integer $m$ having at least two distinct prime factors, there are distinct $m$-element integer tiles, one per vertex, and a single $P$ such that a nonempty subfamily admits a common complement of **least** period $P$ exactly when it belongs to the family. All tiles admit $m\mathbb Z$ as an ordinary common complement. In particular the size can stay six as the number of facets grows.

This combines the goals of [#157](https://github.com/Svyable/500/pull/157) and [#258](https://github.com/Svyable/500/pull/258). The new ingredient is that a single shift per vertex can encode every missing facet simultaneously. The obstruction needs no auxiliary tile.

## A criterion for one family of tiles

Write $m=AB$ with coprime $A\ge2,B\ge3$. Take odd $M>1$ and $L>1$ with $A,B,M,L$ pairwise coprime. Work in CRT coordinates modulo $P=ABML$, in the order $(i,j,x,y)$ of these four moduli. For a shift $a$ modulo $M$ take

$$
T_a=\{(i,j,-a[i=0],-[j=0]):i\in\mathbb Z_A,\ j\in\mathbb Z_B\}.
$$

Use any integer lifts. The projection modulo $m$ is bijective, proving the lattice claim. Unique sums modulo $P$ are equivalent to integer tiling by the periodic lift of the complement, by reducing and then lifting the unique tile summand. Trivial translation stabilizer is equivalent to least period $P$.

**Criterion.** A nonempty list of these tiles works at least period $P$ iff $\gcd(M,a_1,\ldots,a_t)>1$.

If a common divisor $r>1$ exists, take the graph over $(x,y)$ with labels
$$
p=[r\mid x\ \text{and}\ y=0],\qquad q=[x=1\pmod M].
$$
The residue modulo $r$ of the target base $x$ is unchanged by the tile. On residue zero, $q=0$, so determine the tile's $j$, recover $y$, determine $i$ and recover $x$. Else $p=0$ and the reverse order works. A stabilizing translation multiplied by $ML$ is label-only and hence zero on a graph. Coprimality kills the original label components. The support of $q$ then fixes $x$, and that of $p$ fixes $y$.

Conversely suppose the shifts generate $\mathbb Z_M$. Let $C_{ij}(x,y)$ be the indicator of any common complement. For each shift and target binary or more generally $A$-ary label $i$, put
$$
E_{ij}(x,y)=\sum_{k\ne i} C_{kj}(x,y)+C_{ij}(x+a,y).
$$
These are counts after adding the first tile factor. For fixed $x,i$ write $D(y)=\sum_j E_{ij}(x,y)$. Unique coverage of target $j$ gives
$$
D(y)-E_{ij}(x,y)+E_{ij}(x,y+1)=1.
$$
Summing yields $(B-1)D(y)+D(y+1)=B$. Subtract the constant solution 1. Iteration around the cycle multiplies the difference by $(-(B-1))^L\ne1$, so $D=1$ and each $E_{ij}$ is independent of $y$.

Summing $D=1$ over $i$ gives $(A-1)F(x,y)+F(x+a,y)=A$ for $F=\sum_{ij} C_{ij}$. The same argument gives $F=1$, since the order of $a$ is odd even when $A=2$. Thus the complement is a graph with labels $p,q$. The equation $D=1$ now says $[p(x+a,y)=i]=[p(x,y)=i]$. Generation makes $p$ a function of $y$ alone.

If $p$ is constant, choose $i$ different from that constant. Then $E_{ij}=[q(x,y)=j]$, so the graph has a period along $y$. Otherwise fix any $y$ and choose $z$ with $p(z)\ne p(y)$. Comparing $E$ at these two levels, first at $i=p(y)$ and then at $i=p(z)$, gives
$$
q(x+a,y)=q(x,z),\qquad q(x,y)=q(x+a,z).
$$
Consequently $2a$ is a period in $x$ at every level. As $M$ is odd these doubled shifts generate the whole group. Translation by one along $x$ stabilizes the graph. Both cases exclude least period $P$.

## Encoding the complex

Choose a different odd prime $r_F$ coprime to $m$ per maximal face $F$, including the empty facet if it is the only one. Set $M=\prod_F r_F$ and choose a fresh prime $L$ coprime to $mM$. For each vertex $v$ set $a_v=\prod_{F\ni v}r_F$, empty product 1. A common prime with $M$ survives precisely when all selected vertices lie in one facet. The criterion proves the assertion. Vertices with identical incidence can use different integer lifts by adding distinct multiples of $P$ to canonical representatives. If distinct residues are desired, add a fresh prime factor to $M$ and prescribe distinct nonzero shift residues there by CRT.

## Formal scope

Universal.lean proves the obstruction for $A=2,B=3$ on the periodic coordinate grid. Its index $i$ is the unshifted input label, hence the target is $1-i$. It allows arbitrary nonnegative integral multiplicities, assumes only odd horizontal period, exact coverage and generation, and does not require vertical periodicity. Run `python3 universal.py` to check the overlapping facets {1,2} and {2,3} by direct integer addition and prime-order stabilizer tests at sizes 6, 15, 20 and 14. The CRT transfer, incidence encoding and general-size argument are on paper. AI-assisted work. No historical priority claim.
