# A larger asymptotic second-round quota via rigid mark fibers

**Written argument for review.** This is a separate, unformalized strengthening. Its hypotheses concern the support of a normalized two-row score. It makes no claim about historical priority or the exact minimum.

Let $p=2m-1$ be an odd prime, $m\ge3$, and write $n=2m$, $Q=((m-1)!)^2$, $q=\lfloor m/2\rfloor$. Then the proposed lower bound is

$$
|S|\ \ge\ \bigl(2m^2+(m-1)q\bigr)Q.
$$

The coefficient of $m^2Q$ tends to $5/2$. The result beats $(2m^2+2m-2)Q$ whenever $m\ge6$, starting at $p=11$. By `Branching.upgrade` this many choices of the second permutation retain all subsequent adaptive veto quotas.

## Assumptions and notation

Let $D$ have row and column sums one over a field of characteristic $p$. Let $S$ be a family of permutations of $n$ slots to $n$ labels with the following two properties.

1. For distinct $x,y$ and distinct $i,j$, if $D_{xj}+D_{yi}\ne0$ then some $r\in S$ has $r(i)=x,r(j)=y$.
2. For every $r\in S$ and every set $U$ of at least three slots, some other member of $S$ agrees with $r$ outside $U$.

These are exactly the consequences of `Branching.transitions`, `Branching.cover`, and `Branching.triples` needed below. The same properties hold upon transposing $D$ and inverting every permutation. For coverage, exchange the roles of slots and labels. For exchange, pull the permitted label set back through the reference permutation.

Write $F_{xi}$ for the fiber $r(i)=x$ and $T_{xi}=|F_{xi}|$. A pivot $(x,i)$ is **good** if $T_{xi}<(m+q)Q$ and **bad** otherwise. Every nonempty fiber with two specified images has size at least $Q$, by `count_on` applied to its $2m-2$ remaining slots and `quota_two`.

For a direct proof of this last fact, consider any nonempty fiber with $t$ unfixed slots and $t$ remaining labels. If $t>0$, some slot has at least $\lceil t/2\rceil$ possible labels. Otherwise every slot misses more than half of the labels, so any two slots share a missing label. Given a permutation in the fiber, exchange the two slots together with the position carrying that missing label. This third position must stay fixed, forcing the two slots to swap. Thus every label could occur in every slot, a contradiction. Fixing the slot with at least $\lceil t/2\rceil$ choices partitions the fiber into that many or more nonempty fibers on $t-1$ slots. Iterate down to $t=0$ to obtain the product $\prod_{t=1}^{2m-2}\lceil t/2\rceil=Q$.

Consequently in a good fiber each remaining slot has at most $L=m+q-1$ possible labels, and each remaining label has at most $L$ possible slots. In particular $L<p$.

Suppose for contradiction that $|S|<B Q$ with $B=2m^2+(m-1)q$. We have $p(m+q)-B=m(q-1)\ge0$.

## Binary palettes and signs

Fix a row $x$, a value $u$ in it and a pivot $i$ after whose deletion that value still occurs. For $G=\{j\ne i:D_{xj}\ne u\}$ one has $T_{xi}\ge |G|Q$. Indeed, if another label $y$ has $D_{yi}=-u$ then all of $G$ is available to $y$. Otherwise fix a remaining slot of value $u$. Each of the $p$ remaining labels occurs there in some member of the fiber. This is `out_lower`.

A singleton value forces at least $p(p-1)Q$ by summing over all pivots except its own. This is at least $BQ$ since $p-1\ge m+q$. If a row has three or more values, choose a least frequent one, occurring $s\le2m/3$ times. We already have $s\ge2$. Summing over all pivots gives $p(n-s)Q$. For $m\ge5$,
$$
p(n-s)\ge (2m-1)\frac{4m}{3}\ge 2m^2+(m-1)\frac m2\ge B,
$$
where the middle difference equals $m(m-5)/6$. For $m=3,4$ the inequality $s\le 2m/3$ gives $s\le2$, hence $p(n-s)\ge20,42$ respectively, versus $B=20,38$. Thus three values are impossible. The same arguments apply to columns.

A constant row has value one, as $n=1$ in the field. It must have a good pivot, since $n(m+q)> B$. At such a pivot every other label in its column must have value $-1$, or that label would have $p$ possible slots. The original entry $1$ would then be a singleton column value, since $p$ is odd. Hence every row and column has precisely two distinct values.

Write the row frequencies as $g=m+\delta$, $h=m-\delta$ with $g\ge h\ge2$. The bound from $G$ using the less frequent value gives $gQ$ at each minority pivot, $(g-1)Q$ at each majority pivot, and $pgQ$ in total. If the two counts are equal, every pivot has the stronger bound $mQ$, by using its own value.

Every row has strictly fewer than $h$ bad pivots. For $\delta=0$ this follows from the baseline $2m^2Q$ and a surcharge of $qQ$ per bad pivot. If $\delta\ge q$, already $pg\ge p(m+q)$. For $1\le\delta<q$, each bad pivot costs at least $(q-\delta)Q$ extra, and

$$
pg+h(q-\delta)-B=(\delta-1)(m+\delta-q)\ge0.
$$

At a good pivot $(x,i)$, all the other entries of column $i$ are negatives of the two row values, since otherwise a label sees every remaining slot. Since neither column value is a singleton, the entire column has this negative palette. The row has a good pivot of each value. Therefore its two values are exchanged under negation and equal $\{a,-a\}$ for some nonzero $a$. At any one good pivot the entire column has this palette, so every row has the same palette (every row already has a sign pair, and meets this column). Balanced multiplicities would give row sum zero. Choose the sign of $a$ so it is the majority value in one row. The count of $a$ in each row and column is the same because the differences of these counts multiply $2a$ to zero and their absolute values are less than $p$. Thus $g\ge m+1$ is the common count of positive entries (value $a$), and $h$ is the common count of negative entries (value $-a$).

## Rigidity inside a good fiber

Fix a good pivot $(x,i)$. Among remaining slots and labels let $G$ and $Y$ denote the respective positive sets in row $x$ and column $i$. They have the same cardinality $b\in\{g-1,g\}$, where $m\le b\le L$. Write $H,Z$ for their respective complements among the remaining slots and labels. Every edge in $G\times Y$ and $H\times Z$ occurs in the fiber by property 1.

Each slot in $G$ misses at least $p-L=m-q$ labels in this fiber, all from $Z$. Since
$$
|Z|=p-b\le m-1<2(m-q),
$$
any two distinct slots $j,k\in G$ share a missing label $z$. For **any** member $r$ of this fiber let $s=r^{-1}(z)$. Then $s$ is distinct from $i,j,k$. Apply property 2 to $\{j,k,s\}$. The alternative permutation is still in the fiber, and $z$ can go to neither $j$ nor $k$. Hence it agrees with $r$ at $s$, forcing the pure transposition of $j$ and $k$.

No label in $Z$ can occur at any slot in $G$. Otherwise these transpositions put it everywhere in $G$ and it already occurs everywhere in $H$, exceeding degree $L$. Thus every member maps $G$ to $Y$ and $H$ to $Z$. Any pair in $H$ can also be swapped, by exchange with a third slot in $G$. We have proved both

- $D_{xk}=D_{r(k),i}$ for every $k\ne i$ and every $r\in F_{xi}$,
- any two positions other than $i$ having the same value in row $x$ can be swapped inside $F_{xi}$.

## Incompatibility at different pivots

Fix row $x$. For each good positive pivot $(x,i)$ form $A_i=\{y:D_{yi}=-a\}$, of size $h$. Take any $y\in A_i$. The row $y$ has fewer than $h$ bad pivots, so some $j$ with $D_{xj}=-a$ has $(y,j)$ good. Since $i\ne j$, $x\ne y$ and $D_{xj}+D_{yi}=-2a\ne0$, coverage supplies $r$ with $r(i)=x$ and $r(j)=y$.

For $k,l$ outside $\{i,j\}$ with equal values in row $x$, swap the two slots in $F_{xi}$. Both permutations still lie in $F_{yj}$. Applying its equality above gives $D_{yk}=D_{r(k),j}=D_{r(l),j}=D_{yl}$. Thus row $y$ is constant on each sign class of row $x$ off $\{i,j\}$. Both rows retain both signs there since $h=m-\delta\ge m-q+1\ge3$ and $g\ge m+1$. Therefore these rows agree there or are opposite. Each row lost at most one positive entry because $D_{xj}=D_{yi}=-a$. They cannot be opposite, since each has at least $g-1\ge m$ positive entries left and only $2m-2$ slots remain. In particular $D_{yi'}=a$ at every other good positive pivot $(x,i')$.

Consequently the sets $A_i$ are pairwise disjoint inside the $2m-1$ labels different from $x$. There are at least $g-h+1=2\delta+1$ good positive pivots. This is impossible since
$$
(2\delta+1)h - (2m-1) = (2\delta-1)(h-1)>0.
$$
This proves the proposed bound.
