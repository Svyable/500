# A factorial supply of winning second placements

**Written proof for independent checking.** Let $n$ be the common dimension and number of rounds. Fix the first basis in order. Assume the signed completion score of at least one second placement is nonzero. Then at least

$$\lfloor n/2\rfloor!\,\lceil n/2\rceil!$$

distinct second placements have nonzero score and hence win online. For $n=p+1$ in characteristic an odd prime $p$, the existence input follows from the earlier second-placement theorem. This gives 36 in dimension six, 576 in dimension eight and 518400 in dimension twelve. The statement counts permutations, with no restrictions on later bases and no subsequent vetoes.

## Three free positions

Keep the first row fixed. At position $j$ of the second row prescribe an arbitrary vector $v_j$. Sum the products of column determinants over all placements of the remaining $n-2$ standard bases, multiplying each summand by the product of the signs of **only those remaining rows**. Call this $F(v_1,\dots,v_n)$. It is multilinear in the $n$ vectors. For an actual second permutation $r$ of a basis $B$, the repository's locked score is

$$w(r)=\operatorname{sgn}(r)\,F(B_{r(1)},\ldots,B_{r(n)}).$$

Indeed only the prescribed permutations of the first two rows survive the locks. The missing second-row sign matters when expanding a sum.

**Vanishing.** If a vector $v$ occurs at three positions, $F=0$. This is immediate for zero. Otherwise choose a basis containing $v$ and use it at every remaining row. Alternating multilinearity in each of those bases multiplies the old sum by a nonzero determinant to power $n-2$. In each new summand the $n-2$ remaining copies of $v$ must avoid the three prescribed columns and one another to keep every determinant nonzero. There are only $n-3$ available columns. Thus each product vanishes.

**Polarization.** Hold all positions outside a triple fixed. For the three original vectors $u_1,u_2,u_3$ and each subset $E$ of their indices put $v_E=\sum_{i\in E}u_i$. The sum

$$\sum_{E\subseteq[3]}(-1)^{3-|E|} F(\ldots,v_E,\ldots,v_E,\ldots,v_E,\ldots)$$

vanishes. Expand by multilinearity. Every ordered triple omitting an index cancels by toggling that index. The six bijections each remain with coefficient one. There is no division by six, including in characteristic three. Consequently the sum of $\operatorname{sgn}(s)w(s)$ over all six rearrangements $s$ is zero. If the initial permutation has nonzero score, at least one **different** rearrangement has nonzero score.

## Counting by restriction

Let $S$ be any nonempty family of permutations with this property for all triples of a set $U$ of $m$ available positions. No conditions on the ambient label set are needed. Fix $r\in S$. Choose $i\in U$ maximizing the number $d$ of labels seen at a single available position. Let $T$ consist of the positions $j\in U$ for which $r(j)$ is never seen at $i$. Then $|T|\ge m-d$ and $i\notin T$.

If $T$ is nonempty, fix $j\in T$. For each $k\in T$ different from $j$, the alternative to $r$ on $i,j,k$ must fix $i$, so it swaps $j$ and $k$. Thus $j$ sees all $|T|$ distinct labels $r(k)$, including its original one. Hence $|T|\le d$, also true for empty $T$. This proves $d\ge\lceil m/2\rceil$.

Partition $S$ by the image of $i$. Each of the $d$ fibers inherits the three-position property on $U\setminus\{i\}$. Induction from the empty set gives at least $\prod_{t=1}^m\lceil t/2\rceil=\lfloor m/2\rfloor!\lceil m/2\rceil!$ permutations. Apply this with all $n$ positions. The abstract counting inequality is best possible by allowing permutations separately inside two balanced blocks. Every triple contains two positions of the same block. No optimality claim is made for the actual online game.

## Scope

This argument uses neither a signed intercalate identity nor a moment hypothesis on the transition. It builds on the signed placement method and online continuation already used in #85. Independent review should check the free-row determinant factor, the distinction between $F$ and the locked score, and the inheritance of the triple condition by each fiber.
