# An operator obstruction for arbitrary subdivisions of the 256 blocks

This extends [the binary lift argument](Rigidity.md) to a different class of competitors. Block sizes, signs and notation for the finite masks follow that note. The argument below is written mathematics using the same [finite rectangle check](check_rigidity.py). It makes no claim of optimality over all graphons.

Fix $1/2\le p<1$ and $t=1-p$. Subdivide each original block $x$ into any finite number of pieces of positive relative weights. Preserve the mean from every piece to each original block. Write $W$ for the resulting symmetric red probabilities and $W_1$ for the canonical binary lift of nütz. Fixed pairs cannot change. On a variable pair define

$$
 W_{xy}(a,b)=p+t\sigma_{xy} A_{xy}(a,b).
$$

Here $a,b$ are pieces and $\sigma$ is the canonical sign. Regard a kernel as an operator from the weighted real $L^2$ space on the second block to that on the first, using the relative weights in the average. Both conditional means of $A_{xy}$ vanish and $A_{yx}=A_{xy}^*$. Write $\|\cdot\|$ for the Hilbert–Schmidt norm.

**Theorem.** Let $\mathcal E$ be the 2,048 unordered variable pairs. Then

$$
D(W)-D(W_1)\ge
\frac{120t^4(64-32t^2)}{256^5}
\sum_{xy\in\mathcal E}\left(1-\|A_{xy}^* A_{xy}\|^2\right).
\tag{1}
$$

Thus a strict improvement requires the **average fourth power of the Schatten 4-norm** to exceed one. Individual interactions can exceed one while the average test still rules out a gain. A stronger obstruction in (4) averages Gram operators on each twin cluster before taking their squared norms.

In particular **no family of rank-at-most-one perturbations can improve the lift**, even when every pair uses its own directions. Indeed the normalized blue kernel $1-\sigma_{xy} A_{xy}$ is nonnegative with row and column averages one. Jensen's inequality followed by averaging gives an $L^2$ contraction. On mean-zero vectors it acts as $-\sigma_{xy} A_{xy}$, and $A_{xy}$ kills constants. Thus every singular value of $A_{xy}$ is at most one. For rank at most one the sum of fourth powers is at most one as well. Some interaction of rank at least two is necessary for a strict improvement.

## The surviving products

Use the expansion and multiplicities in [Rigidity.md](Rigidity.md). For a four-cycle with opposite labels $x,z$ and $i,j$, replace the scalar product of four amplitudes by

$$
 T_{xz;ij}=\operatorname{tr}(A_{xi} A_{zi}^* A_{zj} A_{xj}^*)
 =\langle A_{xi} A_{zi}^*, A_{xj} A_{zj}^*\rangle
 =\langle A_{xi}^* A_{xj}, A_{zi}^* A_{zj}\rangle.
$$

This follows by summing over the four independent piece labels, also when old labels repeat. For the canonical binary lift $T=1$. Let $L,G$ be the weighted red and blue sums of $1-T$, respectively, with the same multiplicities as in that note. The sign products on the rectangles give the four-cycle difference $120t^4(L-G)/256^5$.

The only other possible terms, of shape $K_{2,3}$, are nonnegative in total and vanish for the canonical lift. Red is impossible by the common-cluster count. For blue the two vertices must be in one cluster $X$, and the three in one neighboring cluster $Y$. Fix the three labels and their pieces. For each of the two remaining vertices, sum over $x\in X$ and average over its pieces the product of its three changes in blue probabilities. The two factors are identical, so their product is a square. The internal blue edge weights on both sides are one. This proves

$$
D(W)-D(W_1)\ge 120t^4(L-G)/256^5.
$$

## Vector accounting

For each variable pair of four-element clusters $X,Y$, oriented with $X$ on the left, put

$$
\begin{aligned}
 B_{xi}&=A_{xi}^* A_{xi},\qquad u_x^{ij}=A_{xi}^* A_{xj},\\
 H&=\tfrac1{16}\sum_{x\in X,i\in Y}\|B_{xi}\|^2,\\
 Q&=\tfrac14\sum_{i\in Y}\left\|\tfrac14\sum_{x\in X}B_{xi}\right\|^2,\\
 P&=\tfrac1{16}\sum_{i,j\in Y}\left\|\tfrac14\sum_{x\in X}u_x^{ij}\right\|^2 .
\end{aligned}
$$

We have $H\ge Q\ge P$. The first inequality is Jensen. For the second, put $C_i=\tfrac14\sum_x A_{xi}^* A_{xi}$ and observe

$$
 \left\|\tfrac14\sum_x A_{xi}^* A_{xj}\right\|^2
 \le \tfrac12(\|C_i\|^2+\|C_j\|^2).
$$

Indeed stack the four operators $A_{xi}/2$ vertically into $S_i$. The left side is $\langle S_i S_i^*,S_j S_j^*\rangle$ and $\|S_i S_i^*\|=\|C_i\|$.

For four vectors $w$ write $V(w)=\sum_x\|w_x-\bar w\|^2$. Define

$$
 J=\sum_{i<j}\left(\sum_x(1-\|u_x^{ij}\|^2)+V(u^{ij})\right)
   =24-32P+8Q .
$$

The identity follows since the summand is $4-4\|\bar u^{ij}\|^2$. Also $\sum_i V(B_{\cdot i})=16(H-Q)$.

All vector inequalities in the first square count in [Rigidity.md](Rigidity.md) follow from $2\langle u,v\rangle\le \|u\|^2+\|v\|^2$. They apply unchanged to $a_i=A_{xi}A_{zi}^*$ on one right cluster and $b_i$ on the other. The off-diagonal matching inequality therefore gives the same coefficients 8 and 12. Apply the second vector inequality across the two left clusters to $u_x^{ij}$ for coefficient 8. For coefficient 12 use $\|A_{xi}A_{zi}^*\|^2=\langle B_{xi}, B_{zi}\rangle$ and apply that same inequality to $B_{\cdot i}$, retaining the variance. There are three squares per cluster pair. Summing over all 128 cluster pairs gives

$$
 L\ \ge\ \sum_{X,Y}\big[48J+72\cdot16(1-Q)\big].
\tag{2}
$$

These identities allow vectors longer than one. In particular no replacement of a coefficient by a larger number multiplying a potentially negative deficit is valid.

For blue use $a=24+8t^2$, $b=8+8t^2$, $c=56+8t^2$. With $i\ne j$, the matching estimate uses $2(1-\langle u,v\rangle)=1-\|u\|^2+1-\|v\|^2+\|u-v\|^2$. The six distinct pairs on the left have squared differences summing to $4V$, of which the matching has at most $2V$. Including left repetitions gives at most $(a+b)J$. For repeated right label $i$, the distinct left pairs give exactly

$$
 \tfrac a2\sum_{x<z}(1-\langle B_{xi},B_{zi}\rangle)
 =\tfrac{3a}{4}\sum_x(1-\|B_{xi}\|^2)+a V(B_{\cdot i}).
$$

The double repetitions contribute coefficient $c/4$. Thus

$$
 G\le \sum_{X,Y}\big[(a+b)J+16(3a+c)(1-H)/4+16a(H-Q)\big].
\tag{3}
$$

Substitute $J$ and subtract (3) from (2). This yields

$$
 L-G\ge16\sum_{X,Y}
 \left[(64-32t^2)(1-Q)+(32-32t^2)(Q-P)+8(H-Q)\right].
\tag{4}
$$

The same inequality holds with the two sides interchanged. A strict improvement requires the average $Q$ to exceed one in **both** orientations. Since $P\le Q\le H$, retaining only the first term and replacing $Q$ by $H$ proves (1).
