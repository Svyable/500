# Rigidity of two lifts for the Ramsey multiplicity of K₅

Two exact optimization statements for the construction in [PR 147](https://github.com/Svyable/500/pull/147) follow below. They explain which changes of signs, amplitudes and block subdivisions can still help. They give no lower bound on Tao's [C89b](https://teorth.github.io/optimizationproblems/constants/89b.html) over general graphons.

R. Pinho supplied the 256-block base. The 512-block lift and its signs are due to [nütz](https://github.com/cybergenesis621/erdos-c89b-k5-ramsey-lean4/tree/9b2c6257a68686e9c51cd38203d5d0e697dcd723). We use the masks and sign convention from [the independent recount in PR 147](https://github.com/Svyable/500/blob/d89a4506fc0b33d3d779d9b7471938669b78422c/novel/c89b-k5/recount.py). This is a written argument with a finite computer check. It makes no priority claim.

See also the [operator extension](Operators.md) and [uniform bound for arbitrary finite subdivisions](Interval.md).
## Statements

Write $D(W)$ for the probability of a monochromatic clique on five independent samples, with their ten edges independently red with probabilities given by $W$. Block labels can repeat. All original blocks have equal weight.

**A. Finding the best balanced binary lift of the 256-block base.** Fix $1/2\le p<1$ and put $t=1-p$. The variable pairs of the base have red probability $p$. Split every block into two equal halves with labels $i=\pm1$. Keep the original means from each half to every original block. Then the new red probabilities on a variable pair $xy$ have the form

$$
 p+t\,\sigma_{xy}s_{xy}ij,\qquad -1\le s_{xy}\le1,
$$

where $\sigma$ is the sign of nütz. There is one independent parameter per unordered variable edge. Indeed both row and column averages of a two-by-two matrix determine everything except this checkerboard perturbation. Fixed pairs cannot change.

The choice $s\equiv1$ minimizes $D$. More precisely, writing $W_s$ for the lift,

$$
 D(W_s)-D(W_1)\ \ge\ \frac{2220t^4}{256^5}
 \sum_{xy\text{ variable, unordered}} (1-s_{xy}^4).
$$

All minimizers have saturated amplitudes. Among saturated choices equality holds precisely when the product of the four $s$ values is positive on every red rectangle of positive weight defined below. All such signs are obtained by swapping halves within blocks. Consequently the minimizing binary lift is unique up to these swaps.

The optimum and gap extend to unequal binary splits. In fact every minimizing split must use two equal pieces in every block.

**B. Rigidity after the 512-block lift.** Take $W_1$ and subdivide each of its 512 blocks into any finite number of positive-weight pieces. Require that the mean from each new piece to every old block remain unchanged. Allow arbitrary symmetric interaction probabilities satisfying those means. Every nonconstant change strictly increases $D$. The same conclusion holds for every $p\in[1/2,1]$ in this family. We give a quantitative inequality below.

Thus neither a different binary lift of the specified kind nor a further subdivision preserving the specified means of the canonical lift can improve the bound. This leaves open changes of the underlying base, non-binary initial lifts and perturbations that move the means. The two statements concern different initial partitions.

## The finite input

Run with Python 3.10 or later from this directory.

```sh
python3 -O check_rigidity.py
```

The checker uses only integers, including bit sets for common neighbors. Its checks are active with optimization enabled. The finite facts used below are as follows.

* Write $U=\{0,27,45,54\}$ and use bitwise XOR $\oplus$. The cosets of this subgroup are clusters of size four. In both graphs, the variable pairs form a bipartite graph, with sides given by parity against mask 73. Every variable cluster pair is complete, and a vertex has four neighbor clusters. Each cluster is internally blue.
* A rectangle is a four-cycle of variable edges with opposite pairs $(x,z)$ and $(y,w)$. Original vertices can coincide on the same side. Opposite pairs in the same cluster are blue, the others red. Mixed diagonal colors give zero contribution. Put $d=x\oplus z$, $e=y\oplus w$.
* The weight of a monochromatic-diagonal rectangle is the sum, over the fifth block label, of the product of its four incident probabilities in that color. In each blue row of the following table, $q$ denotes the blue probability on the variable edges of that graph.

| Graph | $d=e=0$ | One zero or $d=e\ne0$ | Distinct, both nonzero |
|---|---:|---:|---:|
| 256, blue | $56+8q^2$ | $24+8q^2$ | $8+8q^2$ |
| 512, blue | $112+8q^2$ | $48+8q^2$ | $16+8q^2$ |

* For the 256 graph a red rectangle has weight 16 if $d\ne e$ and zero otherwise. The product of the four signs $\sigma$ is negative on red rectangles and positive on blue rectangles. In the 512 graph there are no red rectangles.
* In the 256 graph, two distinct clusters on the same side with a common neighbor have exactly two common neighbor clusters. These four clusters form a square. Every variable cluster pair belongs to three squares. In a square with left clusters $X,Z$ and right clusters $Y,V$, fix $x\in X,z\in Z$. The pairs $y\in Y,w\in V$ for which $x\oplus z=y\oplus w$ form a perfect matching. Indeed the XOR of the four coset representatives lies in $U$.

The checker covers 655,360 ordered rectangles at size 256 and 917,504 at size 512. For the weight table, it intersects the color supports of the two opposite pairs, counting possible fifth labels by the number of variable incidences. This verifies the polynomial in $q$ without rounding.

## Why only two shapes enter

Expand both products over ten edges into base probabilities and changes. A set of changed edges containing a vertex of degree one contributes zero upon averaging its new label. Every changed edge lies in the bipartite variable graph. A nonempty surviving graph on at most five vertices is therefore a four-cycle or $K_{2,3}$, ignoring isolates. There are 15 choices of the former and 10 of the latter on five labeled vertices. In an equal binary lift every vertex incident to an odd number of changed edges also kills the term by averaging its sign. This removes $K_{2,3}$ in the equal-split case of A.

## Proof of A

Count each rectangle with $x,z$ on the left and $y,w$ on the right, and take unordered pairs on each side. Give it multiplicity 1 when both pairs are distinct, $1/2$ when one pair repeats, and $1/4$ when both repeat. Equivalently this is the fully ordered sum divided by eight.

Write $L$ for this weighted sum of $1-\prod s$ over red rectangles, including their weights 16 or 0. Write $G$ for its blue counterpart with weights from the table at $q=t$. The expansion and the sign products give

$$
 D(W_s)-D(W_1)=\frac{120t^4}{256^5}(L-G).
$$

We use $V(v)=\sum_i(v_i-\bar v)^2$ for a four-vector. All vectors below have entries in $[-1,1]$.

### First count across a square

Fix a square and a left pair $x\in X,z\in Z$. Put $a_i=s_{xi}s_{zi}$ on $Y$ and $b_i=s_{xi}s_{zi}$ on $V$, indexing the two sets so the missing matching is $i=j$. Then

$$
\begin{aligned}
\sum_{i\ne j}(1-a_i b_j)
&\ge \sum_{v\in\{a,b\}}\left(\frac32\sum_i(1-v_i^2)+V(v)\right)\\
&= \sum_{v\in\{a,b\}}\left(\frac12\sum_{i<j}(1-v_iv_j)+\frac34\sum_i(1-v_i^2)\right).
\end{aligned}
$$

Here and below both contributions are counted even if the vectors coincide. For the inequality expand $\sum_{i\ne j}a_i b_j=12\bar a\bar b-\sum_i(a_i-\bar a)(b_i-\bar b)$ and apply $2uv\le u^2+v^2$ twice. The equality follows by expanding $V$.

Multiply by 16. Summing over squares and $x,z$ accounts for every positive-weight red rectangle exactly once. The lower bound has two parts, with coefficients 8 and 12 respectively.

### The part with coefficient 8

For a fixed right cluster and distinct $i,j$ in it, put $u_x=s_{xi}s_{xj}$ on $X$ and $v_z=s_{zi}s_{zj}$ on $Z$. The sum across $X,Z$ satisfies

$$
\sum_{x,z}(1-u_xv_z)\ge
\sum_{w\in\{u,v\}} \left(2\sum_x(1-w_x^2)+2V(w)\right)
$$

by $16\bar u\bar v\le 8\bar u^2+8\bar v^2$. Each cluster pair occurs in three squares. Consequently for each such pair and $i<j$, the part with coefficient 8 supplies at least

$$
48\sum_x(1-u_x^2)+48 V(u).
$$

Within that cluster pair the blue cost with these $i,j$ has weight $A=24+8t^2$ on the matching $x\oplus z=i\oplus j$, and $B=8+8t^2$ on the other four distinct left pairs. The left repetitions carry weight $A/2$. Write $h_{xz}$ for the distinct-pair weights. Using $2(1-uv)=(1-u^2)+(1-v^2)+(u-v)^2$ gives

$$
\sum_{x<z}h_{xz}(1-u_xu_z)
\le \frac{A+2B}{2}\sum_x(1-u_x^2)+(A+B)V(u).
$$

Indeed the squared differences sum to $4V(u)$ over all six pairs and to at most $2V(u)$ over a matching. Since $A\le26$ and $B\le10$, this cost including repetitions is at most $36\sum_x(1-u_x^2)+36V(u)$. This pays for every blue rectangle with $i\ne j$ and leaves at least $12 V(u)$ per such vector.

### The part with coefficient 12

For each right vertex $i$, sum $1-s_{xi}^2s_{zi}^2$ over $X,Z$. By $2a^2b^2\le a^4+b^4$, the sum is at least twice the sum of $1-s_{xi}^4$ over all eight left vertices. With three squares per cluster pair this supplies $72(1-s_{xi}^4)$ per edge.

The remaining blue rectangles have repeated right vertex $i$. Each distinct left pair costs at most

$$
\frac A2(1-s_{xi}^2s_{zi}^2)
\le 13\left((1-s_{xi}^4)+(1-s_{zi}^4)\right),
$$

since for $a,b\in[0,1]$ one has $1-ab\le (1-a^2)+(1-b^2)$. Each edge is charged three times. Both vertices repeating costs at most $(58/4)(1-s_{xi}^4)$. The remaining margin is at least $72-39-58/4=37/2$ per unit of $1-s_{xi}^4$. This proves the claimed bound after multiplication by 120.

For equality the strict amplitude margin forces all $|s|=1$, and the variance margin forces $s_{xi}s_{xj}$ constant across each left cluster. Every blue rectangle then has positive product, so $L=0$ is necessary. Conversely, $L=0$ makes $L-G\le0$, and the bound precludes a negative result. This proves the stated equality criterion.

### Why all optimal signs are equivalent

Identify the two signs with bits by $s_{xy}=(-1)^{h_{xy}}$. The 18,432 positive-weight red rectangles give homogeneous equations over $\mathbb F_2$ on the 2,048 edge bits. The checker represents each row as a bit mask, with a one for each of the four edges. It eliminates the highest set bit whenever a pivot is available and stores each surviving row at its new pivot. The rank is 1,796, so the nullspace has dimension 252.

Swapping the two halves in selected blocks changes the edge bits by $h_{xy}=g_x+g_y$ for a vertex labeling $g$. Each rectangle contains each vertex twice, so these changes solve all equations. The kernel of the vertex-to-edge map consists of labelings constant on each connected component of the variable graph. The checker finds four components, so the image has dimension $256-4=252$. This exhausts the nullspace.

### Unequal binary splits

The same minimum and quantitative gap hold if each original block is split into two pieces of arbitrary positive weights, independently from block to block, with the same mean requirement. Equality forces all weights to be equal within each block, and the earlier sign criterion then applies.

In each block $x$ let $Z_x$ have mean zero and variance one, with values $a_x,-1/a_x$ for some $a_x>0$. Each independently sampled vertex gets a fresh draw, even when old labels agree. Zero conditional means force the change of red probability on pair $xy$ to have the form $c_{xy} Z_x Z_y$ because the centered functions on a two-point space are one-dimensional.

For $c_{xy}>0$, the two positive products of the $Z$ values are reciprocal. For $c_{xy}<0$, the two negative products have reciprocal magnitudes. In either case an increase of at least $|c_{xy}|$ occurs somewhere, so $|c_{xy}|\le t$. Put $s_{xy}=c_{xy}/(t\sigma_{xy})$. Every vertex on a four-cycle contributes its second moment, which is one. The entire four-cycle estimate therefore carries over.

Now $K_{2,3}$ may also survive. Red would require two distinct left clusters with three distinct common neighbor clusters, which is impossible by the square rule, also with the sides reversed. For blue the two vertices on the first side must lie in a single cluster $X$, and the other three in a single neighboring cluster $Y$. Fix their three labels $y,w,v\in Y$. The sum over the first two labels $x,z\in X$ is

$$
\left(\sum_{x\in X} \mathbb E[Z_x^3] c_{xy}c_{xw}c_{xv}\right)^2.
$$

The six blue perturbations give positive overall sign, and the vertices of degree two again contribute second moment one. Thus the extra terms cannot improve the objective. The canonical equal split attains the minimum.

For equality all $|s|=1$ and the product of the $s$ values around each positive-weight red rectangle is positive, by equality in the four-cycle estimate. If $c_{xy}=t$, the reciprocal positive products must both equal one, giving $a_x a_y=1$. If $c_{xy}=-t$, the other pair must both have magnitude one, giving $a_x=a_y$. On a positive-weight red rectangle the product of the four signs of $c$ is negative, since the product of the four $\sigma$ signs is negative. Traversing the rectangle therefore inverts $a$ an odd number of times, forcing $a=1$. Every variable edge belongs to such a rectangle by the square and missing-matching rules. Every block thus has equal weights.

## Proof of B

Write $q=2t$ for the variable blue probability. Let $H_{xy}(a,b)$ denote the change in blue probability between new pieces $a,b$ of old blocks $x,y$. Both conditional means vanish. New pieces within a block are sampled with their relative weights. Put

$$
 b_y=\mathbb E_c H_{xy}(a,c) H_{zy}(d,c)
$$

for fixed $x,z$ and fixed pieces $a,d$, with $c$ sampled in block $y$. Only common variable neighbors $y$ matter.

For a four-cycle, the diagonals must be blue. Thus $x,z$ lie in the same cluster and $y,w$ in one common neighbor cluster $Y$. The four-cycle contribution from $Y$, for the fixed labels above, is the quadratic form in $(b_y)_{y\in Y}$ with matrix from the 512 row of the table. Put $S=\sum_{y\in Y}b_y$.

* When $x=z$ the form is $(48+8q^2)S^2+64\sum b_y^2$.
* Otherwise the form is $(16+8q^2)S^2+32\sum_P(\sum_{y\in P} b_y)^2$, where $P$ ranges over the two pairs matching $y\oplus w=x\oplus z$.

In the $K_{2,3}$ contribution the two vertices and the three vertices must each have their internal edges in the same color. Red is impossible since that would contain a red rectangle. For blue the three vertices must all be in one common neighbor cluster $Y$. Independent averaging gives exactly $S^3$, including repeated old labels.

Since $|b_y|\le1$ we have $S^3\ge-4S^2$. With multiplicities 15 and 10 the $S^2$ coefficient is at least $15\cdot16-10\cdot4=200$ after absorbing the cubic. In particular the diagonal terms $x=z$ give

$$
 D(W')-D(W_1)\ge
 \frac{960}{512^5}\sum_{(x,y)\ \mathrm{variable}}
 \mathbb E_{a,d}\left(\mathbb E_c H_{xy}(a,c)H_{xy}(d,c)\right)^2.
$$

The sum here is over ordered edges. For a nonzero change, some row on some pair has positive mean square. Independent samples $a,d$ have positive probability of selecting that same piece twice. The right side is then positive, proving rigidity.
