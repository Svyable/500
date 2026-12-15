# How much can a mean-preserving subdivision improve the K₅ construction?

This note uses [the finite geometry of the two lifts](Rigidity.md) and [the operator count](Operators.md). It is a written proof with finite exact checks. It bounds a restricted class of competitors for [Tao's C89b](https://teorth.github.io/optimizationproblems/constants/89b.html). It does **not** give a lower bound on the unrestricted Ramsey multiplicity constant.

Use the 256 equal blocks of Pinho's construction. Choose any $1/2\le p\le1$ as the common variable red probability. Subdivide every block into any finite number of weighted pieces. Preserve the mean from each new piece to every old block, allowing arbitrary symmetric red probabilities on the new pairs. Let $W$ range over these subdivisions, and write $W_1(p)$ for the canonical binary lift of nütz.

**Theorem.** Throughout this class,

$$
0.0016487776643
\ \le\ \inf_{p,W} D(W)
\ \le\ 0.001648779434292.
$$

The upper witness is [PR 147](https://github.com/Svyable/500/pull/147). No change within this entire class can lower its density by as much as $1.77\cdot 10^{-9}$. At each fixed $p$ with $1/2\le p\le173/273$ the canonical binary lift minimizes density exactly. The upper witness lies outside this last interval.

## Normalized blue paths

Assume $p<1$ and set $t=1-p$, $h=1/t$, $A=80+32t^2$. On a variable pair $xy$ let

$$
 B_{xy}=(1-W_{xy})/t=1-\sigma_{xy}A_{xy}
$$

using the normalized interactions $A_{xy}$ of [Operators.md](Operators.md). Here $B$ denotes a blue probability kernel after rescaling, separate from the Gram operators in that note. It lies in $[0,h]$ and both its conditional means are one.

Choose one of the 96 squares of clusters uniformly. Write its left clusters as $X,Z$ and its right clusters as $Y,V$. Choose uniform old labels $x\in X,z\in Z$ independently, then pieces $a,d$ with their prescribed weights. Index $Y$ and $V$ as $y_i,v_i$ for $i=1,\ldots,4$ so that $x\oplus z=y_i\oplus v_j$ exactly when $i=j$. Put

$$
 r_i=\mathbb E_b B_{xy_i}(a,b) B_{zy_i}(d,b),
 \qquad
 s_i=\mathbb E_b B_{xv_i}(a,b) B_{zv_i}(d,b).
$$

Each average uses the distribution of pieces at the indicated intermediate label. Each entry lies in $[0,h]$ since one factor is at most $h$ and the other has mean one. Write $\bar r,\bar s$ for the means of these two vectors. Each has expectation one over the experiment, since the indexing permutation does not affect an average.

Write $L,G$ for the red and blue rectangle sums of the operator argument, and let $P,Q,H$ now denote the **averages** of its three statistics over the 128 cluster pairs. The exact red count is

$$
 \frac{L}{16\cdot128}=144\,\mathbb E R,
 \qquad R=\frac1{12}\sum_{i\ne j}r_i s_j .
\tag{5}
$$

To see this, average a product of four $B$ kernels around the rectangle. In expanding $B=1-\sigma A_{xy}$, every proper nonempty subgraph has a leaf. Thus only the constant and full products survive. The negative sign product on active red rectangles gives exactly $1-T_{xz;y_i v_j}$. Each square contributes 16 choices of $(x,z)$ and 12 active choices on the right, each with weight 16. The factor in (5) is $96\cdot16\cdot12/128=144$.

## Transferring the blue count across a square

For the path experiment,

$$
 \mathbb E\frac{(\bar r-1)^2+(\bar s-1)^2}{2}\le P,
 \qquad
 \mathbb E\frac{\overline{(r-1)^2}+\overline{(s-1)^2}}{2}\le Q.
\tag{6}
$$

Here the second pair of overlines averages the individual squares. For the first inequality make an operator $F_{XY}$ with kernel $-\sigma_{xy} A_{xy}$ on the disjoint unions of the four left and four right blocks, using uniform weights on the old labels. Then the kernel of $F_{XY} F_{ZY}^*$ is $\bar r-1$. Its squared Hilbert–Schmidt norm is

$$
 \langle F_{XY}^* F_{XY},F_{ZY}^* F_{ZY}\rangle
 \le \tfrac12(P_{XY}+P_{ZY}).
$$

Indeed $\|F_{XY}^*F_{XY}\|^2=P_{XY}$, since the sign product is positive on every rectangle within one cluster pair. The same reasoning applies to $V$. For the second inequality keep only one intermediate label, weighted by one, and average the resulting bounds over all four. The squared norms on the right now average to $Q_{XY},Q_{ZY}$. Finally every cluster pair belongs to three squares, proving (6).

Equation (3) of the operator argument gives

$$
 \frac{G}{16\cdot128}
 \le A-(A-16)P-8Q-8H
 \le A-(A-16)P-16Q
$$

since $H\ge Q$. Using (5), (6), and the mean-one identities, $(L-G)/(16\cdot128)$ is at least the expectation of

$$
 \Phi=144R+(A-16)\frac{\bar r^2+\bar s^2}2
      +16\frac{\overline{r^2}+\overline{s^2}}2
      -2A(\bar r+\bar s)+2A.
$$

## Using the four coordinates

Put $u_i=(r_i+s_i)/2$, $v_i=(r_i-s_i)/2$, $w=\bar u$, $d=|\bar v|$. We may exchange $r,s$ so their means are $w+d,w-d$, with $0\le d\le w$. Write $M=\overline{rs}$. Then $3R=4(w^2-d^2)-M$. Add $\delta(1-w)$ to $\Phi$, where $\delta$ depends only on $t$. This leaves its expectation unchanged. Since $\overline{(r^2+s^2)}/2=M+2\overline{v^2}\ge M+2d^2$,

$$
 \Phi+\delta(1-w)\ge
 (A+176)w^2-(176-A)d^2-32M-(4A+\delta)w+2A+\delta .
\tag{7}
$$

Always $M\le h(w-d)$. Substituting this bound makes (7) concave in $d$. At $d=w$ it becomes
$g(w)=2A(w-1)^2+\delta(1-w)$, with minimum $-\delta^2/(8A)$.

For $0\le w\le h/2$, choose $k\in\{0,1\}$ with $kh/4\le w\le(k+1)h/4$. Put $e=\min(w-kh/4,(k+1)h/4-w)$. For $0\le d\le e$, both vector sums belong to $[kh,(k+1)h]$. The exact maximum of $M$ at these sums is

$$
 kh^2/4+4(w-kh/4)^2-4d^2 .
$$

Indeed, with one vector fixed, a linear objective is maximized by concentrating as much mass as possible on the largest entries, up to $h$ per entry. Apply this to each vector successively. Each has $k$ entries equal to $h$, at most one additional nonzero entry and the rest zero, with their largest entries aligned. Multiplication gives the formula. At $d=e$ this value equals $h(w-d)$ because one vector sum is at an endpoint.

Inserting the maximum into (7) gives a $d^2$ coefficient $A-48>0$. The minimum over $[0,e]$ thus occurs at zero, with value

$$
 f_k(w)=(A+48)w^2+(64kh-4A-\delta)w-8k(k+1)h^2+2A+\delta .
$$

On $[e,w]$ use the concave bound, which coincides at $e$. This proves the lower bound $\min(f_k(w),g(w))$. For $w\ge h/2$ use the concave bound throughout. The endpoint $d=0$ gives $(A+176)w^2-(4A+\delta+32h)w+2A+\delta$. It agrees with $f_1$ at $h/2$ and increases thereafter if $0\le\delta\le44$, since $(A+144)h>4A+44$.

## Exact and approximate optima

All the following one-variable polynomial inequalities are certified in [check_interval.py](check_interval.py). In the first two ranges below $h\le25/8$ and $0\le\delta\le44$, so $f_0$ decreases on $[0,h/4]$ since $(A+48)h/2<4A$. The common value $m=f_0(h/4)=f_1(h/4)$ satisfies

$$
 16t^2m=A+48-4t(4A+\delta)+16t^2(2A+\delta).
$$

* For $2\le h\le273/100$ take $\delta=0$. We have $m\ge0$. For $h\le27/10$, $f_1$ has nonpositive discriminant. For $27/10\le h\le273/100$ we have $f_1'(h/4)=(A+176)h/2-4A\ge0$. This proves $L\ge G$, hence exact optimality for the stated range.
* For $8/25\le t\le9/25$ take $\delta=347-948t$. The derivative $f_1'(h/4)=(A+176)h/2-4A-\delta$ is nonnegative. Thus $(L-G)/2048\ge \min(m,-\delta^2/(8A))$.
* For other $t>0$ use the operator bound (4). Each $A_{xy}$ has singular values at most one. Also $\|A_{xy}\|^2=\mathbb E B_{xy}^2-1\le h-1$. Hence $Q\le H\le h-1$ and $(L-G)/2048\ge (64-32t^2)(2-h)$.

Write $F(p)=512^5D(W_1(p))$ using the integer coefficients independently enumerated by [the full matrix recount](https://github.com/Svyable/500/blob/d89a4506fc0b33d3d779d9b7471938669b78422c/novel/c89b-k5/recount.py). For the claimed lower bound $b$, let $E(t)=F(1-t)-512^5 b$ and $C=120\cdot2048\cdot2^5$. By the four-cycle factor and nonnegative six-edge terms it suffices to verify

$$
\begin{aligned}
 16 E(t)+C t^2(16t^2 m)&\ge0,\\
 8A E(t)-C t^4 \delta^2&\ge0
\end{aligned}
$$

on $[8/25,9/25]$, and $E(t)+Ct^3(64-32t^2)(2t-1)\ge0$ elsewhere on $[0,1/2]$. At $t=0$ the original means force every entry. The checker verifies all these inequalities by exact arithmetic. On each subinterval it substitutes $t=(l+ru)/(1+u)$ for $u\ge0$ and clears the positive denominator. Nonnegative coefficients certify that interval, including its right endpoint by continuity. Otherwise it bisects and tries again.

Run both checks with Python 3.10 or later.

~~~sh
python3 -O check_rigidity.py
python3 -O check_interval.py
~~~
