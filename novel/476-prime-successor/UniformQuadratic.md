# A uniform quadratic second-round veto bound

**Written proof candidate, December 14, 2026.** AI-assisted. The new general argument has not been formalized or independently reviewed. The accompanying SymPy checker verifies polynomial arithmetic only. This revision supersedes the incorrect swap marginal in fb6307d. Comparing with [#119](https://github.com/Svyable/500/pull/119) exposed the error. The corrected residual agrees with #119 and [#122](https://github.com/Svyable/500/pull/122). #119 proposes a stronger constant. The contribution here is a different contraction, a small determinant and a separate count of isolated defects. No priority claim.

## Claim

Let $p$ be an odd prime, $n=p+1$, and work over any field of characteristic $p$. After any two bases in online Rota, with the first already placed, an adversary may veto any set of fewer than $n^2/500$ whole second permutations. A winning second choice with online continuation remains. The constant is deliberately conservative. This does **not** establish the stronger target $p(p+1)/2$ winning choices.

For $p<7$ the veto set is empty and the existing online theorem applies. For $7\le p\le313$ use many_scores in ManyVeto.lean, which gives $s\ge 2n-4\ge n^2/500$. Suppose $p>313$. Use the normalization, Latin masses and signed support $S$ of #85. It suffices by veto_from_score_bound to contradict $s=|S|<n^2/500$. Divide every Latin mass by the nonzero single-image mass $M$, so the swap mass is now $A=W/M$. Write $t=(2-A)/4$. The case $t=0$ follows from quadratic_scores.

## 1. From sparse support to sign entries

Write $B$ for the normalized transition, $Y=B^{-1}$. Good cells have $B_{xi}Y_{ix}=t$. For any three distinct labels including $x$, mask the diagonal and the six ordered slot projections of $S$ for those labels. Off this mask the three empty_pair equations imply
$F_i+F_j=0$ for $F_i=B_{xi}Y_{ix}-t$, by adding the two equations involving $x$ and subtracting the third. Every ordered triple starting at an index with $F_i\ne0$ has at least one of its three pairs masked, since 2 is invertible. Thus a row has at most $3(6s+n)/n$ bad cells. Transpose the argument by fixing three slots, projecting to labels. The same empty_pair equations apply. Consequently each line has at most $d=18s/n+3<n/20$ exceptions.

Use the square normalization in [Concentrated.md](Concentrated.md), with the normalized value of $A$ above. Its hypotheses hold. On all good cells $B$ is a sign and $Y$ its transpose times $t$. If all cells are good then $t=1$, $A=-2$ and all ratios are signs. The certified cubic_sign_scores of [#101](https://github.com/Svyable/500/commit/49551ee150d74af0a21558a936b743f6e56d974a) contradicts sparsity. Assume there is a bad cell.

## 2. Computing a three-position test

Use ordered distinct labels and slots, numbered locally $0,1,2$, paired in that order. If no supported permutation realizes the three prescriptions then the projected score vanishes by select_marks (as in packet_of_missing_triple). This test is invariant under diagonal normalization: in the determinant expansion the row and column scaling factors cancel. We always refer to the original support when testing absence.

In the notation of Classes.lean the normalized table has outside value $O$, single internal arrow value $U$, two-cycle value $T$, and two-arrow path value $P$. All fixed arrows give zero. These masses are independent of the selected slots by relabeling. Summing out the third position gives
$$-2t=-4O+2U,\qquad A=-2T,\qquad A-1=P-3U.$$
Indeed with two distinct external images the third has $n-5$ external and two internal choices. After a swap there are $n-3$ external choices because the third slot cannot map to itself. After $0\to1,1\to r$ with $r$ external there are $n-4$ external choices and the path extension to zero. Use $n=1$ in the field. Thus $U=2O-t$, $T=2t-1$, $P=A-1+3U$.

Here is the full calculation rule. For a partial injection $f$ from the three indices into those indices, let $w(f)$ be the table value when exactly these arrows are internal. For all subblocks used below the local inverse block has determinant zero. The normalized test is
$$\sum_{|f|\le2}\left(\sum_{g\subseteq f}(-1)^{|f|-|g|}w(g)\right)
\left(\prod_{a\in\mathrm{dom}(f)}B_{a,f(a)}\right)
\det Y_{f(\mathrm{dom}(f)),\mathrm{dom}(f)}.$$
Use domain order for both lists, without sorting the images. To verify, expand split3: each term is a product of three $B$ entries times the determinant with corresponding rows of $Y$. Duplicate images give zero. Expand the weight by Boolean inclusion-exclusion on internal arrows. With only $f$ prescribed, sum the other images freely. By multilinearity and $BY=I$ their determinant rows become unit rows, leaving the displayed minor with positive sign. Full prescriptions vanish by the determinant hypothesis.

Choose three fixed labels. At least $n-3d$ columns are good on all three. After scaling each column to start with one, one of the four sign patterns occurs at least $(n-3d)/4$ times. These columns can be made all ones by row signs. More than $s$ ordered distinct triples of them exist, so at least one is absent. On that block $B$ is all ones and $Y$ all $t$. The test reduces to
$$(1+3t)O-6t^2=0.$$
Thus $1+3t\ne0$.

## 3. Isolating one bad cell

Fix a bad $(x,i)$. Consider pairs $(y,j)$ with the other three corners good. At least $n^2-3dn$ qualify. One sign of $z=B_{xj}B_{yi}/B_{yj}$ occurs on at least $0.425n^2$ pairs. Even after deleting the at most $s$ present opposite orders, this color has density above $0.42$. There are two distinct rows with at least $n/6$ common columns in that color: the mean common degree is at least $0.42n(0.42n-1)/(n-1)$ by convexity. Choose two distinct common columns. There are more than $6s$ ordered choices, so we may require all six prescriptions on these three rows and columns to be absent. Indeed each supported permutation selects at most six ordered choices. The three rows and columns are distinct because the fixed corner is bad.

By sign scaling this block is all ones except at $(x,i)$, where its entry is $b$ and its inverse partner is $u$. Explicitly scale the auxiliary rows by $1/B_{yi}$ and auxiliary columns by $z/B_{xj}$, and the fixed row by $1/z$. All eight good inverse partners are now $t$. The opposite pair at this corner is absent as well. Put
$$H=2t^2-2t+1,\qquad v=bu\ne t,\qquad
D=\begin{pmatrix}
2t^3&-2t^2&-H\\
3t^2+t&-3t-1&2-3t\\
3t^3+2t^2-t&-3t^2-1&t-3t^2
\end{pmatrix}.$$
Then $D(b-1,u-t,v-t)^T=0$. The first row is (1) in the companion note with normalized $z=1$. The second and third rows follow from the three-position test with the defect on and off the prescribed diagonal respectively. The tests are the corresponding row products times $-2t^2/(1+3t)$ and $t/(1+3t)$. See [check_quadratic.py](check_quadratic.py) for direct expansion.

## 4. One exceptional value and two defects

We obtain
$$\det D=-2t(t-1)(t+1),\qquad
\operatorname{adj}(D)_{\cdot,1}=
(2(3t^2-2t+1),2t(3t-1),2t(t-1)(3t+1))^T.$$
Since $v\ne t$, the kernel is nontrivial. At $t=1$ this adjugate column is $(4,4,0)^T$, so the matrix has rank two and every kernel vector has last coordinate zero. This is impossible. At $t=-1$ the column is $(12,8,-8)^T$, again giving rank two. Hence
$$(b-1,u+1,v+1)=h(12,8,-8),\qquad h\ne0.$$
Substitution in $bu=v$ gives $4h+96h^2=0$. Thus the same local pair $(b,u)=(1/2,-4/3)$ occurs at every defect and $v=-2/3$. The product sum in a row with $m$ defects is $-1+m/3=1$ in the field. Since $m<n/20<p$, every row has exactly six defects. Fix two of them in one row $x$, in columns $i,j$.

For either corner, all auxiliary pairs with the other three entries good and opposite order absent have the same sign $z$ for that corner by (2) of the companion note, since $H(v-t)\ne0$. Denote these signs by $z_i,z_j$. Choose two auxiliary rows $y,w$ and one auxiliary column $k$ such that all four pairs $(y,k),(w,k)$ relative to each of the two corners qualify. At most $4(3dn+s)n$ triples fail, and at most $n^2$ have equal auxiliary rows. The fixed bad cells exclude repeated columns and the fixed row automatically. More than $s$ choices remain. We can require the order $x\mapsto k,y\mapsto i,w\mapsto j$ absent since each permutation determines just one such triple.

Scale column $k$ by $1/B_{xk}$, columns $i,j$ by $1/z_i,1/z_j$, and the auxiliary rows by $B_{xk}/B_{yk},B_{xk}/B_{wk}$ respectively. The resulting block in order $k,i,j$ is all ones except for two copies of $b$ off the diagonal in the first row, with inverse partners $u$. Indeed each local normalization divides the bad entry by its corner sign. The new test must vanish. But substituting $t=-1,b=1/2,u=-4/3$ into the formula of Section 2 now gives $-1/3$, which is nonzero. This contradiction proves the claimed bound subject to independent checking of this written argument.

## Review priorities

Check the Latin marginal multiplicities, the use of unrestricted summation after inclusion-exclusion, and the normalization shared by the two defects. The symbolic calculation assumes these mathematical steps. It cannot verify them or replace kernel replay.

Run `python3 check_raw.py` with SymPy. It imports the polynomial checks and compares the contraction against five full symbolic six-dimensional determinant sums and 945 integer specializations. The Latin swap marginal must still be checked combinatorially.
