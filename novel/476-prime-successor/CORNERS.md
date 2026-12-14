# Quadratic resilience for arbitrary transitions in prime-successor rank

**Written proof for independent review.** This note proposes an absolute quadratic lower bound. The full argument has not been certified in Lean. The separate scalar lemmas in Corner.lean and the exact polynomial check in check_corners.py have much narrower scope. AI-assisted work. No claim of historical priority.

## Statement

Let $p$ be any odd prime, $n=p+1$, and $K$ any field of characteristic $p$. In the no-lookahead game of Strategy.lean, fix any two distinct row indices $a,b$ and any two invertible input matrices. The first row stays in its given order. After both inputs are known, any list of **strictly fewer than $n^2/1024$** forbidden permutations of the second row leaves a winning second placement, with all subsequent rows played online.

In particular this gives order $p^2$ with no restriction on the transition matrix or the signed Latin coefficient. There is still a large gap to the proposed $p(p+1)/2$ support bound. The argument concerns vector bases in this rank and characteristic.

## Normalization and existing ingredients

Write $B$ for the second basis times the inverse of the first, $Y=B^{-1}$, $D_{xi}=B_{xi}Y_{ix}$ and $S$ for the support of the signed second-placement score of $(I,B)$, with $s=|S|$. A permutation sends slots to labels. It suffices to show $1024s\ge n^2$ by veto_from_score_bound. The existing pair theorem in EveryOdd.lean gives $s\ge1$. Suppose for contradiction $s<n^2/1024$, so $n>32$. By many_scores in ManyVeto.lean, $s\ge 2n-4\ge n$, hence $n>1024$.

We use the following facts from this project.

* M_ne, uniform_M and uniform_W allow division of the Latin counts by the common nonzero single-image count $M$. Write $A=W_{\rm swap}/M$ and $d=(2-A)/4$ in $K$.
* By select_marks, when no supported permutation realizes given marks the corresponding projector score vanishes. This works for any fixed assignment of two or three distinct labels to distinct slots. With the first row fixed, we divide these projector scores by $M$.
* For distinct slots $i,j$ and distinct labels $x,z$, if neither assignment occurs then empty_pair yields
  $$D_{xi}+D_{xj}+D_{zi}+D_{zj}=4d.$$
  For the single assignment $i\mapsto x,j\mapsto z$, twice its normalized projector score is, by two_slots,
  $$c-c(D_{xi}+D_{zj})+A(D_{xj}+D_{zi})+c(g_{ij}-g_{ji}),\qquad c=-4d,$$
  where $g_{ij}=D_{xi}D_{zj}-B_{xi}Y_{iz}B_{zj}Y_{jx}$. All equations with matrix entries are in $K$, in which $n=1$.
* The case $d=0$ is excluded by quadratic_scores in #85. If $D$ is identically one, the flat bound of #104 suffices. A short direct argument for that last case is included below.

### 1. Light cells

Call $(x,i)$ light if fewer than $n/3$ members of $S$ send $i$ to $x$. In every row and every column at most $3s/n<3n/1024$ cells fail to be light, since each permutation contributes exactly once.

Fix a label $x$ and two distinct light slots $i,j$ for it. Remove $x$ and all its partners in either assignment at these slots. More than $n/3-1$ labels remain. Some two distinct survivors $y,z$ also fail to appear together at those slots, since the number of ordered pairs of distinct survivors exceeds $2s$. Apply the displayed empty-pair equation to $(x,y),(x,z),(y,z)$. This gives $D_{xi}+D_{xj}=2d$. Using any third light slot now gives $D_{xi}=d$ at every light cell.

On a light rectangle with neither assignment realized, the preceding two-slot identity gives $g_{ij}=g_{ji}$ since $d\ne0$. As $Y_{ix}=d/B_{xi}$ on these cells, the cross ratio $B_{xi}B_{zj}/(B_{xj}B_{zi})$ equals its inverse. It is a sign.

### 2. A dense set around every prescribed corner

Fix **any** $(x,i)$, possibly heavy. Consider pairs $(z,j)$ with $z\ne x,j\ne i$ for which $(z,i),(x,j),(z,j)$ are all light. Call these pairs valid and write
$$L(z,j)=B_{zj}/(B_{zi}B_{xj}).$$

Some nonzero value $\lambda$ accounts for more than $0.96 n^2$ valid pairs **up to sign**. Here are the counting details. Choose $z,z',j,j'$ independently uniformly. Each of $(z,j),(z,j'),(z',j')$ fails validity with probability at most $2/n+9/1024$. Exclude also coincidences $z=z'$ or $j=j'$. For fixed $z\ne x$, the ordered slots $j,j'$ support the labels $x,z$ in either order in at most $2s$ cases. For fixed $j'\ne i$, the ordered labels $z,z'$ occur at $i,j'$ in either order in at most $2s$ cases. Outside these exceptions the two light rectangles imply
$$L(z,j)=\pm L(z,j')=\pm L(z',j').$$
Counting the four possible boundary equalities only once, the two additional coincidences and at most nine failures of lightness give total loss at most $6/n+27/1024+4/1024<0.04$ for $n>1024$. Fix a first pair with at least the average number of successful second pairs.

Call an exact value $\alpha$ frequent if it accounts for at least $n^2/5$ valid pairs. There is a frequent value. For **each** such value the following arguments apply.

Scale the row $x$ by $\alpha$, the other rows $z$ incident to this graph by $1/B_{zi}$, and each incident column $j$ by $1/(\alpha B_{xj})$. Leave column $i$ unchanged and scale the inverse reciprocally. Every chosen edge and its two arms now have $B$-entry one and reciprocal $Y$-entry $d$. At the corner denote the entries by
$$b=\alpha B_{xi},\qquad y=Y_{ix}/\alpha.$$
These scalings preserve the formulas for marked scores, since slot scalings cancel and label scalings act by diagonal conjugation in the determinant below.

Two distinct incident columns $j,k$ have at least $n/27$ common neighbors. Indeed, writing $e_z$ for row degrees, the number of common-neighbor incidences on ordered distinct columns is
$$\sum_z e_z(e_z-1)\ge n(n/5)(n/5-1)>n^3/27$$
by convexity. This estimate also works with isolated vertices included. Let $H$ be their common neighborhood, of size $h\ge n/27$. We have $h\ge 38$ and $h(h-1)\ge (n/27)(n/27-1)>n^2/1024>s$.

### 3. The three equations at a corner

At the fixed slots $(i,j,k)$ use three labels from $H$. There are $h(h-1)(h-2)>s$ ordered triples, so at least one assignment is absent. Also, for **each** prescribed location of $x$ among the three slots, at least one ordered pair of distinct other labels from $H$ gives an absent assignment, since $h(h-1)>s$. The corresponding local matrices are constant across all those choices for a given location. Finally there is an absent reversed pair $i\mapsto z,j'\mapsto x$ on an edge $(z,j')$ of the full frequent graph. A supported permutation determines at most one such edge, namely $(r(i),r^{-1}(x))$.

Here is a reproducible derivation of the equations. For a fixed triple of labels and slots use the normalized five coefficients $O,U,T,P,C$ of Classes.lean in table order. Summing over the third target and using TwoCounts.lean gives
$$-2d=2U-4O,\quad A=-2T,\quad -2d=T+P-3U,\quad A-1=C-2P.$$
For example, when the first two targets are outside, the other outside choices number $n-5=-4$ in the field. For a swap the third target has $n-3=-2$ outside choices. For the assignment to slot three and an external target the choices are the first two slots and $n-4$ external possibilities. A chain of two internal edges can close or leave the marked slots. Thus
$$U=2O-d,\quad T=2d-1,\quad P=-2d+3U-T,\quad C=1-4d+2P.$$

Restrict $B,Y$ to the three indicated labels and slots in the order of the assignment. Form the three outer products $X_t=B_{:,t}Y_{t,:}$ and $X_* = I_3-\sum_t X_t$. For each ordered target triple $(u,v,w)$ from the three slots and $*$, take the determinant with rows $X_u[1,:],X_v[2,:],X_w[3,:]$ and multiply by the corresponding table coefficient. Sum. This is split3 by multilinearity, since summing the outer products over all slots gives $I_3$. Repeated actual targets give proportional rows and hence zero, so the outside grouping is exact.

With all nine entries light and scaled to one in $B$, the result is $(1+3d)O-6d^2=0$, whence $1+3d\ne0$. For the corner aligned with its slot, after multiplying by $1+3d$ and eliminating $O$, the score is $2d^2 F$. For the corner displaced it is $-dG$. Twice the reversed pair score above is $2R$. Thus $F=G=R=0$, where
$$\begin{aligned}
F={}&-3bd^2+3bdy-bd-2by-3d^2+3dy+2d+y,\\
G={}&-3bd^3+3bd^2y-2bd^2-bdy+bd-3d^3+3d^2y+3d^2-2d+y,\\
R={}&-2bd^3+2bd^2y-2bdy+by-2d^3+2d^2y+2d^2-d.
\end{aligned}$$
The independent check_corners.py generates the weights by partial-injection type and verifies all nine corner locations over the integers. The crucial cancellation is
$$-2d^2 F+(3d+1)R=(d+1)(by-d).$$

### 4. Rigidity and the exceptional root

If $d\ne-1$, every corner satisfies $D_{xi}=by=d$. Since each row of $D$ sums to one and $n=1$ in $K$, we have $d=1$. This is the flat case.

If $d=-1$, the equations give $G=4(by+y+2)$ and $-F-5(by+y+2)=2b-3y-5$. Hence $(y+1)(3y+4)=0$. The only possibilities are
$$(b,y)=(1,-1)\quad\text{or}\quad (b,y)=(1/2,-4/3).$$
In particular $B_{xi}\ne0$, and $D_{xi}$ determines $b$ uniquely. For each corner there is therefore a unique frequent $\alpha$. It accounts for more than $(0.96-1/5)n^2$ pairs since at most one of the two major sign values can be frequent.

Define $E_{xi}=1$ in the second case and zero otherwise, and $Q_{xi}=B_{xi}/b_{xi}$ where $b_{xi}=1-E_{xi}/2$. For more than $0.76n^2$ pairs $(z,j)$ we have
$$Q_{xi}=B_{zi}B_{xj}/B_{zj}.$$
For any four corners of a rectangle the four good sets intersect by the union bound. Using the same $(z,j)$ for the four formulas shows that every two-by-two minor of $Q$ vanishes. All entries are nonzero, so row and column scalings reduce $Q$ to all ones. We now have
$$B_{xi}=1-E_{xi}/2,\qquad Y_{ix}=-1-E_{xi}/3,\qquad D_{xi}=-1+E_{xi}/3.$$
Every row and column of $D$ sums to one. The number of ones per row and column of $E$ is six modulo $p$, hence exactly six as it lies between zero and $p+1$. For two different rows the corresponding off-diagonal entry of $BY$ equals
$$-1+6/2-6/3+\tfrac16\sum_i E_{xi}E_{zi}.$$
Consequently the overlap is zero modulo $p$, hence zero as an integer since it is at most six. This contradicts six ones in each column.

### 5. Flat closure and online transport

For completeness, when $D=1$ we have $d=1$ by the light-cell argument. If a nonsign ratio occurs at two slots, then for each label $x$ there is a partner $z$ with nonsign ratio at the same slots, by multiplicativity. For every third slot, one of the two ratios to that slot is nonsign. The two-slot identity forces both orientations there (for an equal slot use the other ratio). Hence the two fibers placing $x$ in the original slots together have size at least $n$. Sum over $x$.

When all ratios are signs, fix two labels $l,m$ and a slot $i$. The ratios to $i$ divide the slots equally into signs by orthogonality, as in Binary.lean. Every occupied ordered two-slot fiber contains at least two supported permutations by flat_double_slice. If every negative slot occurs opposite $i$ for $l,m$ in some orientation, the two fibers at $i$ together cost at least $n$. Otherwise fix a missed negative slot $k$. For each positive slot $j\ne i$, transposed orthogonality supplies a third label with ratios $(-1,1)$ relative to $l$ at $j,k$ against $i$ (occurs in Colors.lean on the transpose). Missing the placement $i\mapsto l,j\mapsto m$ would kill all three packet orders of independent in Conflict.lean. This forces the outside two-target count to be zero, whereas its normalized value is $-2$. Swap $l,m$ and repeat. Both orientations occur at every such $j$, costing at least $4(n/2-1)\ge n$. Summing over $i$ gives $2s\ge n^2$. See FlatSquare.lean for this step.

All cases contradict the assumed small support. Applying veto_from_score_bound to the normalized matrix gives the claimed online result. No future basis was used in selecting the second permutation.

## Independent finite control

Run `python3 check_corners.py` and `python3 six.py` with SymPy installed. The second script independently enumerates 9,408 reduced Latin squares of order six, restoring the remaining row reorderings. It finds $M=55296$ and $W_{\rm swap}=18432$, hence $A=2$ in characteristic five. It compares all 120 ordered three-target weights with the five types, and compares the ungrouped determinant formula against the four-tag compression on 40 reproducible random invertible matrices. This checks the grouping in a small order. The concentrated nonzero-d case needs the symbolic argument above.

## Review requests

Please check the outside multiplicities after normalization, the determinant grouping with repeated external targets, and the use of a common auxiliary pair to force rank one. The new work builds on #85, #89 and #104 and the small-fiber arguments of #111 and #119. No external review is implied by CI.
