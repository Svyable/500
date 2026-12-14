# Quadratically many safe second moves in online Rota

**Written theorem for review, 14 December 2026.** This is an AI-assisted
argument, with Lean components. The global proof below has not been fully
formalized or independently refereed. No claim of priority or optimality.

## Statement

Let $p$ be an odd prime, $K$ any field of characteristic $p$, and $n=p+1$.
Fix the first basis in the order received. For **every** second basis there
are at least

$$
                       \left\lceil p^2/20\right\rceil
$$

permutations of that basis admitting a winning continuation against adaptive
later rows. Thus any set of whole second permutations of cardinality $s$
with $20s<p^2$ may be forbidden before the second move. There are no
hypotheses on the transition matrix beyond invertibility, or on the two
signed Latin counts. No veto of a later row is included.

This gives quadratic growth. The stronger target $p(p+1)/2$ is still open
in this argument. The linear and special-case guarantees remain available.
For example, at $p=101$ the bound here gives 511 choices versus 200 from
the general linear bound, and at $p=1009$ it gives 50,905 versus 2,016.

## Setup and earlier inputs

Use row matrices. Normalize by the inverse of the first matrix and call
the resulting second matrix $B$, with $Y=B^{-1}$. Write $D_{xi}=B_{xi}Y_{ix}$.
Let $S$ be the permutations $r$ for which the signed score of the first two
rows is nonzero, as in [Quadratic.lean](Quadratic.lean). Each extends to a
winning strategy by freezing. Transport back using
[veto_from_score_bound](FlatParity.lean). A permutation sends a slot to a
label. A mask on distinct slots and distinct labels must vanish if no
member of $S$ realizes those assignments, by [select_marks](Marked.lean).

For $p=3,5$ the earlier [single veto](SecondVeto.lean) suffices. For
$7\le p\le37$ the bound $2p-2$ of [many_scores](ManyVeto.lean) suffices.
Suppose henceforth $p\ge41$ and $s=|S|<p^2/20$.

Write $M\ne0$ for the off-diagonal single-image count and $A$ for the
swap count from [TwoCounts.lean](TwoCounts.lean). Normalize Latin masses by
dividing by $M$. Set $d=(2M-A)/(4M)$. The case $d=0$ is already covered by
[quadratic_scores](Quadratic.lean), so $d\ne0$. Thus $A/M=2-4d$.

## 1. Almost every cell in each line has the same product

Let $v_{xi}$ be the number of members of $S$ with $r(i)=x$. Call a cell
light when $3v_{xi}\le p$. Each line has fewer than $3p/20<p/6$ cells
that are not light, since its visit counts sum to $s$.

Put $F_{xi}=D_{xi}-d$. Fix distinct $i,j$ and write
$E_x=F_{xi}+F_{xj}$. If neither order of two different labels $x,y$
occurs in those slots, [empty_pair](RawMoment.lean) gives $E_x+E_y=0$.
If both slots are light for $x$, at least $p-v_{xi}-v_{xj}\ge p/3$ other
labels $y$ are missing in both orders with $x$. Should $E_x\ne0$, these
labels all have the same nonzero value $-E_x$. Every pair among them must
therefore occur, giving

$$
             2s\ge(p/3)(p/3-1)>p^2/10.
$$

This is impossible. Thus $E_x=0$ for every pair of light slots of $x$.
Using three such slots in pairs and $2\ne0$ gives $D_{xi}=d$ at every
light cell. [Light.lean](Light.lean) uses the multiple $4M F_{xi}$.

## 2. Normalize the light entries to signs

In a rectangle of four light cells on labels $x,y$ and slots $i,j$,
absence of the ordered assignment $i\mapsto x,j\mapsto y$ implies

$$
              (B_{xi}B_{yj}/(B_{xj}B_{yi}))^2=1.
$$

Indeed, substituting the four products $d$ in [two_slots](RawMoment.lean)
cancels the scalar terms. The two wedges differ by $d^2$ times the
difference of the ratio and its inverse up to sign, with nonzero multiplier
$-4d$. For the same two labels and any two common light slots $i,j$, there
are more than $2p/3+1$ common light slots. At most $v_{xi}+v_{xj}\le2p/3$
are used for $y$ when $x$ is in $i$ or $j$. A remaining slot $k$ gives the
square identity between $i,k$ and $j,k$, using the trivial identity on a
repeated slot. Take the quotient. Thus the square identity holds for
**every** light rectangle.

Fix a reference row. For every row divide by its entry ratio to the
reference row on one common light slot. The ratio squared was constant
on their common light slots. Any two rows and the reference row share
a light slot. Comparing there and using the rectangle identity shows
that all light entries of each column now have equal square. Divide each
column by one light entry. Thus on light cells $B_{xi}=\pm1$ and
$Y_{ix}=d B_{xi}$. These operations replace $B$ by $LBR$ and $Y$ by
$R^{-1}YL^{-1}$ for invertible diagonal matrices. All products and
marked determinant evaluations used here are unchanged. Specifically,
a contribution $B_{xr}Y_{ry}$ scales by $L_{xx}/L_{yy}$, which cancels
in the determinant. Keep $S$ fixed throughout.

## 3. A three-slot calculation

For any fixed three distinct labels in a chosen order, and slot $r$, use
the three by three matrix $P_r=(B_{xr}Y_{ry})_{x,y}$ on these labels.
Then $\sum_r P_r=I_3$. For distinct marked slots $i,j,k$, put
$P_* = I_3-P_i-P_j-P_k$. Divide the masked score by $M$.

By [expand3](TripleSlots.lean), [classify](Classes.lean) and multilinearity,
this quotient is the sum, over $a,b,c\in\{i,j,k,*\}$, of the corresponding
table weight times the determinant with first row from $P_a$, second
from $P_b$, third from $P_c$. In the original expansion a repeated output
slot has determinant zero because its two rows are proportional. Hence
using the entire sum $P_*$ independently in each outside position is valid,
even when several positions are outside. No global sign assumption enters.

Here is a derivation of the five normalized weights. For distinct outside
letters $x,y,z$, write $o,U,T,P,C$ for the masses of the output triples
$(x,y,z),(k,x,y),(k,x,i),(k,x,j),(j,k,i)$, respectively. These numbers
are independent of the letters and slots by simultaneous relabeling.
The two-slot outside, swap and path masses are respectively $-2d,2-4d,1-4d$
by [outside and edge](TwoCounts.lean). Summing the third output in the
three-slot table gives the following equations, since $n=1$ in the field.

| Fixed first two outputs | Marginal in the field |
|---|---|
| $(x,y)$ | $2U-4o=-2d$ |
| $(j,i)$ | $-2T=2-4d$ |
| $(k,x)$ | $T+P-3U=-2d$ |
| $(j,k)$ | $C-2P=1-4d$ |

Consequently
$U=2o-d,\ T=2d-1,\ P=6o-7d+1,\ C=12o-18d+3$.

Suppose the two repeated columns $j,k$ on these three rows are both
$(1,1,1)$ with corresponding inverse entries $(d,d,d)$. At $i$ take
arbitrary column $(u,w,h)$ and corresponding inverse entries $(v,z,k')$.
Write $Q(u,w,h;v,z,k')$ for the quotient. Expanding the table gives

$$
\begin{aligned}
Q={}&(1+2d)o-4d^2+(2d^2-o)uv\\
 &+(-5d^2+2do+o)(wz+hk')\\
 &+(4d^2-2do-d)(hz+k'w)\\
 &+d^2\{v(w+h)-u(k'+z)\}.
\end{aligned}
$$

[Patch.lean](Patch.lean) evaluates this expression from the table,
with the weights just derived as inputs. The companion
[replay](uniform_replay.py) reconstructs weights by classifying directed
partial permutations and independently sums the determinants.

## 4. Repeated columns are plentiful

For any fixed three labels, the common light slots form a set of size
$L>p/2+1$. Partition them into at most four classes according to the
three signs up to simultaneous negation. Within any class, column signs
and three row signs make each column $(1,1,1)$ on the chosen rows.

First,
$$
             Q(1,1,1;d,d,d)=(1+3d)o-6d^2=0. \tag{B}
$$
Otherwise every ordered triple of distinct slots in the largest class
would be realized by the three fixed labels. The class size $t$ exceeds
$p/8+1/4$, so $t(t-1)(t-2)>p^2/20$. At $p=41$ use $t\ge6$ directly.
For $p\ge43$ the inequality holds already at $t=p/8+1/4$,
as expansion in $p-43$ gives positive coefficients.
Each permutation determines just one ordered triple of slots for those
labels. This proves (B).

For subsequent counts fix one distinguished slot $i$ and three labels.
If a class of $t$ other slots has nonzero $Q$ in one ordering, all
$t(t-1)$ ordered pairs $j,k$ in it must be realized in that ordering.
Different classes use disjoint permutations, even when the ordering
changes, because the two positions other than $i$ occupied by the three
labels recover their class. Two orderings assigning different labels to
$i$ also give disjoint sets. We use both observations below.

## 5. The branch $d=1$

Take any cell $(x,i)$ that is not light. Pick two other labels $y,z$
light at $i$. Partition their common light slots with $x$ as above.
Within a class normalize the repeated columns to ones and change the sign
of column $i$ to give the entries $(u,e,1)$, with inverse entries
$(v,e,1)$, where $e=\pm1$. If the original cell did not have equal
sign entries in $B$ and the transposed inverse, neither will this one.

By (B), $2o=3$. For $e=1$ the two tests with $x$ or $y$ at $i$ are
$(uv-4u+4v-1)/2$ and $-(uv-2u+2v-1)/2$. For $e=-1$ they are
$(uv-1)/2$ and $-(uv+2u-2v-1)/2$. In either case vanishing of both
forces $u=v=\pm1$. Thus a violating cell forces at least one ordering
in every class. With class sizes $t_j$ this costs

$$
        s\ge\sum_j t_j(t_j-1)\ge L^2/4-L>p^2/20
$$

for $p\ge41$. Consequently all entries give equal signs, so the original
transition is flat with every cross ratio a sign. As $A=-2M$, the
[cubic score theorem](Cubic.lean) gives $16s\ge n^3$, a contradiction.

## 6. The branch $d\ne1$

**All light entries can be made ones.** For three fixed labels suppose
there are two or more sign classes. Take $i$ in a smallest nonempty class.
Write $R$ for the combined size of the other classes.
Relative to any other class of repeated columns the distinguished column
is nonconstant up to sign. Arrange it as $(1,-1,1)$, inverse entries
$(d,-d,d)$. By (B) its test is nonzero, since multiplying by $1+3d$
gives $-4d^2(d-1)$. Either ordinary label can occupy $i$, so there are
two disjoint orderings per class.

If there are $b$ nonempty classes, $2\le b\le4$, then
$R\ge (b-1)L/b$. The cost is at least
$2(R^2/(b-1)-R)$. As this expression increases for $R\ge(b-1)L/b$,
it is at least $2(b-1)L^2/b^2-2(b-1)L/b\ge3L^2/8-2L$.
For $L>p/2+1$ and $p\ge41$ this exceeds $p^2/20$.
Thus there is just one class per triple. Any two rows and two common
light columns can be extended by a third row light at both. The ordinary
cross ratio is therefore one on every light rectangle. Repeat the
reference-row normalization of Section 2 without squaring, making all
light entries exactly $1$ with inverse entries $d$.

**One exceptional cell.** Fix a nonlight $(x,i)$ with entries $u,v$.
Pick two other rows light at $i$. More than $p/2+1$ common light slots
give repeated columns. Since $L(L-1)>s$, both tests
$Q(u,1,1;v,d,d)$ and $Q(1,u,1;d,v,d)$ vanish. Also the first ordinary
label occurs at $i$ at most $p/3$ times. There is a repeated slot $j$
for which that label at $i$ and $x$ at $j$ are absent together. The
ordered [two-slot formula](RawMoment.lean) gives

$$
             (2d^2-2d+1)(uv-d)+2d^2(v-du)=0. \tag{R}
$$

Multiplying the first three-slot test by $1+3d$, using (B) and cancelling
$2d^2$, gives
$(3d-2)(uv-d)+(3d+1)(v-du)=0$. Together with (R) this implies
$(d+1)(uv-d)=0$. For $d\ne-1$, we get $uv=d$ and $v=du$,
hence $u=\pm1$. The negative sign contradicts the second three-slot
test as above.

For $d=-1$, (B) gives $o=-3$. The tests give
$5uv+2u+2v+5=0$ and $uv+v+2=0$, hence $2u-3v-5=0$ and
$(u-1)(2u-1)=0$. The only possible alternative to $(1,d)$ is therefore

$$
                        d=-1,\quad 2u=1,\quad 3v=-4.
$$

**Two exceptions.** If this alternative occurs twice in a column,
choose a third ordinary light row there and put that row first.
Again the common light slots supply more than $s$ ordered pairs.
But $Q(1,1/2,1/2;-1,-4/3,-4/3)=-1/3\ne0$.
Thus at most one exceptional entry occurs per column. With none,
the column product sum is $d\ne1$. With one it is $-2/3$ since the
other $p$ products are $-1$. Neither equals one for $p\ge41$,
contradicting $YB=I$. This finishes the written argument.

## Verification boundary and provenance

The inherited online strategy, ordered mask, three-slot expansion,
classification and signed cubic bound come from Svyable/500 at
[2d7052f](https://github.com/Svyable/500/commit/2d7052f7ed9a51964ddd7837b792171f367885d0).
The argument also overlaps the concentration and rectangle approaches
in [#103](https://github.com/Svyable/500/pull/103) and
[#117](https://github.com/Svyable/500/pull/117).
The new Lean files address the light-cell argument, a spread-row veto
theorem, and the polynomial tests. The passage from the actual three-mark
score to the normalized table, the global normalization, class counting
and final assembly of the unconditional bound are written mathematics.
The Python checks are supplementary. None of this is an external review.
