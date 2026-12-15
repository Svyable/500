# Online Rota in rank four has exactly nine guaranteed second moves

**Proved in Lean.** [RankFourFC.lean](RankFourFC.lean) states and proves the sharp bound with the moves written out. [CharThree.lean](CharThree.lean) also proves sharpness with an adaptive veto on the third move. Both theorems hold for all fields of characteristic three, including infinite fields. This AI-assisted development makes no historical priority claim.

The [earlier projective enumeration](https://github.com/Svyable/500/blob/69689b25f1cb3da6908b66f23b87c644c842444e/novel/frontier-wall-bridges-2026-12-13/REPORT.md) in [#60](https://github.com/Svyable/500/pull/60) established the three-element-field result computationally and used the same derangement expansion. The extension argument here uses projection and the star identity.

## Statement

Over any field of characteristic three, fix any order for the first basis of a four-dimensional vector space. For every second basis, at least **nine** of its 24 permutations admit a winning online continuation against arbitrary adaptive third and fourth bases. The minimum over the first two bases is nine. Thus eight second-round bans can always be survived and nine can prevent a win.

For the upper bound take two identical coordinate bases. Any permutation with a fixed point repeats a vector in one column and loses. There are only nine derangements. Banning all nine therefore defeats every strategy. The argument below proves that these same nine choices all win.

## A signed certificate for the lower bound

Choose coordinates making the ordered first basis the identity. Write the second basis as the rows of an invertible matrix $B$. Use $I=\{0,1,2,3\}$ as both slots and labels. For a permutation $r$, place row $r(i)$ in slot $i$. Let $s(r)$ be the signed sum of products of the four column determinants over the last two coordinate-basis placements. Each term has the additional factor $\operatorname{sgn}(r)\operatorname{sgn}(u)\operatorname{sgn}(v)$ for the third and fourth permutations $u,v$. This is the normalized two-row score from the signed completion strategy.

A nonzero score implies an online win. Replacing the third coordinate basis by any revealed ordered basis multiplies the signed sum by its determinant, since the sum is alternating multilinear in those four vectors. Some third permutation therefore leaves a nonzero signed sum over the last row. The player chooses it before seeing the last basis. The same alternating argument for that basis gives a successful last move. This only uses the sufficiency of nonzero score.

In characteristic three the score has the expansion

$$
s(r)=\operatorname{sgn}(r)
\sum_{f\text{ a derangement}}\prod_{i\in I}B_{r(i),f(i)}. \tag{1}
$$

Indeed, expand each second vector in coordinate vectors. A surviving assignment $f$ must be a permutation. Every symbol occurs four times over four complete columns and each other row uses it once. It avoids the first row. For fixed $f$ we sum the signs of the last two rows times the four column signs. Relabeling slots and symbols together leaves this coefficient invariant since there are four columns and two variable rows. Here are all completions of a representative of each cycle type. A string gives the four images in order. The last column is the contribution before reduction modulo three.

| $f$ | $u$ | $v$ | Contribution |
|---|---|---|---:|
| 1032 | 2301 | 3210 | 1 |
| 1032 | 2310 | 3201 | 1 |
| 1032 | 3201 | 2310 | 1 |
| 1032 | 3210 | 2301 | 1 |
| 1230 | 2301 | 3012 | −1 |
| 1230 | 3012 | 2301 | −1 |

To see exhaustiveness, $u(i)$ chooses one of the two unused symbols in each slot and $v(i)$ takes the other. In the first example $u$ independently permutes two pairs. In the second example its first entry forces the others. Both totals, 4 and −2, equal 1 in the field.

## Two marked positions

Let $Y=B^{-1}$, $D_{xi}=B_{xi}Y_{ix}$ and $S=\{r:s(r)\ne0\}$. Every row and column sum of $D$ is one. For $i\ne j$ and $x\ne y$,

$$
\sum_{r(i)=x,\ r(j)=y}s(r)=-\det(B)(D_{xj}+D_{yi}). \tag{2}
$$

In (1) put $\sigma=f\circ r^{-1}$. Then the product is $\prod_x B_{x,\sigma(x)}$ and the sign is $\operatorname{sgn}(\sigma)\operatorname{sgn}(f)$. The inner signed sum over derangements with $f(i)=\sigma(x)$ and $f(j)=\sigma(y)$ is
$-[\sigma(x)=j]-[\sigma(y)=i]$ in the field. Both cross-edges force a double transposition of sign $+1=-2$. Exactly one forces a four-cycle of sign $-1$. With neither, the completions cancel or there is none. Summing over $\sigma$ and using the cofactor formula proves (2). In particular a nonzero right hand side forces at least one member of $S$ carrying the two marks.

## Capacity of one marked fiber

Assume $|S|\le8$. For any $\mathbf F_3$-linear map $L$ from the span of 1 and the entries of $D$ to $\mathbf F_3$ with $L(1)=1$, let $E=L(D)$ entrywise. This matrix still has all row and column sums one. A nonzero sum $E_{xj}+E_{yi}$ forces a nonzero original sum, so the coverage implication from (2) still applies.

For fixed $x,i$, use a bipartite graph with vertices $y\ne x$ on the left and $j\ne i$ on the right, and edges where $E_{xj}+E_{yi}\ne0$. Its maximum degree $k(x,i)$ bounds from below the number of members of $S$ with $r(i)=x$. Each such member supplies a matching. Hence every row and every column of the integer matrix $k$ has sum at most eight.

Write $+$ for 1 and $-$ for −1. Up to ordering the only row or column profiles with sum one are

$$
A=++++,\quad B_0=000+,\quad C=00--,\quad D_0=0++-,\quad E_0=+---.
$$

For cell $(x,i)$ consider its row and column after deleting that cell. If the remaining row has two different values, then $k(x,i)\ge2$. Among the three remaining column values at least one of the two row values has at most one opposite. If $k(x,i)\le2$, the two remaining sets of values must be negatives of each other since no vertex can have degree three. Both observations are symmetric in the two axes.

1. A row of type $C$ forces all four degrees to be exactly two. Every column outside that row then uses both 0 and $+$. In a column meeting a zero it has one $+$ and in a column meeting a $-$ it has two. Thus the three other rows use only 0 and $+$ with six pluses between them. Their individual plus counts are one or four, so one row has type $A$. Every column contains a zero away from that row, forcing all its degrees to be three. This contradicts the capacity bound. The transpose excludes columns of type $C$.
2. A row of type $D_0$ again forces all degrees two. At its $-$ the remaining row uses $0,+$, so the remaining column uses $0,-$. Its sum condition makes the column type $C$. This is impossible.
3. For a row of type $B_0$, at each zero a degree at most two would force a column of type $C$. Thus its three zeros alone cost nine.
4. Only types $A$ and $E_0$ remain on both axes. If all rows have type $E_0$, counting pluses shows that all columns do too. A plus then costs three and each minus costs two, giving nine. Two rows of type $A$ would make every column type $A$, again exceeding capacity. Hence there is exactly one row of type $A$ and, by counting, exactly one such column.

So $E$ is a **star**. One row and one column are all $+$, every other entry is $-$. In particular no projected entry is zero. If an entry of $D$ lay outside the prime field, it and 1 would be linearly independent over $\mathbf F_3$. Extend this pair to a basis of the span of 1 and all entries and choose $L$ killing that entry and fixing 1. This contradicts the conclusion for $E$. Thus $D$ itself is a star over the prime field. The accompanying checker exhausts all $3^9=19,683$ projected matrices independently.

## The exceptional star has at least eighteen supported placements

Relabel the special label and slot as 0. Independent row and column permutations preserve support size by (1), relabeling $r$ accordingly. All entries of $B$ are nonzero. Multiplying rows and columns by nonzero scalars preserves $D$ and multiplies every summand in (1) by the product of the scalars. Thus take

$$
B=\begin{pmatrix}
1&1&1&1\\
1&a&b&c\\
1&d&e&f\\
1&g&h&i
\end{pmatrix}.
$$

Here $i$ in the matrix denotes a scalar. By the star condition $Y$ also has first row and column all ones, and every other entry of $Y$ is the negative reciprocal of the transposed entry of $B$. From $BY=YB=1$, every interior row and column of $B$ sums to $-1$. Each interior row $(x,y,z)$ also has $1/x+1/y+1/z=1$, whence

$$
P(x,y,z)=xy+xz+yz-xyz=0.
$$

With zero-based indexing, write $C_{11}$ for the cofactor at the entry $a$. Then $R=aC_{11}+\det B=0$ because $aY_{11}=-1$.

For $r=(0\ 1)$, the unsigned sum in (1) is

$$
F=afh+af+ah+bd+bfg+bg+cdh+cd+cg.
$$

We claim

$$
F+1+P(a,b,c)+P(d,e,f)+P(g,h,i)+R=0.
$$

Indeed substitute
$c=-1-a-b$, $f=-1-d-e$, $g=-1-a-d$, $h=-1-b-e$, $i=1+a+b+d+e$.
Over the integers the left side expands to

$$
-3(a^2+2ab+2ad+7ae+4a+b^2-4bd+be+d^2+de+e^2+3e),
$$

so it vanishes in characteristic three. Consequently $F=-1$ and $s(r)=1$ in these normalized coordinates.

This calculation holds for every normalized star matrix. Any placement not fixing 0 can be changed to $(0\ 1)$ by independently renumbering the three ordinary slots and the three ordinary labels. Send the slot carrying 0 to 1, its counterpart label at slot 0 to 1, and match the other two labels to their new slots. The renumbered matrix remains a normalized star and the unsigned sum is unchanged, by conjugating the coordinate derangement with the slot relabeling. Thus all $24-6=18$ placements moving 0 are supported. This contradicts $|S|\le8$.

We have proved $|S|\ge9$ for all invertible transitions, and each supported permutation gives a winning continuation. The identical-bases upper bound makes the result sharp for the game itself.

## From the polynomial to the game in Lean

The proof of [star_reply](StarReplies.lean) avoids evaluating the whole board sum by brute force.

1. [CoupleWeight](CoupleWeight.lean) expands the alternating score on the column side. Nonzero terms come from Latin squares whose first specified row is the identity.
2. [MassFour](MassFour.lean) computes the two conjugacy classes using the six completions already proved exhaustive in [OrderFour](OrderFour.lean). The signed coefficients are 4 and −2, both equal to one in the field. [FourOrders](FourOrders.lean) and [LatinReply](LatinReply.lean) turn this into the nine-term expression in arbitrary slot coordinates.
3. [StarAlgebra](StarAlgebra.lean) obtains the polynomial constraints from the inverse equations. [StarNorm](StarNorm.lean) proves that normalizing rows and columns changes all nine terms by the same nonzero factor.
4. For any placement missing the center, order the slots with the special slot first and the slot carrying the special label second. Number the labels by the placement with the first two reversed. This gives exactly the transposition in the calculation above. [MovingCount](MovingCount.lean) counts eighteen such placements.
5. [FourProject](FourProject.lean) forces the star if there are fewer than nine scores. Since the star supplies eighteen, there are always at least nine. Identical first and second bases give the opposite inequality for actual winning replies.

## Reproduction and scope

Run `python3 four_audit.py` and `python3 -O four_audit.py` with Python 3.9 or later. The checker uses only the standard library. It recomputes all completion coefficients, all two-mark signed sums, all projected degree bounds and the integer polynomial identity. Run `bash check.sh` for the Lean statements, axiom checks and kernel replays. The Python checks are independent of the Lean proof. The numerical threshold for rank four does not settle the optimal thresholds in larger dimensions or the unrestricted Rota conjecture.
