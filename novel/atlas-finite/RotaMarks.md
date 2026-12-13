# Rota placements in dimension p + 1 over fields of characteristic p

**Written theorem with a Lean-checked algebraic step.** Let p be any odd prime, n = p + 1, and K any field of characteristic p. Given n labelled bases of Kⁿ one can permute each row so that each column is a basis. In fact, after seeing the first three rows one can place all three, then place the remaining rows as they arrive. This allows the first three bases to be inspected together.

For n = 6 this resolves the pairwise-unbiased, triple-trace-one obstruction raised in [the earlier marked calculation](https://github.com/Svyable/500/pull/5). No restriction on the remaining three bases is needed. The argument concerns linear representations in this characteristic. It leaves general rank-six matroids and, in particular, ranks and characteristics outside the stated family open here. No priority claim is intended.

## 1. Signed contraction

For row bases $A_i=(v_{ia})_{a=0}^{n-1}$ take the sum over tuples of row permutations $\sigma_i$, with weight

$$
\left(\prod_i \operatorname{sgn}\sigma_i\right)
\prod_j \det(v_{0,\sigma_0(j)},\ldots,v_{n-1,\sigma_{n-1}(j)}).
$$

At two or three cells in distinct rows and distinct columns, apply fixed linear maps $X,Y,Z$ to the respective vectors **before** taking the determinants. This sum is multilinear and alternating in each full row of input vectors. Swapping two labels in a row reindexes its permutation with opposite sign. Consequently the sum equals $\prod_i \det A_i$ times the value $F_m$ on standard bases, for $m=2,3$ marked cells. The maps are held fixed throughout the factorization.

Now take each map to be the projector $Q_{ia}=v_{ia}v_{ia}^*$ with dual functional from that row's basis. It fixes label a and kills every other input in that row. Hence the modified sum is exactly the signed sum over placements obeying the label constraints. A nonzero sum supplies a term with all column determinants nonzero.

Row and column permutations preserve the contraction, since the sign change is raised to the even power n. In particular $F_m$ is symmetric in the maps. Simultaneously conjugating them by g preserves $F_m$ as well. Applying g to every basis vector multiplies the column determinant product by $(\det g)^n$, and the same factor occurs on the row side.

## 2. Determine both trace polynomials

Work over the integers first. Write $C$ for the difference of even and odd Latin-square counts, with sign the product of **all row and column signs**. On diagonal matrices the surviving terms are Latin squares weighted by the selected diagonal entries. Write $S,D$ for the signed counts with two specified equal or different symbols in marked cells. Write $E,T,U$ for three specified symbols all equal, exactly two equal, or all different. Each count fixes the actual symbols. By symmetry,

$$
S=\frac{C}{np},\quad D=\frac{C/n-S}{p},\quad
E=\frac{S}{p-1},\quad T=\frac{S-E}{p},\quad U=\frac{D-2T}{p-1}.
$$

Indeed one symbol has count $C/n$. In another row that same symbol is in one of p equally weighted columns. After two equal marks there are p−1 available columns for the same symbol in the third row. The other equations come from summing over unused symbols. These symmetries hold for signed counts because n is even.

Writing $x=\mathrm{tr}(X)$ and similarly for y and z, put
$P=z\,\mathrm{tr}(XY)+x\,\mathrm{tr}(YZ)+y\,\mathrm{tr}(ZX)$,
$H=\mathrm{tr}(XYZ)+\mathrm{tr}(XZY)$. Then

$$
F_2 = Dxy+(S-D)\mathrm{tr}(XY),\qquad
F_3 = Uxyz+(T-U)P+\tfrac12(E-3T+2U)H.
$$

To verify the formulas first evaluate both sides on tuples of diagonal matrix units. The three possible patterns give $U,T,E$ respectively, in order of decreasing number of distinct symbols. Multilinearity gives equality on diagonal matrices. Over the complex numbers, simultaneous conjugation gives equality on identical arguments $(X,\ldots,X)$ for every diagonalizable X. These matrices are dense, since distinct eigenvalues suffice and the discriminant is a nonzero polynomial. Equality for all identical arguments now follows by continuity. Symmetric multilinear forms over the complex numbers are determined by those values, by extracting the coefficient of the product of the parameters in the value on a linear combination. This proves polynomial identities over the integers after multiplying by 2. Reduction to odd characteristic is valid even at p = 3. No polarization in positive characteristic is used.

### Direct check in odd characteristic

Here is a second route to the trace polynomial formulas. Apply [Units.two and Units.three](RotaUnits.lean) to the difference of the two sides, evaluated on matrix units. Diagonal agreement was just checked. Only balanced tuples can contribute, meaning the multiset of output indices equals that of input indices. In the signed contraction the row permutations use each label n times and nonzero column determinants require each label n times after applying the matrix units. In trace monomials this follows by following each cycle of indices.

For distinct i,j conjugate by $I+tE_{ij}$ over the polynomial ring in t. Its inverse is $I-tE_{ij}$. Both expressions are unchanged because the determinant factorization holds over this ring and traces are conjugation invariant. Extracting the linear coefficient gives the sum of evaluations replacing each argument in turn by its commutator with $E_{ij}$. This sum vanishes. This is exactly the hypothesis `Inf2` or `Inf3`, even for small finite fields.

The Lean lemmas show that these properties and slot symmetry force the entire difference to vanish. At order three the balanced cases are diagonal, a swapped pair with a diagonal entry, or a three-cycle. The commutator relation first kills a swapped pair whose diagonal label is shared, using invertibility of 2, then all swapped pairs and finally the cycles. Multilinearity extends equality on matrix units to all matrices. Connecting the two concrete expressions to these hypotheses is a written step.

## 3. The surviving coefficient

Let $d=C/(np^2)$. This is an integer because row and column normalization gives the factor $n!(n-1)!$ in C. To normalize, order the columns by the first row and then order the other rows by the first column. These reorderings preserve the sign. [Drisko's congruence](https://www.sciencedirect.com/science/article/pii/S0001870897916236) gives $p^3\nmid C$ for n = p + 1, so d is nonzero in K. See also [Friedman and McGuinness, Theorem 1.2](https://faculty.tru.ca/smcguinness/alon_tarsi_survey.pdf).

Cancel p **over the integers** before reducing. We have
$S=pd$, $D=(p-1)d$, $(p-1)E=pd$, $(p-1)T=(p-2)d$, and $(p-1)U=D-2T$.
Thus modulo p the five counts are $0,-d,0,2d,5d$. All projectors have trace one. Dividing both contractions by $-d$ gives the scores

$$
1-\mathrm{tr}(XY),\qquad 3P-5-2H.
$$

For order six, [check_marks.py](check_marks.py) independently enumerates only the reduced squares. It gets 5856 positive and 3552 negative, hence $C=199065600$. The two integer coefficients are **5308416 and +1327104**. The plus sign corrects the integer expression in §5 of the earlier calculation. In characteristic five the expression is still $xy-\mathrm{tr}(XY)$. The three coefficients are 829440, 165888, 165888. Here $-d=1$ in K. This finite check can replace Drisko's theorem for order six.

### Independent finite check on matrix units

[check_units.py](check_units.py) computes the full signed sums on representatives of every balanced matrix-unit pattern, including off-diagonal ones, in orders four and six. The calculation uses no trace formula. At each row it applies the prescribed unit to the marked cell, multiplies by the input row sign, and adds the sign for each new column inversion. A repeated column symbol kills that term. A tuple of sets of already used column symbols suffices to determine the remaining signed sum.

After placing a row, move the first column to the end so that any next mark is first. Sort the columns with no remaining marks. Each reordering contributes its sign raised to the number of rows still to place, since the remaining row signs change by that permutation and the factors for column inversions are merely reordered. With an odd number of rows left, two equal unmarked column sets instead cancel by transposition. The program memoizes these sums.

By simultaneous relabeling and slot symmetry, balanced tuples have exactly the following types. Think of a matrix unit as an arrow from its input to its output.

| Unit pattern | Order 4 | Order 6 |
|---|---:|---:|
| Two loops, same label | 48 | 6635520 |
| Two loops, different labels | 32 | 5308416 |
| Two-cycle | 16 | 1327104 |
| Three loops, one label | 24 | 1658880 |
| Three loops, two labels | 8 | 995328 |
| Three loops, three labels | 8 | 829440 |
| Two-cycle and loop at an endpoint | 8 | 331776 |
| Two-cycle and disjoint loop | 0 | 165888 |
| Three-cycle | 8 | 165888 |

In particular the three-cycle and the disjoint-loop values independently reproduce both nonconstant three-mark coefficients at order six.

## 4. Two rows suffice to contradict simultaneous vanishing

Take the first three bases A,B,C (C now denotes a matrix). Use label a from either of two distinct labels x,y of A, any label b of B, and one fixed label c of C. Use the respective cells (0,0), (1,1), (2,2) and their two-cell subsets. There are $2n+n+2+2n=5n+2$ different tests. Put

$$
u=(A^{-1}B)_{ab},\qquad v=(B^{-1}C)_{bc},\qquad w=(C^{-1}A)_{ca},
$$

and let $r,s,t$ be the respective reverse entries (e.g. $r=(B^{-1}A)_{ba}$). Rank-one multiplication gives pair traces $ur,vs,wt$ and cyclic triple traces $uvw,tsr$.

Suppose all scores vanish. The three pair traces are 1. The cyclic traces therefore have product 1, and the triple score gives their sum 2 since 2 is invertible. Both equal 1 by the double root of $(X-1)^2$. Consequently for every b,

$$
u_{xb}v_bw_x=1=u_{yb}v_bw_y.
$$

This forces two rows of $A^{-1}B$ to be proportional. More explicitly $r_{yb}=v_bw_y$, so $u_{xb}r_{yb}w_x=w_y$. Sum over b. The left side is zero by one off-diagonal entry of $(A^{-1}B)(B^{-1}A)=I$. The right side is $nw_y=w_y$, contradicting $w_yt_y=1$. This proves nonvanishing. The successful mask depends on just the first three bases.

## 5. Placing the rows

The signed sum restricted by this mask is nonzero for all completions. Take standard bases in the remaining rows. Group terms by the placements of the first three rows and fix one group with nonzero sum. The remaining sum is alternating multilinear separately in each unseen basis, so for any actual next basis it gets multiplied by its nonzero determinant. Group now by placements of that basis and keep a nonzero group. Repeat until a single nonzero term remains. This also works across field extensions. The argument gives no requirement to place the second row before seeing the third.

## Verification boundary

- [RotaMarks.lean](RotaMarks.lean) proves the algebraic nonvanishing theorem for arbitrary odd characteristic and a list of length p + 1 with the displayed off-diagonal equality. The label type is arbitrary. The theorem `uniform_p` derives score normalization and a single successful mask for every valid weighted board list and column function satisfying the count laws, nonvanishing of d, and the doubled trace identities. In dimension six `uniform` checks the numerical count relations directly, leaving 32 explicit identities and the off-diagonal equality. Board weights in the application are row signs divided by $\prod_i\det A_i$.
- The identification of those sums with the trace polynomials, their specialization to actual bases, the counting argument, Drisko's input and the successive placement argument above are written mathematics. The reduced Latin-square enumeration and matrix-unit checks run separately in Python. The full vector-basis theorem has no end-to-end Lean verification here.
- The marked approach was motivated by [Ercan's dimension-p preprint](https://arxiv.org/abs/2612.11136) and [the repository's rank-six calculation](https://github.com/Svyable/500/pull/5). No theorem from the preprint is needed.
