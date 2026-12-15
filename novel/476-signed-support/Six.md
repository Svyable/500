# Six determinant terms in dimension six

**December 14, 2026 · Computer-assisted theorem.** In characteristic five, the smallest signed support attainable with at most six nonzero determinant terms depends on whether the field contains a square root of $2$. The exceptional case has a unique matrix up to the equivalences below.

## The result

Take the first basis in standard order and let the rows of $B\in\mathrm{GL}_6(K)$ give the second basis, where $K$ has characteristic five. Write $Q$ for the permutations giving nonzero terms of $\det B$. Write $s(B)$ for the number of second placements with nonzero signed score, as defined in [Marks.md](Marks.md).

**Theorem.** If $\lvert Q\rvert\le 6$, exactly one of the following holds.

1. There is one nonzero determinant term and $s(B)=225$.
2. There are six nonzero determinant terms and $s(B)=222$. The field contains $\mathbb F_{25}$. After setting to zero every entry used by no nonzero determinant term, the matrix is equivalent under independent row and column permutations and nonzero row and column scalings to

$$
 B_0=\begin{pmatrix}
  1&1&1\\ a&1+a&1\\ a-1&a&1
 \end{pmatrix}\oplus I_3,\qquad a^2=a-1.
$$

3. The support satisfies $s(B)\ge 270$.

Conversely the displayed matrix and all matrices equivalent to it in this sense have support 222. Thus the minimum under the six-term hypothesis is **225** if $K$ has no copy of $\mathbb F_{25}$ and **222** otherwise. In particular, the minimum over $\mathbb F_5$ itself is 225 under this hypothesis.

The proof combines a finite search with a field argument. The search first isolates a single family of permutations. A second calculation shows that a small score support forces all the relevant coefficients into the prime field, up to one parameter. The determinant equation gives a quadratic in that parameter.

## A matrix with 222 nonzero scores

By equations (4) and (5) of [Marks.md](Marks.md), the signed score is

$$
 w_B(r)=\sum_{\tau\in Q} c_\tau W(\tau\circ r),\qquad
 c_\tau=\operatorname{sgn}(\tau)\prod_i B_{i,\tau(i)}.
$$

Here $W(\pi)$ is the signed Latin completion count with first row the identity and second row $\pi$. It equals $384\cdot 2^{\#\mathrm{cycles}(\pi)}$ if all cycles are even and zero otherwise. [check_cycles.py](check_cycles.py) verifies this formula at order six by enumerating all 9,408 reduced Latin squares. The factor 384 is invertible modulo five.

The polynomial $X^2-X+1$ has discriminant $2$ in $\mathbb F_5$, a nonsquare. Adjoining either root gives $\mathbb F_{25}$. For $B_0$ the six signed terms, in lexicographic order of the permutations on the first three letters, are

$$
 (1+a,-a,-a,a-1,a-1,2-a).
$$

Their sum is 1. The vector of coefficients of $a$ is $\varepsilon=(1,-1,-1,1,1,-1)$. Its contribution vanishes at every placement by the three-position identity (3) in [Marks.md](Marks.md), applied to the positions of the three affected labels. Hence the scores agree with those obtained from $(1,0,0,4,4,2)$ in the prime field.

[check_222.py](check_222.py) computes the terms directly from the extension-field entries and evaluates all 720 scores using the enumerated Latin counts. The scores $0,1,2,3,4$ occur respectively $498,36,78,24,84$ times. Group the permutations by the positions of the last three labels. Each group contains six permutations.

| Nonzero for the identity | Nonzero for the example | Groups |
|---:|---:|---:|
| 0 | 0 | 51 |
| 3 | 2 | 21 |
| 3 | 4 | 42 |
| 6 | 2 | 6 |

The support changes by $-21+42-24=-3$. This disproves identity minimality for the signed score over fields containing $\mathbb F_{25}$.

## Isolating the only possible exceptional family

Independent row and column permutations multiply every term by a common sign and change its index from $\tau$ to $g\tau h$ for fixed permutations $g,h$. Since $W$ is a class function, $W(g\tau h r)=W(\tau h r g)$, which just reindexes the scores. Scaling rows and columns multiplies all terms by a common nonzero factor. Deleting entries outside all nonzero terms leaves the expansion unchanged. These operations therefore preserve support. Arrange that the identity lies in $Q$.

The family $Q$ is closed under taking all permutations using only edges $(i,\tau(i))$ present in the family. Indeed, each such edge represents a nonzero matrix entry. Starting with the identity, adjoin one permutation at a time and close after each addition. This reaches every closed family up to conjugation. To see completeness, add the desired members in any order. Closure remains inside the desired family by monotonicity. Whenever the program replaces a family by a conjugate representative, conjugate the remaining choices as well. Thus discarding families of size above six cannot remove a target of size at most six.

One term gives support 225. For at least two terms, take the finite-dimensional $\mathbb F_5$-span of all $c_\tau$ in $K$. Choose a linear functional to $\mathbb F_5$ that kills none of the identity coefficient, one chosen other nonzero coefficient, and the full sum $\det B$. Each forbidden hyperplane covers one fifth of the dual, so the three cannot cover it. Apply the functional to every score. The resulting support is contained in the original support because the weights belong to the prime field and zero maps to zero. Divide by the projected identity coefficient.

It suffices now to check all vectors on $Q$ over $\mathbb F_5$ with identity coordinate 1, at least one other nonzero coordinate, and nonzero total. Other coordinates may vanish. This larger set includes every possible projection. For the calculation use $W/384$.

| Terms | Families up to conjugation, identity included | Vectors per family | Minimum projected support |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 225 |
| 2 | 5 | 3 | 270 |
| 3 | 23 | 19 | 270 |
| 4 | 183 | 99 | 270 |
| 5 | 766 | 499 | 270 |
| 6 | 2,176 | 2,499 | 222 |

[check_sparse.py](check_sparse.py) counts 2,098,991 labeled closed families containing the identity. Among representatives with at least two terms, **only the full permutation group on three letters fixing the other three** has a projected support below 270. It has 59 such projected vectors. The program uses the last three letters, conjugate to the first three in $B_0$.

## Why a small support forces a quadratic

Suppose $s(B)<270$ and $Q$ has more than one term. By the preceding calculation $Q$ is the three-letter group after relabeling. Divide each signed term by $\det B$, and call the resulting vector $x=(x_0,\ldots,x_5)$ in lexicographic order. It sums to 1. Put

$$
 u=x+x_1\varepsilon.
$$

This change preserves all normalized scores. We have $u_1=0$ and $\sum_i u_i=1$.

Take **every** $\mathbb F_5$-linear functional on the span of the $u_i$ with values in $\mathbb F_5$ and with $L(1)=1$. This span contains 1. Each projected vector has the form

$$
 L(u)=\left(1-\sum_{j=1}^4 v_j,\ 0,\ v_1,v_2,v_3,v_4\right),
 \qquad v\in\mathbb F_5^4.
$$

Of the 625 possibilities, exactly 15 have score support below 270. For any two distinct vectors among those 15, the union of their score supports has size at least **312**, with equality attained. The program checks all 105 pairs. Both projected supports would have to lie in the original support, so all the functionals give the same vector. If any $u_i$ were independent of 1 over $\mathbb F_5$, extending that pair to a basis would allow two different values of $L(u_i)$. Thus $u$ itself is one of the 15 prime-field vectors. This argument also covers infinite fields.

Write $x=u+t\varepsilon$. In the three-by-three block, the product of the three unsigned even terms equals the product of the three unsigned odd terms. Each uses every entry once, and the common factors from the other three rows and the normalization are identical. Restoring signs gives

$$
 x_0x_3x_4+x_1x_2x_5=0.
$$

With $u=(A,B,C,D,E,F)$, the cubic terms cancel and the coefficient of $t^2$ is $\sum_i u_i=1$. Hence

$$
 t^2+(AD+AE+DE-BC-BF-CF)t+ADE+BCF=0.
$$

The exact calculation on the 15 vectors gives the following table.

| Support | Vectors | Discriminant in the prime field | Consequence |
|---:|---:|---:|---|
| 225 | 6 | 0 | The unique root leaves just one nonzero term |
| 222 | 9 | 2 | Two roots over the quadratic extension |

The first row is impossible for a full six-term family. In the second row a root exists in $K$ precisely when $K$ contains $\mathbb F_{25}$. This proves the field dependence and leaves at most $9\cdot2=18$ possible normalized vectors in any such field.

## Equality up to row and column operations

Permuting the three rows and three columns of the displayed block permutes its normalized terms by independent left and right multiplication in $S_3$. The common sign disappears on division by the determinant. The program finds **18 distinct normalized vectors** in this orbit, all with six terms and score support 222. This attains the preceding upper bound, so the orbit exhausts the possibilities, including the other choice of the root $a$.

After deletion of unused entries, the family specifies a full three-by-three block and three isolated nonzero diagonal entries. Align the normalized terms of two such matrices using the preceding permutations. For any two rows and two columns in the block, divide two terms agreeing on the remaining row and exchanging the chosen columns. This ratio is the negative of the corresponding cross ratio of block entries. Thus the two blocks have the same cross ratios. Their entrywise quotient has every two-by-two minor zero and no zero entries, so it has rank one. Its row and column factors give the required scalings. The three isolated entries can be scaled independently. This proves the classification.

## Scope and reproduction

Any improvement on the field-specific minimum must use at least seven nonzero determinant terms. Without a sparsity assumption, the bounds here and Theorem 2 of [Marks.md](Marks.md) leave the minimum in $[80,222]$ for fields containing $\mathbb F_{25}$ and $[80,225]$ for other fields of characteristic five. A nonzero score certifies a winning placement in the online game. A zero score leaves that question open.

The classification uses exact computational checks and a written proof. The Lean result on the uniform lower bound of 80 is separate. Run these commands from this directory with Python 3.10 or later. The last requires NumPy.

~~~sh
python3 check_cycles.py
python3 check_222.py
python3 check_sparse.py 6
~~~

The sparse check stores permutations in lexicographic order and uses bitmaps of allowed edges for closure. It groups equal score columns by multiplicity using base-five indices. All arithmetic is integral. Before reduction modulo five each projected score is at most $6\cdot4^2=96$, and weighted support counts are at most 720. The checks remain active under Python's optimization flag.
