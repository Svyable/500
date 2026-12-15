# Signed Latin completions with an arbitrary part of the second row prescribed

**December 14, 2026 · Written proof and exact computational checks.** Theorem 1 and the exact count for identical bases are written results. Theorem 2 is verified in Lean by [Branching.scores](../476-prime-successor/Enhanced.lean), using the two-position identity from the repository and a separate counting argument. Historical priority remains open.

Fix the first row of a Latin square of even order $n=2m$ to be the identity. Prescribe any injection $q$ from a subset of positions into the symbols of the second row. Draw an arrow $i\to q(i)$ for each prescription. A loop counts as an odd cycle. A vertex with no arrows is a path of length zero.

Let $W(q)$ sum the signs of all completing Latin squares, where the sign is the product of all row and column signs. Write $Z=W(\varnothing)$, $t=|\operatorname{dom}q|$, $c$ for the number of cycles and $E$ for the number of paths having an even number of edges.

**Theorem 1.** An odd cycle forces $W(q)=0$. Otherwise

$$
n!\,(E+1)W(q)=Z\,2^c(n-t+1)!.
\tag{1}
$$

This is an integer identity. In particular no nonvanishing assumption on $Z$ is needed. With $q$ a full permutation $r$, the ratio in the identity depends only on whether there is an odd cycle and, if all cycles are even, on their number.

**Online consequence.** In dimension $n=p+1$ over a field of odd prime characteristic $p$, take identical first and second bases in the online Rota game, with the first basis fixed in order. A partial second placement has an extension of nonzero signed score **if and only if** its arrows contain no odd cycle. There are exactly $((n-1)!!)^2$ second permutations with nonzero score. Each wins against arbitrary adaptive later bases. Zero score alone says nothing about whether a placement wins.

For **arbitrary** first and second bases in the same dimension with $p\ge5$, Theorem 2 below guarantees at least

$$
(2m^2+m-1)\,((m-1)!)^2
\tag{2}
$$

winning second placements. Thus an adversary may remove any smaller number of whole second permutations after seeing the bases. This improves the $m!^2$ count obtained from three-position restrictions alone. The theorem Branching.enhanced_second also preserves the adaptive veto guarantees of Branching.Resilient in all subsequent rounds.

| Dimension | Three-position bound | Bound (2) | Exact scored count for identical bases |
|---:|---:|---:|---:|
| 6 | 36 | 80 | 225 |
| 8 | 576 | 1,260 | 11,025 |
| 12 | 518,400 | 1,108,800 | 108,056,025 |

## 1. A three-position identity

Write $e_i$ for the standard vectors. Keep the first row $e_1,\ldots,e_n$ fixed. Put arbitrary vectors $v_i$ in row two. For each remaining row, place a standard basis in an arbitrary order. Let $F(v_1,\ldots,v_n)$ sum the products of the $n$ column determinants over those choices, each multiplied by the signs of the **remaining** row permutations. Then $F$ is multilinear in its $n$ arguments. For a full permutation $r$,

$$
W(r)=\operatorname{sgn}(r)F(e_{r(1)},\ldots,e_{r(n)}).
$$

Indeed, a determinant vanishes on any repeated symbol in a column, and the surviving products supply precisely the column signs.

The following argument adapts [Benson's three-position argument, commit 717d8b3](https://github.com/Svyable/500/blob/717d8b3691287e36be6245f1b508b8908c2b43d3/novel/476-prime-successor/Factorial.md). It works over the rationals for the integer identities and over any field for the support bound. If three positions in the second row have the same vector $v$, then $F=0$. For $v=0$ this follows by multilinearity. Otherwise replace each future standard basis by a basis containing $v$. The signed sum is alternating multilinear in the vectors of each future basis, so the replacement multiplies the sum by a nonzero product of determinants. In every summand the $n-2$ future copies of $v$ must occupy different columns outside the three already used. There are only $n-3$ such columns.

Fix any three slots and hold everything else fixed. Applying inclusion-exclusion to the repeated vector $\sum_{i\in J}u_i$ for $J\subseteq\{1,2,3\}$ annihilates every multilinear term missing one of $u_1,u_2,u_3$. The six arrangements using each once therefore sum to zero. If $S_T$ denotes permutations supported in those three slots $T$, this gives

$$
\sum_{s\in S_T}\operatorname{sgn}(s)W(r\circ s)=0.
\tag{3}
$$

The same relation holds for the score $w_B(r)=\operatorname{sgn}(r)F(B_{r(1)},\ldots,B_{r(n)})$ of any second basis $B$.

## 2. The complete second row

The function $W(r)$ is invariant under conjugation. Relabel columns and symbols together to preserve the first row. Rearranging the columns changes the product of row signs by a sign to the even power $n$, and renaming the symbols changes the total by a sign to the power $2n$. A fixed point makes completion impossible.

Suppose a cycle has consecutive arrows $a\to b\to c\to d$ with $a,b,c,d$ distinct. Apply (3) to slots $a,b,c$. Any rearrangement putting $b$ at $b$ or $c$ at $c$ vanishes. In the remaining three arrangements the images of $(a,b,c)$ are

| Images | Relative sign | Cycle change |
|---|---:|---|
| $(b,c,d)$ | $+1$ | Original cycle |
| $(c,d,b)$ | $+1$ | Same length, with $b,c$ exchanged along the cycle |
| $(d,c,b)$ | $-1$ | Split off $(b\ c)$ and shorten the old cycle by two |

Consequently splitting off a 2-cycle doubles the signed mass. For a 3-cycle the only surviving possibilities are the two orientations, with equal sign and equal mass. Their sum is zero over the integers, so both vanish. Repeating the splitting step proves that every odd cycle forces zero. If all cycles are even, the result after $m-c$ steps is a fixed-point-free involution. Thus, writing $\iota$ for any such involution and $C=W(\iota)/2^m$,

$$
W(r)=C\,2^{c(r)}\,\mathbf 1_{\text{every cycle of }r\text{ is even}}.
\tag{4}
$$

Here $C$ belongs to $\mathbb Z[1/2]$. This definition will allow reduction into fields of odd characteristic without dividing by $n!$.

## 3. Completing a partial prescription

By (4), $W(q)/C$ when $C\ne0$ counts extending permutations together with a proper red-blue coloring of their cycles. Equivalently $W(q)$ is $C$ times that count, even when $C=0$.

A partial injection has $n-t$ path components since each path has one more vertex than edge. Write $O=n-t-E$ for the number of odd-edge paths. With no odd cycle, $E$ is even by counting vertices. Every cycle has two choices of coloring. A balanced coloring must have $E/2$ even-edge paths with both endpoints red and the rest with both endpoints blue. Write $h=E/2$ and choose $i$ odd-edge paths ending in red. The red ends can be matched bijectively to blue starts in $(h+i)!$ ways. The blue ends match red starts in $(h+O-i)!$ ways. These edges give the entire extension, and conversely each colored extension recovers these choices. The count is

$$
\begin{aligned}
2^c\binom{2h}h\sum_{i=0}^O\binom Oi(h+i)!(h+O-i)!
&=2^c(2h)!\,O!\sum_{i=0}^O\binom{h+i}h\binom{h+O-i}h\\
&=2^c(2h)!\,O!\binom{2h+O+1}{2h+1}\\
&=2^c\frac{(n-t+1)!}{E+1}.
\end{aligned}
$$

The convolution is the coefficient of $x^O$ in $(1-x)^{-h-1}(1-x)^{-h-1}$. With no marks this yields $Z=Cn!$, proving (1). With one off-diagonal arrow the mass is $M=Cn!/(n-1)$. With both arrows of a 2-cycle the mass is $A=2C(n-2)!$. This recovers $nA=2M$ from [Svyable/500 #125](https://github.com/Svyable/500/pull/125).

## 4. Prime-successor consequences and transport

Now $n=p+1$ for an odd prime $p$. The repository's [TwoCounts.lean, theorem M_ne](https://github.com/Svyable/500/blob/195a26246e56af0e979defe86b295ff453d1452b/novel/476-prime-successor/TwoCounts.lean) proves $M\ne0$ in characteristic $p$. Since $M=Cn(p-1)!$, also $C\ne0$ there. The formula (4) and the coloring construction give the asserted exact extension criterion. For $t\ge3$, even the **sum** of the scores of extensions is nonzero if no odd cycle occurs, since $n-t+1$ and $E+1$ are both less than $p$. For $t=2$ disjoint arrows on four distinct vertices can extend even though the sum vanishes.

To count the permutations in (4), a cycle of length $2k$ contributes $z^{2k}/(2k)$ to the exponential generating function for cycles. The generating function for their unordered sets is
$\exp(\sum_{k\ge1}z^{2k}/(2k))=(1-z^2)^{-1/2}$, whose $z^{2m}$ coefficient times $(2m)!$ equals $((2m-1)!!)^2$.

For arbitrary ordered input bases normalize the first to the standard basis by a simultaneous invertible coordinate change. Such a change multiplies the product of column determinants by a fixed nonzero scalar. Restoring the future bases to standard ones contributes additional nonzero determinant factors, hence preserves support. Write $B$ for the matrix of second-basis row vectors after this normalization. Multilinearity yields the exact identity

$$
w_B(r)=\sum_{\tau\in S_n}\operatorname{sgn}(\tau)
\Big(\prod_x B_{x,\tau(x)}\Big)W(\tau\circ r).
\tag{5}
$$

Indeed, after expansion into standard vectors, a surviving second row must use each symbol once because the first and future rows already use it $n-1$ times and each column must use it once. The two sign factors $\operatorname{sgn}(r)$ and $\operatorname{sgn}(\tau\circ r)$ give $\operatorname{sgn}(\tau)$. Thus for every partial prescription on $r$, formula (1) also gives the corresponding sum in (5) after composing the prescription with $\tau$. Use the colored count in Section 3 before reduction modulo $p$.

In particular, for distinct slots $i,j$ and distinct labels $x,y$, put $D_{xi}=B_{xi}(B^{-1})_{ix}$. Then

$$
\sum_{r(i)=x,\ r(j)=y}w_B(r)=M\det(B)(D_{xj}+D_{yi}).
\tag{6}
$$

To see this, the two arrows $i\to\tau(x)$ and $j\to\tau(y)$ have mass $M$ for each of the connections $\tau(x)=j$, $\tau(y)=i$ that holds. Both connections give a 2-cycle of mass $2M$ in the field. One connection gives a path of length two and mass $C(n-2)!=M$ in the field. When neither holds we have a loop or two disjoint edges, of masses zero or $C(n-1)!/(n-3)=0$ in the field. Summing the determinant expansion over $\tau$ with $\tau(x)=j$ gives $B_{xj}$ times its cofactor, as required.

## 5. A stronger uniform bound for arbitrary bases

**Theorem 2.** For $n=2m=p+1$ and $p\ge5$, at least the number in (2) of the second permutations have nonzero score.

Let $S=\{r:w_B(r)\ne0\}$. By (3), every member has a different member agreeing off any chosen triple. The inverse family has the same property because a triple of labels pulls back to a triple of slots. Prescribing images and deleting those slots and labels preserves the property for the remaining bijections.

**Counting lemma.** On $s$ slots a nonempty family with this property has at least $\lfloor s/2\rfloor!\lceil s/2\rceil!$ members. To see this, take a member $r$ and a slot $i$ seeing the largest number $d$ of labels. There are $s-d$ slots whose $r$-labels never occur at $i$. For two distinct such slots $j,k$, an alternative on the triple $i,j,k$ must fix $i$, hence swaps $j,k$. Thus if the set is nonempty each of its slots sees at least $s-d$ labels, counting its own. So $d\ge\lceil s/2\rceil$. Partition at $i$ and induct from $s=0$. In particular every nonempty family with two prescribed images contributes at least $((m-1)!)^2$ members.

By (6), $D_{xj}+D_{yi}\ne0$ guarantees a nonempty family for $r(i)=x,r(j)=y$. This implication remains true for the inverse family with $D$ transposed. Every row and column of $D$ sums to one.

First suppose some row $x$ has a value $u$ occurring $k$ times with $1\le k<m$. The same argument applies to a column by inversion. Partition by the position $i$ of $x$. For each $i$ with at least one occurrence of $u$ outside $i$, let $k_i=k-\mathbf1_{D_{xi}=u}$.

* If no $y\ne x$ has $D_{yi}=-u$, choose $j\ne i$ with $D_{xj}=u$. All $p$ choices of $y\ne x$ occur at that $j$.
* Otherwise fix one $y\ne x$ with $D_{yi}=-u$. Every $j\ne i$ with $D_{xj}\ne u$ occurs as the position of this $y$. There are $p-k_i$ such positions.

Either choice produces at least $p-k_i$ disjoint nonempty families with two prescribed images. If $k\ge2$, summing over $i$ gives $n(p-k)+k\ge 2m^2+m-1$. If $k=1$, omit the unique occurrence, obtaining $p(p-1)\ge2m^2+m-1$ because the difference is $(m-3)(2m-1)$.

It remains to treat matrices without such a row or column. Every row and column is constant or has two distinct values each occurring $m$ times. A constant value must be $1$ since $n=1$ in the field. A two-value set $\{a,b\}$ satisfies $a+b=2$ since $2m=1$ in the field. After deleting any one entry these sets of distinct values are unchanged. For any $x,i$, the set of values in row $x$ outside $i$ cannot equal the negatives of those in column $i$ outside $x$. Singletons would require $1=-1$, and two-element sets would require $2=-2$. A value in the symmetric difference gives a fixed $j$ admitting all $p$ labels or a fixed $y$ admitting all $p$ slots. This gives $np$ disjoint families, more than required. Multiplication by the counting lemma proves (2).

The nonzero-score continuation principle is [Strategy.lean, theorem play](https://github.com/Svyable/500/blob/195a26246e56af0e979defe86b295ff453d1452b/novel/476-prime-successor/Strategy.lean). For background on the online game and the alternating method see [Bollen and Draisma](https://arxiv.org/abs/1312.5953).

## Verification and scope

Run `python3 check_cycles.py` from this directory. The program enumerates all reduced Latin squares independently, restores the orders of the rows after the first, and compares **every** partial injection against (1) via the colored count.

| Order | Reduced squares | Injections tested | $C$ | Nonzero complete second rows |
|---:|---:|---:|---:|---:|
| 2 | 1 | 7 | 1/2 | 1 |
| 4 | 4 | 209 | 1 | 9 |
| 6 | 9,408 | 13,327 | 384 | 225 |

These checks concern the integer identity. The Lean proof of Theorem 2 uses an alternative argument in the case without rare entries. The results neither settle the Alon–Tarsi nonvanishing problem in all even orders nor classify winning permutations with zero signed score.
