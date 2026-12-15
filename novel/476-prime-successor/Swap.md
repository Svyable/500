# A signed intercalate identity and quadratic second-round vetoes

**Two proofs for independent review.** December 14, 2026. AI-assisted.
The identity is proved below over the integers. The Lean formalization
uses the [independent switching argument](trade.md) and does not need
the determinant calculation.
No priority, external acceptance or optimality claim is made.

## Result

Let $p$ be an odd prime, $n=p+1$, and $K$ any field of characteristic $p$.
In online Rota, leave the first basis in its given order. For **every**
second basis, at least

$$
                         p(p+1)/2
$$

distinct permutations of it admit online winning continuations. In
particular an adversary may forbid any $p(p+1)/2-1$ entire permutations
of the second basis after seeing those two bases. Later bases can be
adaptive. The statement grants no further vetoes.

The only missing hypothesis of the existing
[quadratic_veto](Quadratic.lean) is the signed-count equality $A=2M$
in $K$. We prove the stronger integer equality $nA=2M$ for **every even
order**. The factors in the proof must be cancelled before reducing the
integers to the field.

## 1. The marked square

Let $n\ge4$ be even. In each Latin square $L$ of order $n$, use
$\epsilon(L)$ equal to the product of all row signs and all column signs
as in [Latin.score](Latin.lean). Let $[P]$ denote the sum of these weights
over squares with property $P$. Choose two distinct rows $a,b$, two
distinct slots $i,j$ and three distinct symbols $x,y,z$. In those rows
and slots write

$$
 I=\left[\begin{matrix}x&y\\y&x\end{matrix}\right],
 \qquad Q=\left[\begin{matrix}x&y\\y&z\end{matrix}\right],
 \qquad Q'=\left[\begin{matrix}x&y\\z&x\end{matrix}\right].
$$

The row and column order in every display is fixed. Swapping the two
slots and interchanging the names $x,y$ sends the middle pattern to
the last. These operations preserve the weight in even order. Therefore
$Q=Q'$. We will prove the local identity

$$
                           I=Q+Q'=2Q.
$$

No choice of a first row is imposed at this step. A separate
[two-colour switching proof](trade.md) gives the same identity directly
from the row and column signs and works with a fixed exterior graph.

## 2. Why determinant coefficients have the right sign

Let $\sigma_t$ send a row to the column containing symbol $t$ in that
row. On the set of ordered pairs consider the permutations
$R:(r,c)\mapsto(r,L(r,c))$ and $C:(r,c)\mapsto(L(r,c),c)$.
Their signs multiply to $\epsilon(L)$. But
$CR^{-1}:(r,t)\mapsto(t,\sigma_t(r))$ is a permutation within the
fibers of $t$ followed by swapping coordinates. Thus

$$
                \epsilon(L)=(-1)^{\binom n2}\prod_t\operatorname{sgn}(\sigma_t).
$$

Let $X$ be a generic $n$ by $n$ matrix of commuting indeterminates,
$f=\det X$ and $Z=\prod_{r,c}X_{rc}$. Expand a product of $n$
determinants, one **labelled** factor per symbol. Selecting one term per
factor chooses the permutations $\sigma_t$. Its monomial is $Z$ precisely
when each cell is covered once. This is a bijection with Latin squares,
and the coefficient sign has just been identified. Marking a cell by a
fixed symbol means retaining exactly those terms of that symbol's
determinant containing the corresponding variable. There is no factorial
multiplicity at this step.

## 3. The four derivatives

Put the marked rows and slots first. Denote the top-left block of $X$ by
$\left(\begin{smallmatrix}r&s\\t&u\end{smallmatrix}\right)$.
Let $H$ be the determinant after deleting these two rows and two columns.
Subscripts on $f$ denote formal partial derivatives. We have
$f_{ru}=H,\ f_{st}=-H$ and

$$
                    f_r f_u-f_s f_t=fH.                 \tag{1}
$$

For completeness, work in the fraction field of the generic entries.
The complementary block is invertible there. Its Schur complement has
entries $r',s',t',u'$ equal to $r,s,t,u$ plus terms independent of those
four variables. Thus $f=H(r'u'-s't')$. Differentiation gives (1) and the
two mixed derivatives. These are polynomial identities over the integers
since that polynomial ring embeds in the fraction field.

Write $\Lambda(g)=(-1)^{\binom n2}[Z](rstu\,g)$. Separate the forced
entries from the other determinant terms. The two equal symbols in $I$
are forced once on each diagonal, giving opposite cofactor signs.
In $Q$ only the off-diagonal pair is forced together. In $Q'$ only the
main diagonal pair is forced together. Hence

$$
\begin{aligned}
 I  &=\Lambda(-H^2 f^{n-2}),\\
 Q  &=\Lambda(-H f_r f_u f^{n-3}),\\
 Q' &=\Lambda( H f_s f_t f^{n-3}).
\end{aligned}
$$

The $n-3$ free factors in the last two lines correspond to the symbols
other than $x,y,z$. No term involving a forced variable a second time
can survive the coefficient extraction. By (1) the last two integrands
add to the first. This proves the local identity with the required sign.

## 4. Return to the normalized counts

In [TwoCounts.lean](TwoCounts.lean), $M$ is the mass with row $a$ equal
to the identity and $L(b,i)=j$. The mass $A$ also imposes $L(b,j)=i$.
Fix $x,y$ as above but allow the lower right symbol to vary. It cannot
equal $y$. Its value $x$ contributes $I$, and each of the $n-2$ other
possible values contributes $Q$, by symbol symmetry. Thus

$$
           2\left[\begin{matrix}x&y\\y&*\end{matrix}\right]
                 =2I+2(n-2)Q=nI.
$$

There are $(n-2)!$ choices of the full first marked row $\alpha$ with
$\alpha(i)=x,\alpha(j)=y$. For each, renaming every symbol by
$\alpha^{-1}$ preserves the weight and gives exactly the normalized
conditions defining $M$ on the left and $A$ on the right. Cancel
$(n-2)!$ **over the integers** to obtain

$$
                             n A=2 M.
$$

Order two satisfies the same equality since the two conditions coincide.
For $n=p+1$ the scalar $n$ becomes one in $K$. The hypothesis of
[quadratic_scores and quadratic_veto](Quadratic.lean) follows, with no
restriction on the transition. In particular the case $A=-2M$ that led
to the three-slot analysis cannot occur in odd characteristic, since
$M\ne0$. The proof does not use those analyses or the weaker uniform
bound in [#119](https://github.com/Svyable/500/pull/119).

## 5. Consequence and checks

A second consequence is an exact signed first moment. Let $N(L)$ count
two-by-two Latin subsquares. Summing over the choices of a row pair and a
column pair gives

$$
         \sum_L\epsilon(L)N(L)=\binom n2\sum_L\epsilon(L).
$$

Indeed the probability that $L(b,i)=L(a,j)$ under signed summation
is formally $1/(n-1)$ by symmetry among the $n-1$ slots other than $i$,
and the local formula supplies $2/n$ for the reverse assignment. This
calculation is an identity after clearing denominators and never divides
by the signed total, which could vanish.

[The finite check](check_intercalate.py) enumerates reduced Latin squares
at orders four and six, permits each nonfirst row to serve as row $b$,
and restores the other row orders. It tests the integer masses, local
pattern relation after unpinning, and the signed first moment directly.
[Intercalate.lean](Intercalate.lean) reduces the online endpoint to the
local signed pattern identity of Section 1. [Switch.lean](Switch.lean)
establishes the identity by switching. [AllQuadratic.lean](AllQuadratic.lean)
combines them in the theorem `PrimeRota.Two.all_quadratic_veto`.

The intended review checks are the sign of the coordinate swap, the
negative off-diagonal mixed derivative, the absence of a factorial in
the labelled coefficient extraction, and the integral cancellation
before reduction. This is a result about second-row choices in the
specified online game, with no claim about all ranks or general matroids.
