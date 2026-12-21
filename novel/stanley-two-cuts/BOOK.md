# Two trees, one determinant

**Theorem.** Let $\Phi(m)$ be the least order of a pair of nonisomorphic trees with the same restricted $U_m$. Then

$$
\Phi(14)\le 255 < 766=6\cdot 2^7-2,
\qquad \Phi(m)\le 4(m+1)^2-1 \quad(m\ge1).
$$

This contradicts [Aliste-Prieto, de Mier and Zamora, Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11). Their truncation keeps partitions of length at most $m+1$, so for trees it counts edge deletions of size at most $m$.

## The construction

Start with the three-vertex path rooted in the middle or at an end. Write $[A,B]$ for a new root above two child trees. At each round replace $A,B$ by

$$
X=[[A,A],[B,B]],\qquad Y=[[A,B],[B,A]].
$$

No pure pair can match a mixed pair, so rooted nonisomorphism persists. Each new root separates two equal branches and is the unique centroid. Indeed, deleting any other vertex leaves the root with at least one whole branch, more than half the vertices. Thus an unrooted isomorphism is also impossible.

## The proof

Sum over edge deletions, giving each deletion weight $t$, the root component of order $i$ weight $z^i$, and every other component of order $j$ weight $x_j$. Call the sum $F$. Closing the root means applying the linear map $D:z^i\mapsto x_i$ over $\mathbb Z[t,x_1,x_2,\ldots]$ for $i\ge1$. Then $DF$ records the ordinary cut counts.

A branch contributes $u=F_A+tDF_A$ or $v=F_B+tDF_B$, according as its tree is $A$ or $B$. The two terms keep or delete the incoming edge. Put $J(w)=zw+tD(zw)$.

**Subtract one input from the other.** The determinant is unchanged.

$$
\frac{F_X-F_Y}{z}
= J(u^2)J(v^2)-J(uv)^2
= J((u-v)^2)J(v^2)-J((u-v)v)^2 .
$$

Indeed this is the Gram determinant of the symmetric bilinear form $(p,q)\mapsto J(pq)$ on the two inputs. If $t^r$ divides $F_A-F_B$, write $u-v=t^rh$. Pull out $t^{2r}$ from the right side. Modulo $t$ the remaining determinant is

$$
(zh^2)(zv^2)-(zhv)^2=0.
$$

That gives the extra factor of $t$. Starting at $(r,N)=(1,3)$, each round sends $(r,N)$ to $(2r+1,4N+3)$. Hence $N=(r+1)^2-1$. Three rounds give $(15,255)$. Closing the root preserves divisibility, so the two trees agree through 14 cuts. For the first $r>m$ we have $r\le 2m+1$, proving the general bound. $\square$

## Why the next cut always distinguishes them

Set $x_i=i$. Closing is now differentiation in $z$ at $1$. Record the two branches as $p=(u(1),u'(1))=(a,b)$ and $q=(v(1),v'(1))=(c,d)$, and set $\Delta=ad-bc$. The new branch above them has coordinates $(H_t,Q)$, where

$$
Q=ac+ad+bc,\qquad H_s=ac+sQ .
$$

The matrices of $H_s$ and $Q$ have determinants $-s^2$ and $-1$. Taking their Gram determinants on $p,q$ multiplies these by $\Delta^2$. At the top vertex, use $Q=(a+b)(c+d)-bd$. The sum of the two coordinates in each child row is $H_{t+1}$, so

$$
b_X-b_Y=-(t+1)^2\Delta^2+\Delta^2=-t(t+2)\Delta^2,
\qquad a_X-a_Y=-t^2\Delta^2+t(b_X-b_Y).
$$

For the starting path both closed polynomials are $3+4t+t^2$ and the first coordinates differ by $-t$. Thus $\Delta=-t(3+4t+t^2)$. If its leading term at zero is $Lt^r$, the first closed difference is $-2L^2t^{2r+1}$. The first-coordinate difference starts later. Since $a_Y(0)=1$, the new determinant $(a_X-a_Y)b_Y-(b_X-b_Y)a_Y$ starts with $2L^2t^{2r+1}$. This proves exactness at every round.

| Vertices | Agreement through | First difference | Weighted gap |
|---:|---:|---:|---:|
| 15 | 2 cuts | 3 cuts | −18 |
| 63 | 6 cuts | 7 cuts | −648 |
| 255 | 14 cuts | 15 cuts | −839,808 |

The weighted gap sums the products of component orders on the first tree and subtracts the corresponding sum on the second. These are collisions for restricted polynomials. Stanley's unrestricted conjecture remains open.

## Provenance and formal scope

[PR #286](https://github.com/Svyable/500/pull/286) gives a related determinant proof from a seven-vertex seed. The three-vertex seed used here halves the order plus one. No claim of priority is made.

[Tower.lean](Tower.lean) and [AllDepths.lean](AllDepths.lean) prove the collision and the quadratic bound by direct state enumeration identities in the binary-tree model. [Book.lean](Book.lean) verifies the two scalar identities for the recursive coordinates at every integer evaluation and every round. The interpretation of those coordinates as polynomial evaluations, the leading-term induction, and the ordinary graph interpretation above are on paper. See [the replay notes](RESTRICTED-U.md) for the independent checks.
