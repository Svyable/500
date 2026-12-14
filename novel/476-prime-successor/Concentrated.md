# Sparse second-placement support forces matrix structure

Written reduction, December 14, 2026. AI-assisted. This argument uses the two-slot identity from #85. The structural conclusion below has not been checked in Lean. No priority claim.

## Statement

Let $n=p+1$ for an odd prime $p$, $B$ the normalized second transition over a field of characteristic $p$, and $Y=B^{-1}$. Use $A=W(a,b,a,b,b,a)$ and $M=M(a,b,a,b)\ne0$ in the notation of RawMoment.lean. Let $S$ be the nonzero signed-score support, $s=|S|$, and put

$$t=(2M-A)/(4M),\qquad H=2t^2-2t+1.$$

Call $(x,i)$ good when $B_{xi}Y_{ix}=t$. Assume $t\ne0$, at most $d$ bad cells per row and column, and

$$4s+5dn<n^2.$$

Then diagonal rescaling $B'=LBR$, $Y'=R^{-1}YL^{-1}$ gives the following alternatives.

1. All cells are good. This is the flat case since each row of the products sums to one and $n=1$ in the field.
2. There is a bad cell and $H\ne0$. After rescaling, at least $n^2-3dn-s$ cells have **both** $B'_{xi}=1$ and $Y'_{ix}=t$. Thus $B'$ and its transposed inverse agree with constant matrices off a common small exceptional set.
3. If $H=0$, one can arrange **exactly** $Y'=t(B')^T$, with $B'_{xi}\in\{1,-1\}$ on every good cell. This branch requires $p\equiv1\bmod4$ since $(2t-1)^2=-1$ and the signed counts place $t$ in the prime field.

If $t=0$ the separate quadratic_scores theorem in #85 already applies.

## Proof

Fix a corner $(x,i)$ and vary $(y,j)$. On the three good cells $(x,j),(y,i),(y,j)$ define

$$z=B_{xj}B_{yi}/B_{yj},\quad b=B_{xi},\quad u=Y_{ix},\quad v=bu.$$

Call the opposite order present if some supported permutation sends $j$ to $x$ and $i$ to $y$. For this fixed corner there are at most $s$ present pairs, because each permutation determines $(y,j)=(r(i),r^{-1}(x))$.

For $x\ne y,i\ne j$ an absent opposite order gives, by blank_two and two_slots with slots $j,i$,

$$2t(t^2b/z-tuz)=H(v-t). \tag{1}$$

Indeed the wedge difference is $t^2-vt-tuz+t^2b/z$. Substitute $A=2M-4Mt$ and cancel $2M$. When the corner too is good, (1) says $z^2=b^2$. This last equality also holds tautologically for repeated rows or slots.

**Every fully good rectangle has square cross ratio one.** Fix its two rows and two slots. Vary a common auxiliary row and slot. At most $5dn$ choices fail goodness on one of the five new cells, and at most $4s$ choices have a present opposite for one of the four corners. There is a remaining auxiliary pair. Apply the square equality to the four rectangles joining that pair to the corners and cancel the nonzero auxiliary entries. This also works if the auxiliary pair repeats an index.

**Normalize the squares.** Fix a reference row $x_0$. For each row $x$ the quotient $B_{xi}^2/B_{x_0i}^2$ is constant over common good slots. Divide row $x$ by an actual entry quotient at one such slot. After this operation all good entries of any column have the same square. Indeed any two rows and the reference row have a common good slot since $3d<n$, and the rectangle equality transports that square comparison. Divide each column by one of its good entries. All good entries now equal signs and the corresponding inverse entries are $t$ times those signs. Equation (1) is invariant because $b,z$ scale together and $u$ scales reciprocally.

For each bad corner at least $n^2-3dn-s>0$ auxiliary pairs have three good cells and absent opposite order. Repeated indices cannot occur here since the corner is bad. For all these pairs $z=\pm1$, so (1) reduces to

$$2t^2(tb-u)z=H(v-t). \tag{2}$$

When $H=0$, this forces $u=tb$ at every bad corner, proving the exact inverse assertion. Otherwise fix any bad corner. The right hand side is nonzero, hence all these pairs have the **same** $z=z_0$. On them $B_{yj}=B_{yi}B_{xj}/z_0$. Scale row $y$ by $1/B_{yi}$ where $(y,i)$ is good and column $j$ by $z_0/B_{xj}$ where $(x,j)$ is good, taking unit factors elsewhere. The specified entries become one and their inverse partners become $t$. This proves the claim.

## Scope and review points

The pigeonhole step needs column as well as row concentration. The row argument in #117 transposes by exchanging slots and labels and replacing each permutation by its inverse, since the empty-pair equation is symmetric in these roles. In particular the proposed bound there would permit $d=\lfloor18s/n+3\rfloor$; one sufficient numerical regime is $94s+15n<n^2$. This implication uses the written transpose, not an additional Lean endpoint.

The conclusion about constant entries is global, with no bound on how those remaining exceptions distribute after scaling. A rank-one matrix plus a sparse correction can still be invertible. The open step is to force support from the correction or handle the orthogonal case. Review should check the orientation of the missing order, the inverse scaling in (1), and the common-slot argument over arbitrary extension fields.

## Stronger conclusion: an exact entrywise inverse relation

Suppose additionally $6(s+3dn)<n^2$. Write $e=s+3dn$. There is a single diagonal normalization in which **every** entry and inverse partner satisfy

$$2t^2(tB'_{xi}-Y'_{ix})=H(B'_{xi}Y'_{ix}-t). \tag{3}$$

For $H=0$ this is already proved. If all cells are good, square normalization suffices. Otherwise start in the normalization with at least $n^2-e$ good entries equal to one. It still has signs on all good cells since the last rescaling used only signs.

For each bad corner $(x,i)$, equation (2) fixes a sign $z_{xi}$. On at least $n^2-2e$ pairs $(y,j)$ we have $B_{xj}B_{yi}=z_{xi}$ with both factors good: intersect its admissible pairs with the common set on which $B_{yj}=1$ is good. Freeze a $y$ with at least $n-2e/n$ such partners. Thus row $x$ has a strict majority sign $\rho_x$ on good entries, occurring at least $n-2e/n$ times. Likewise column $i$ has a majority sign $\kappa_i$. These choices depend only on the vertex, even for disconnected components of the bad-cell graph. At most $4e$ pairs fail one of the two majority requirements. Since $6e<n^2$, some admissible pair with $B_{yj}=1$ meets both. Hence $z_{xi}=\rho_x\kappa_i$ simultaneously on every bad cell.

Multiply each incident row and column by its majority sign and leave unincident vertices unchanged. Both $b$ and $u$ at a bad cell acquire the factor $z_{xi}$, proving (3). On good cells $u=tb$ and $bu=t$ already. The final normalization retains at most $e+2ne/(n-2e/n)$ exceptions to being good ones, since each flipped row or column contained at least $n-2e/n$ original exceptions.

### Consequences independent of sparsity

Put $U=(Y')^T/t$ and $\lambda=H/(2t^2)$. Equation (3) reads

$$B'-U=\lambda(B'\circ U-J),$$

where $\circ$ is entrywise multiplication and $J$ is all ones. Both row and column sums of $B'-U$ equal $\lambda(1/t-1)$ in the field. In particular for the symmetric block matrix $C$ with off-diagonal blocks $B',(B')^T$ and zero diagonal blocks,

$$(C^2-\lambda(1/t-1)C-t^{-1}I)\mathbf{1}=0.$$

Indeed the off-diagonal blocks of $C^{-1}$ are $tU,tU^T$. This restricts the cyclic subspace of the all-ones vector to dimension at most two. It does not assert the quadratic identity on the entire space.
