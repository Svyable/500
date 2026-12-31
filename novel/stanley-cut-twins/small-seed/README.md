# 42 vertices, six cuts, one bridge

Two nonisomorphic 42-vertex trees share the restricted $U_6$-polynomial.
This gives $\Phi(6)\le42<46$, refuting [Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11).
It does not determine the minimum or resolve unrestricted Stanley.

## The 11-vertex seed

Brackets list a root's children. Let $L=[]$, $P=[L]$, and set
$$
A=[[L,L,L,L],[P,P]],\qquad B=[[L,L,P],[L,L,P]].
$$
Exactly one child of $A$ has four children; neither child of $B$ does.

In a rooted cut polynomial, a deleted edge contributes $t$, the root
component of size $s$ contributes $z^{s-1}$, and each detached component
of size $j$ contributes $x_j$. Write $a,b$ for the seed polynomials.
The table records root size followed by sorted detached sizes; a number
in the following parentheses is the multiplicity.

| Cuts | Common rooted deck |
|---|---|
| 0 | (11: ∅) |
| 1 | (6:5) (2), (9:2) (2), (10:1) (6) |
| 2 | (1:5,5) (1), (4:2,5) (2), (5:1,5) (6), (6:1,4) (6), (6:2,3) (2), (7:2,2) (1), (8:1,2) (10), (9:1,1) (17) |

Thus $t^3\mid(a-b)$; see [Seed.lean](Seed.lean).

## The crossed bridge

Identify roots within each half (denoted by juxtaposition), then join
the two half-roots by one edge. Use halves $AC\mid BD$ in one tree and
$AD\mid BC$ in the other. This is the construction of [Aliste-Prieto,
de Mier and Zamora, Theorem 12](https://arxiv.org/pdf/2002.08186#page=9).
Identifying roots multiplies rooted polynomials; the exponent $s-1$
accounts for the shared vertex. Let $H$ close a root by replacing
$z^{s-1}$ with $x_s$ linearly over the cut and detached-component variables.

When the bridge is kept, both trees contribute $H(zabcd)$.
When it is deleted, set $u=a-b$, $v=c-d$, $x=H(bd)$, $y=H(ud)$,
$z_0=H(bv)$, and $w=H(uv)$. The difference is
$$
t\big((x+y+z_0+w)x-(x+y)(x+z_0)\big)=t(xw-yz_0).
$$
If $t^r\mid u$ and $t^s\mid v$, both bracket terms are divisible by
$t^{r+s}$. The bridge buys one additional power of $t$.

For the 42-vertex pair take $C=A$, $D=B$. Both half sizes are 21,
and the cut difference is divisible by $t^7$. The joining edge is
the unique edge splitting either tree into equal halves. The rooted
child multisets of the halves are $2X,2Y$ versus $X+Y,X+Y$, where
$X\ne Y$ are the child multisets of $A,B$. Neither $2X$ nor $2Y$
equals $X+Y$, so the unrooted trees differ.

## Companion: 32 vertices already suffice at five cuts

Keep $A,B$ and use the authors' six-vertex seeds (Proposition 11),
$C=[L,L,[P]]$ and $D=[P,[L,L]]$. Both have one-cut detached sizes
$1,1,1,2,3$, so $t^2\mid(c-d)$. Each half has $11+6-1=16$ vertices,
and the same determinant shows agreement through five cuts.

Each tree has exactly one vertex of degree six: the root of the half
containing $C$. It has two neighbors of degree five in $AC\mid BD$,
but only one in $AD\mid BC$. This proves nonisomorphism and gives
$\Phi(5)\le32<34$, an earlier violation of the same conjecture.

In the following zero-based parent arrays, −1 marks the root.
Exact ordinary cut-deck enumeration matches all 206,368 cut sets
per tree through five cuts. At six cuts 29 partition counts differ.
For $(1,1,2,3,3,6,16)$ the counts are 94 and 93, respectively.

```text
[-1,0,1,1,1,1,0,6,7,6,9,0,0,0,13,14,0,16,17,17,17,20,16,22,22,22,25,16,27,16,29,29]
[-1,0,1,1,1,1,0,6,7,6,9,0,11,0,13,13,0,16,17,17,17,20,16,22,22,22,25,16,16,16,29,30]
```

[Details and the 170-vertex extension](DETAILS.md).
[Lean](Lift.lean) checks the symmetric bridge algebra for the 42-vertex
construction; the ordinary-graph interpretation and the mixed-seed proof
above are written arguments. [Exact replay](audit.py) checks the 42-vertex
cut counts through grade seven. No priority or minimality claim.

## Why the five-cut equality is a bijection

A cut is the bridge decision and four local masks on the seed pairs
$A,B$ and $C,D$. Choose fixed bijections of local masks with matching
rooted signatures through two cuts for $A,B$ and through one cut for
$C,D$. Pair masks in increasing order within each signature bucket.
Both bijections preserve the number of cuts and the size of the root
component, as well as the multiset of detached component sizes.

1. **Keep the bridge.** Move the $C,D$ masks with their own seeds to
   the opposite halves. There is one joined root component in either
   tree, so its size depends only on the sum of all four root sizes.
2. **Cut the bridge; both $A,B$ masks use at most two cuts.** Use the
   local $A,B$ bijection to exchange their signatures, and move both
   $C,D$ masks with their own seeds. This swaps the two half profiles.
3. **Cut the bridge; an $A,B$ mask uses at least three cuts.** There are
   at most four local cuts in total, so each $C,D$ mask uses at most
   one. Keep the $A,B$ masks and use the $C,D$ bijection to exchange
   their signatures without moving the half. This preserves each
   half profile.

Each operation preserves the condition selecting it, so the same
branch with inverse local bijections recovers the original cut.
The branches handle 174,437, 26,471 and 5,460 masks, respectively,
in the direct [replay](audit.py). Mask 35,847 (three $A$ cuts, two $C$
cuts and the bridge, bit $j$ deleting child $j+1$) is the six-cut
negative control: neither local-swap condition holds. The held-out
grade-six coefficient difference above tests the polynomial result
separately.

[MixedGraph.lean](MixedGraph.lean) states treehood and nonisomorphism
for the ordinary Mathlib graphs of the displayed parent arrays.
[MixedCut.lean](MixedCut.lean) connects masked parent representatives
to reachability after ordinary edge deletion and proves the cut-budget
split. The remaining formal seam is to transport each local mask
bijection through the crossing of the four seed embeddings, preserving
the whole component-size multiset. The full bijection above is a
written proof with finite independent replay, not an end-to-end Lean
coefficient equality.
