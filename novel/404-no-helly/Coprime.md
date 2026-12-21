# Which tile sizes have a finite Helly bound for least periods?

Fix $m>1$. Call a family of $m$-element integer sets compatible at $P>0$
if they tile $\mathbb Z$ by unique sums with one common complement of
**least** period $P$. Ask for a Helly bound uniform in $P$.

* For a prime power, two suffice by the [anchor theorem](../426-period-spectrum/README.md).
* For every other $m$ and every $n\ge3$, there are $n$ tiles and a period
  $P$ for which every deletion works and the whole family fails. The same
  tiles all tile with $m\mathbb Z$.

The construction below generalizes the [six-point construction](README.md).
The period may grow with $n$. This concerns the simultaneous least-period
question, separate from the unrestricted Coven–Meyerowitz conjecture.

## Construction

Write $m=ab$ with $a,b>1$ coprime and $b\ge3$, by separating prime powers.
Choose $k=n-2$. Take $k+3$ distinct odd primes avoiding $m$ as moduli for
$u=(x,y,w,z_1,\ldots,z_k)$, and let $P$ be $m$ times their product.
Use CRT coordinates $(i,j;u)$ modulo $P$, with $i$ modulo $a$ and $j$
modulo $b$. For each of the following tiles take one representative per
label pair, with base displacement given in the table.

| Tile | Displacement |
|---|---|
| $A$ | $[i=0]e_x+[j=0]e_y$ |
| $D$ | $[j=0]e_w$ |
| $B_h$ | $[i=0]e_{z_h}$ |

Each projects bijectively modulo $m$. A $P$-periodic complement corresponds
to a subset of the CRT group. Unique sums there lift to unique integer
sums since each tile point has a distinct residue. Least period $P$ means
the subset has trivial translation stabilizer.

## Every deletion works

Use the graph $(p(u),q(u);u)$ with labels equal to one under the indicated
conditions and zero otherwise. Write $Z$ for the vector of all $z$ coordinates.

| Deleted | $p=1$ | $q=1$ |
|---|---|---|
| $A$ | $y=w=0$ | $x=0,\ Z=0$ |
| $D$ | $y=w=0$ | $w\ne0,\ x=0,\ Z=0$ |
| $B_h$ | $z_h=y=w=0$ | $z_h\ne0,\ x=0,\ Z_{-h}=0$ |

Fix the two target labels. The tile label $i$ must be the first target
minus $p$, and similarly for $j$. For each retained $B_i$, $p$ ignores
$z_i$, so the displacement is known from the target base and can be
subtracted uniquely. For retained $D$, use that $q$ ignores $w$.
For retained $A$, read the unchanged selector ($w$ or $z_h$).
At zero, $q=0$, so recover $y$ first and then $x$ since $p$ ignores $x$.
Otherwise $p=0$, so recover $x$ first and then $y$ since $q$ ignores $y$.

Multiplying a stabilizer by the base order leaves a label-only stabilizer,
necessarily zero for a graph. Coprimality kills the original label components.
Projection of the support of $p$ forces zero translation in each coordinate
where that support requires zero. The support of $q$ does the same for all
remaining coordinates. Both supports are nonempty.

## Why the full family fails

At fixed target labels $(r,s)$, a complement point with labels $(p,q)$
moves by the indicated displacement with $[i=0]=[p=r]$ and $[j=0]=[q=s]$.
Unique tiling says this map from complement points to base points is bijective.

First $D$ forces a graph. Two points at one base would both stay put for
$s$ distinct from both second labels, possible since $b\ge3$. Counting gives
one point everywhere. Then $D$ forces $q$ independent of $w$, since if
$q$ changes across a step, targeting its initial value moves the first point
onto the stationary second. Likewise each $B_h$ makes $p$ independent of
$z_h$. The same collision for $A$ along $x$ works by choosing $s$ different
from both second labels. Thus $p=p(y,w)$.

Fix $w,Z$ and adjacent rows $y,y+1$. If $p$ agrees, any change of $q$
at a common $x$ gives a collision by targeting its lower value, since both
points have equal horizontal displacement. If $p$ differs, then

$$q(x,y+1)=q(x+1,y)=q(x-1,y).$$

Indeed, target the upper first label to move the upper point right against
the lower point at $x+1$, or the lower first label to move the lower point
at $x-1$ right against the upper point. In either case unequal second labels
would allow targeting the lower second label, producing a collision.
Hence the lower row has period two and is constant by oddness. The upper
row is identical. In all cases $q$ ignores $y$.

If $p$ ignores $y$, the whole graph admits the $y$ step. Otherwise a
changing row pair at one $w$ works for every $Z$. Thus $q$ ignores $x$
there, hence everywhere by independence of $y,w$. The graph then admits
the $x$ step. Both contradict trivial stabilizer.

## Verification boundary

[CrossGrid.lean](CrossGrid.lean) proves the obstruction in abstract coordinates
using Init. The generation hypotheses say that two steps generate the $x$
cycle and single steps generate the other factors. The integer CRT translation,
deletion argument and arithmetic choice of moduli are paper proofs.
[cross_replay.py](cross_replay.py) checks actual integer residues for small
instances. No claim of historical priority.
