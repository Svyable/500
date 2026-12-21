# Nine points suffice in elementary abelian 3-groups

For every $n\ge 2$ there are $n$ distinct nine-point subsets of
$G=\mathbb F_3^{n+3}$ with the following property. Every proper subfamily
has a common tiling complement with trivial translation stabilizer. The
full family has none. All the tiles share an ordinary complement.

Consequently there is no finite Helly bound uniform in the dimension,
even with both the exponent and tile size fixed. This complements the
[prime-power result for integer tiles](../426-period-spectrum/README.md).
The group here is noncyclic. This does not settle the general integer CRT
construction in [Coprime.md](Coprime.md).

## A family with one tile per essential constraint

Put $k=n-2$. Write group coordinates as $(x,y,w,z;i,j)$ where $z$ has
$k$ entries and all scalars lie in $\mathbb F_3$. Each tile has exactly
one point for each pair $(i,j)$. The base part of that point is

| Tile | Base part |
|---|---|
| $A$ | $[i=0]e_x+[j=0]e_y$ |
| $D$ | $[j=0]e_w$ |
| $B_h$ | $[i=0]e_{z_h}$ for $1\le h\le k$ |

The subspace $i=j=0$ is a common ordinary complement.
For the stronger requirement, take a graph with last coordinates $p,q$
in $\{0,1\}$, using the following conditions for value one.

| Delete | $p=1$ | $q=1$ |
|---|---|---|
| $A$ | $y=w=0$ | $x=0,\ z=0$ |
| $D$ | $y=w=0$ | $x=0,\ w\ne0,\ z=0$ |
| $B_h$ | $y=w=z_h=0$ | $x=0,\ z=e_h$ |

For fixed target labels, the tile's first label is zero precisely when
the first target equals $p$, and likewise for $q$. A retained $B_i$
changes only $z_i$, which $p$ ignores. Similarly $D$ changes only $w$,
which $q$ ignores when $D$ is retained. For $A$, fix $w,z$. One label
is identically zero on the slice, so undo its corresponding displacement
first and then the other. This gives a unique preimage.

A stabilizer cannot translate either label by a nonzero amount, since
three successive translates would visit all three values. With labels
fixed, the support of $p$ forces zero displacement in $y,w$ and that
of $q$ forces zero displacement in $x,z$. Both supports are nonempty.

## Why all the tiles cannot work together

With $D$, two complement points over the same base would collide at a
second target label avoiding both of their second labels. Coverage then
forces a graph. The same collision test forces $q$ independent of $w$,
and each $B_h$ forces $p$ independent of $z_h$. In $A$ avoid both second
labels again to force $p$ independent of $x$.

At fixed $w,z$ compare consecutive $y$ rows. If their first labels agree,
then the second labels must agree column by column. Otherwise, targeting
each of the two different first labels in turn gives
$q(x,y+1)=q(x-1,y)=q(x+1,y)$, since a mismatch lets the lower point move
up into the upper point. A step of two generates $\mathbb F_3$, so both
rows are constant in $x$ and agree. Thus $q$ always ignores $y$.

If $p$ ignores $y$, the $y$ step preserves the complement. Otherwise
one changing row pair works at some $w$ for every $z$, because $p$
ignores $z$. Independence of $q$ from $y,w$ now propagates constancy in
$x$ everywhere, and the $x$ step preserves the complement.

## Lean statement and replay

[Nine.lean](Nine.lean) imports [CrossGrid.lean](CrossGrid.lean).
The endpoint is `Nine.unbounded`. A tile is represented by its function
from the nine label pairs to base vectors. Distinct functions give
distinct graphs. The complement is an arbitrary predicate on base
vectors and label pairs. `Tiles` eliminates the uniquely determined
tile label by subtraction, and requires exactly one complement point
per target sum. `Rigid` quantifies over every translation of every
coordinate.

Run from this directory with Lean 4.19.0.

```sh
lean -DwarningAsError=true -o CrossGrid.olean CrossGrid.lean
LEAN_PATH=. lean -DwarningAsError=true Nine.lean
```
