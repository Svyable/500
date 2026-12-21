# A three-block bound with no assumptions on symbol multiplicities

Let $S\subseteq A\times B\times C$ be finite. Assume that any three distinct
words have three different symbols in some coordinate. Put
$N=|A|+|B|+|C|$ and $K=\max(9,\lfloor(N+3)/2\rfloor)$.

**Theorem.** $9|S|\le NK$. If each alphabet has size ten, then
$|S|\le52$, improving the direct substitution by one.

## Proof

Call a symbol private if it occurs just once in its coordinate in $S$.
Delete every word containing a private symbol in a single pass. Write
$T$ for the survivors, $m=|T|$, $r=|S|-m$. At least $r$ distinct
coordinate-symbol pairs have degree zero in $T$, since each deletion
can be assigned its own private symbol.

Two survivors cannot agree in two coordinates. Otherwise a third word
in $S$ repeating the first survivor's remaining symbol would violate
separation. It really is a third word since the first two are distinct.

Fix a survivor $x$. On the union of its first and second coordinate
fibers in $T$, the third coordinate is injective. Indeed a collision
within one fiber was just excluded. A collision across the two fibers
away from $x$ would give an unseparated triple with $x$. The fibers
meet only at $x$, so their degrees sum to at most $|C|+1$.
Cycling coordinates and adding gives degree sum at most $K$ at $x$.
Thus over all $N$ coordinate-symbol pairs, with degrees $d$ in $T$,

$$\sum d=3m,\qquad \sum d^2\le Km.$$

Each deleted word has reserved a different zero degree, so

$$9Kr\le K^2r\le\sum(3d-K)^2
\le 9Km-18Km+NK^2.$$

Divide by $K$ and rearrange to obtain the theorem.

For ten symbols per coordinate, $K=16$. Every integer degree satisfies
$(d-5)(d-6)\ge0$, and each reserved zero contributes 30. Hence

$$30r\le\sum(d-5)(d-6)\le16m-33m+900.$$

Consequently $17|S|+13r\le900$, and $53\cdot17=901$ rules out 53 words.
This is an upper bound only. It neither asserts attainability nor
settles the asymptotic trifference problem.
