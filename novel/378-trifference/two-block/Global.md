# A three-block bound with no assumptions on symbol multiplicities

Let $S\subseteq A\times B\times C$ be finite. Assume that any three distinct
words have three different symbols in some coordinate. Put
$N=|A|+|B|+|C|$ and $K=\max(9,\lfloor(N+3)/2\rfloor)$.

**Theorem.** $9|S|\le NK$. If each alphabet has size ten, then
$|S|\le48$ by the second count below.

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

## Counting a second neighborhood

`Trifference.ThreeBlock.ten_bound_48` improves 52 to **48** for the same
hypotheses. Use the same survivor set T. Fix a row of degree d and take U
to be all words in other rows using one of its d columns. U uses at most
nine rows and d columns. Its colors avoid **all d** colors of the fixed row.
Indeed, at the fixed word in the shared column, the decoder is injective
on the union of its row and column.

Write M = |U|. At each word of U the row and column degrees in U sum
to at most 11−d by that same decoder. Summing gives

$$\sum r_i^2+\sum c_j^2\le (11-d)M.$$

Use the integer inequalities $r^2\ge3r-2$ and $c^2\ge9c-20$.
Then $(d+1)M\le18+20d$, so M ≤ 19. In particular the local bound
does not require uniform degrees.

Let A and B count private row and column symbols in the original family.
A private row contributes no survivors. Summing M over rows counts every
ordered pair of distinct survivors in a common column exactly once.
For survivor column degrees e this gives

$$8m-20(10-B)\le\sum e(e-1)\le19(10-A).$$

Rotate coordinates twice. Each deleted word has at least one private
symbol, so $24m+39r\le1170$. Thus $24|S|\le1170<24\cdot49$.

**Limit of the count.** The row and column inequalities alone allow 48.
On indices modulo 10 take columns i through i+4 in row i, then omit
(0,0) and (5,5). The two short rows see 16 other words each and the
eight full rows see 19 each. The same holds for columns. This is a
two-coordinate projection only. No compatible coloring is asserted.
