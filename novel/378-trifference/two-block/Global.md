# A three-block bound with no assumptions on symbol multiplicities

Let $S\subseteq A\times B\times C$ be finite. Assume that any three distinct
words have three different symbols in some coordinate. Put
$N=|A|+|B|+|C|$ and $K=\max(9,\lfloor(N+3)/2\rfloor)$.

**Theorem.** $9|S|\le NK$. If each alphabet has size ten, then
$|S|\le46$ by the second count below.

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

`Trifference.ThreeBlock.ten_bound_46` improves 52 to **46** for the same
hypotheses. Use the same survivor set T. Fix a row of degree d and take U
to be all words in other rows using one of its d columns. U uses at most
nine rows and d columns. Its colors avoid **all d** colors of the fixed row.
Indeed, at the fixed word in the shared column, the decoder is injective
on the union of its row and column.

Write M = |U|. At each word of U the row and column degrees in U sum
to at most 11−d by that same decoder. Summing gives

$$\sum r_i^2+\sum c_j^2\le (11-d)M.$$

Use the integer inequalities $r^2\ge3r-2$ and $c^2\ge9c-20$.
Then $(d+1)M\le18+20d$, so $M\le19$.

### Why 19 fails

Suppose $M=19$. The integer tangent $z^2\ge(2k+1)z-k(k+1)$
with $k=2$ gives row energy at least 41. For the columns choose $k=5$
and then $k=2$. Comparing each lower bound with the energy budget gives
$11d\ge41$ and $13d\le73$, hence $d=4$ or $5$.

Some row in U has at least three words. Mark three of its columns.
The decoder forces each marked column to have degree at most $8-d$.
Use the column tangent with $k=9-d$. Each marked column saves at least
two more units since $(z-k)(z-k-1)\ge2$ for $z<k$.

| d | Minimum row energy | Minimum column energy with marks | Total budget |
|---|---|---|---|
| 4 | 41 | 95 | 133 |
| 5 | 41 | 77 | 114 |

Both totals exceed the budget. Every neighborhood therefore has at most
18 words. This is the only step that needs the placement of the three marks.

### Why 47 fails

Let A and B count private row and column symbols in the original family.
A private row contributes no survivors. Summing M over rows counts every
ordered pair of distinct survivors in a common column exactly once.
For survivor column degrees e this gives

$$8m-20(10-B)\le\sum e(e-1)\le18(10-A).$$

Rotate coordinates twice. Each deletion consumes a private symbol,
so $24m+38r\le1140$. If $m+r\ge47$ then $r=0$ and $m=47$.

Fix a column of degree d. Its d incident rows have combined degree
$L\le d+18$. For the row degrees z use the tangent at 3 on these rows
and at 5 on all others. Counting neighborhoods from columns gives

$$11m+18d-4L-300\le\sum z^2\le m+180.$$

Thus $10m+14d\le552$, forcing $d\le5$. Now a row of degree j sees
at most $\min(4j,18)\le 2j+8$ other words. Counting by columns again,

$$8m-200\le\sum e(e-1)\le2m+80.$$

This rules out 47.

**Limit of the final count.** On indices modulo ten take columns i through
i+4 in row i, omitting the diagonal at 0, 2, 5 and 7. This gives 46 cells.
Each full row sees 18 other words and each short row sees 15. The same
holds for columns. Thus the final degree inequalities allow 46. This
example only tests the degree count. It does not certify a coloring.

### A family of 40

The companion theorem `ten_lower_40` takes all triples
$(x,x+i,x+2i)$ modulo ten for $i\in\{0,1,3,4\}$.
If the first coordinates agree for words X and Y, the second for Y and Z,
and the third for Z and X, then $i_Y+i_Z=2i_X$ modulo ten.
Both sides lie between zero and eight. The four steps have no nonconstant
three-term progression, so the words coincide. This also rules out any
pair agreeing twice by repeating a word. Thus every triple of distinct
words separates in some coordinate. The certified interval is **40 to 46**.
