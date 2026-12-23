# A three-block bound with no assumptions on symbol multiplicities

Let $S\subseteq A\times B\times C$ be finite. Assume that any three distinct
words have three different symbols in some coordinate. Put
$N=|A|+|B|+|C|$ and $K=\max(9,\lfloor(N+3)/2\rfloor)$.

**Theorem.** $9|S|\le NK$. If each alphabet has size ten, then
$|S|\le46$ in Lean. The final section gives a computer-assisted proof of 44.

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

## The exact value with a finite computation

**The maximum is 44 by the computer-assisted argument below.** The unconditional
Lean bounds are 44 and 46. The upper bound 44 uses an external Python
enumeration and the mathematical transfer to `LocalCaps`. The Lean theorem
`ten_bound_44_of_local` takes this transfer as a hypothesis.

### Construction

The entries are column-color pairs, one line per row. The first two rows
are disjoint diagonal halves. All remaining pairs cross between halves.

| Row | Pairs |
|---|---|
| 0 | (0,0), (1,1), (2,2), (3,3), (4,4) |
| 1 | (5,5), (6,6), (7,7), (8,8), (9,9) |
| 2 | (3,5), (4,6), (7,0), (8,1), (9,2) |
| 3 | (0,5), (4,8), (6,1), (9,3) |
| 4 | (0,6), (3,8), (5,1), (9,4) |
| 5 | (1,5), (4,9), (6,2), (7,3) |
| 6 | (1,6), (3,9), (5,2), (7,4) |
| 7 | (2,5), (4,7), (6,0), (8,3) |
| 8 | (2,6), (3,7), (5,0), (8,4) |
| 9 | (0,7), (1,8), (2,9), (5,3), (6,4) |

`ten_lower_44` reads the three coordinate strings from right to left.
The pair (b,c) occupies bit 10b+c of the mask. The kernel checks that
column-color pairs are unique and that for distinct words in the same
row neither cross pair is occupied. This excludes both repeated pairs
and an unseparated triangle.

### The missing colors pay for the outside words

Fix a row of degree d among the m survivors. Partition the other words
by whether they use one of its columns or one of its colors. None uses
both, by the decoder. Let U use its columns, V use its colors, and W
use neither. Thus $m=d+|U|+|V|+|W|$.

Draw U as a binary matrix with d rows (pivot columns) and 10−d columns
(outside colors). A cell holds at most one word. Tag it by the original
row of the word. The cells with any one tag form an **induced matching**.
They have distinct endpoints, and either occupied cross cell would make
an unseparated triple with the tagged words.

For each of the nine possible tags, mark every matrix row touched by its
matching. A W word with this tag can use only a color absent from **all**
these marked rows. Otherwise this W word, the tagged word in a marked
row and the word supplying that color there would fail separation.
Within the tag, W colors are distinct. Thus the number of matrix columns
disjoint from the marked rows bounds the W contribution of that tag.
An unused tag gets the full 10−d allowance.

### Six finite checks

Run `python3 check44.py`. Sort the column masks, then identify matrices
under permutations of their d indices. For each remaining matrix pick
the first uncovered cell. Try every induced matching containing it and
consisting of uncovered cells. Test cross cells against the **original**
matrix. Subtract the matching and one tag, and maximize the sum of
allowances. Induction on the remaining cells proves coverage because the
first cell belongs to exactly one matching in any partition.

| d | Cells | Shapes | Maximum allowance for W |
|---|---|---|---|
| 2 | 15 | 1 | Infeasible |
| 3 | 16 | 18 | Infeasible |
| 4 | 17 | 100 | Infeasible |
| 5 | 18 | 130 | 0 |
| 5 | 17 | 234 | 5 |
| 4 | 16 | 180 | 8 |

Infeasibility persists for more cells since deletion preserves a partition
into induced matchings. It is symmetric under transpose. Only apply the
allowance bounds in the displayed orientation. Exchange columns and colors
of the original family to repeat the argument for V.

### From the table to the Lean hypothesis

* If $m\ge42$, then $|U|,|V|\le17$. Indeed the Lean neighborhood bound
  gives 18. Only d=5 permits 18 by infeasibility and rectangle area, and
  then W is empty, giving at most 41 words.
* If $m\ge45$, then both are at most 16. Only d=5 can reach 17 and
  $5+17+17+5=44$. We also have $|U|+|V|\le d+27$.
  For $d\ge5$ this follows from 32. For d=4, two 16s would give
  at most $4+16+16+8=44$. For d=3 each is at most 15, for d=2 at
  most 14, and for smaller d the rectangle area suffices.

These are precisely the bounds needed for `LocalCaps`, since its L and R
are $d+|U|$ and $d+|V|$. They apply after every rotation.

### The final count

Suppose there are at least 45 words. Write A, B, C for the private
symbol counts in the three blocks. Then $m+A+B+C\ge45$.
From the neighborhood bound k we have the three rotations of
$8m+kA+20B\le200+10k$. With k=18 their sum gives $m\ge41$.
At 41 every pair of private counts sums to at most two, impossible
since their total is at least four. Now take k=17. At 42 every pair
sums to at most two and a pair of ones already costs 37, exceeding 34.
At 43 every pair sums to at most one. At 44 a single private symbol
costs 20 in one rotation, exceeding 18. Thus $m\ge45$.

Finally sum $|U|+|V|\le d+27$ over the ten pivots and count the two
types of ordered pairs by the other two coordinates. This gives
$16m-400\le m+270$, contradicting $m\ge45$.
