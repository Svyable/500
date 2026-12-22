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

## Counting common columns

The newer theorem `Cycles.cycle_bound` in [Global.lean](Global.lean)
applies to every faithful separating family of triples on three q-letter
alphabets. The two finite specializations give **49 at q = 10** and
**323 at q = 27**, down from 52 and 378 by the earlier bounds above.
These are upper bounds. No construction attaining them is asserted.

Delete all words with a private symbol in any coordinate, once. On the
survivors, any two coordinates determine the word. Draw the survivors
as cells with row, column and color. Fix two distinct rows sharing t
columns. Pick a common column and let d be the first row degree and e
the column degree. Then

    d + e + t ≤ q + 2.

In fact the first row, the chosen column, and the t cells in the
second row above the shared columns have distinct colors on their union.
For a cell of the second row and one of the first, the crossing cell
in the first row forces distinct colors by separation. For the chosen
column use the crossing cell in the second row. The two overlaps cost
one cell each. This is the lemma called rectangle.

For integer k ≥ 0, charge the ordered row pair max(0,d+e+2k−q−1)
per common column. Its bill is at most t max(0,2k+1−t) ≤ k(k+1).
Reverse rows and columns and add. A cell with z=d+e is now charged
(z−2) max(0,z+2k−q−1). This is at least Mz−H, where

    M = 2u + 2k − q − 3,    H = u² + 4k − 2q − 2.

The difference before truncation is (z−u)². Sum over all three choices
of the color coordinate. Each symbol of degree d can pay ud−d² ≤ P
when 4P ≥ u². Each deleted word reserves a different unused symbol.
With T = 2uM−H, the condition 3T ≤ 2PM pays for those deletions.
For nonnegative integer parameters satisfying these conditions the result is

    T |S| ≤ 2(qPM + q(q−1)k(k+1)).

For q = 10 take (k,u) = (2,10), yielding 134 |S| ≤ 6580.
For q = 27 take (5,24). For positive q divisible by 12 take
(k,u) = (q/6,5q/6) to get 70 |S| ≤ 29q² + 70q.
Padding up by at most eleven symbols gives `Cycles.all_sizes`.

This is an explicit finite estimate. Shangguan and Ge already give
[an asymptotically stronger little-o bound](https://arxiv.org/abs/1601.04807)
for three-coordinate perfect hashing. No priority claim is made.
The unrestricted ternary trifference rate remains open.
