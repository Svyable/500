# Atlas 483. A switch can be bypassed through order 11

This is a paper proof for the stronger routing question of [Svyable/500 PR 247](https://github.com/Svyable/500/pull/247). The extra argument below has not been
checked in Lean. Assume a Latin square of order n ≤ 11. A capped order is a column
permutation using at least n−2 distinct symbols of a Latin square. A Slide step shares
n−3 cells in different rows and columns carrying distinct symbols. Any set of n−2 such
independent cells completes to a capped order by pairing unused rows and columns
arbitrarily. A chain of independent sets of size n−2 sharing n−3 cells therefore gives
a Slide path.

Consider the exceptional swap in `first_switch`. The four old and new symbols on the
switched two-by-two subarray are distinct, and all are absent outside those rows in
the order. Call these symbols special. Keep one cell of every other symbol among the
unchanged rows, giving an independent common set M of size n−4. Outside M and the
switched rows and columns, two rows and two columns are free.

All symbols other than the four special ones will be called ordinary.

For any ordinary symbol at a free row and free column, replace its representative in M
by that cell. Both the old and new switched pairs remain available. Adding either
fixed pair to M before and after such a replacement gives a Slide step. If a special
symbol occurs at a free cell, add that cell to M and retain one compatible old
switched cell. Then retain a compatible new switched cell instead. Such cells exist
because each switched pair has two symbols. This bridges the two sides, and all prior
replacements can be unwound.

Suppose no bridge ever occurs. Hold one free row x fixed. Write yᵢ for the other free
row and cᵢ,cᵢ₊₁ for the free columns. Move the representative of sᵢ = L(yᵢ,cᵢ) to
(yᵢ,cᵢ). Its old cell is (yᵢ₊₁,cᵢ₊₂), giving the next free row and column. This
continues indefinitely. The three successive symbols sᵢ,sᵢ₊₁,sᵢ₊₂ are distinct.
Consecutive symbols differ by row uniqueness, and sᵢ and sᵢ₊₂ lie at distinct rows in
column cᵢ₊₂.

If at most five columns are exposed, at most three symbols can move. Each first use
exposes its distinct original representative column beyond the two initially free. The
symbols must therefore repeat with period three. The old cell at the next use of sᵢ is
(yᵢ,cᵢ), so yᵢ₊₄ = yᵢ and cᵢ₊₅ = cᵢ. Now s₂₀ = s₀, impossible for a three-cycle of
distinct symbols. Every row that can be free thus has at least six exposed columns.

Let t count the ordinary symbols moved anywhere in the component of M under these
replacements. The active rows are exactly the t original owner rows and the two
initially free rows. These are exactly the rows that can be free. Likewise there are
t+2 active columns. Each exposed cell carries a movable symbol. Consequently 6 ≤ t ≤
n−4. Put h = n−t−2. Each active row already uses at least six movable symbols within
the active columns. Each outside column contains all t movable symbols, with at most h
in outside rows. Counting the movable entries in active rows and outside columns
yields

    (t + 2)(t − 6) ≥ h(t − h).

For n ≤ 11 the only possibilities are (t,h) = (6,2), (6,3), (7,2). The inequality
fails in all three cases. This proves the bypass.

By `first_switch` and `Slide.lift`, through order eleven capped repair and Slide
reachability of a transversal are equivalent. The argument does not give existence of
a transversal, or a repair in every instance.
