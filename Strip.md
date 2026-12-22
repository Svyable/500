# The first extra column costs one incidence

Let F(m,n,4) be the maximum number of distinct words in an m by n by 4
box such that any three words have three distinct entries in some
coordinate. For m,n ≥ 2 and 2n > 3m we prove

    2 F(m,n,4) < 3m + 2n.

For every k ≥ 1 the exact answer is

    F(4k,6k,4) = 12k
    F(4k,6k+t,4) = 12k + t − 1   for every t ≥ 1.

In particular the first extra column adds nothing. Each subsequent
column adds exactly one. Transposition gives the same result for tall
boxes. The boundary is [exact_four](Four.lean). The strict upper bound
is [long_side](Rectangular.lean) and [exact_wide](Strip.lean) supplies
both directions above the boundary.

## Why the inequality is strict

View words as colored edges. Two edges in one cell already imply at
most m+n words by the earlier doubled_cell lemma. Otherwise retain
all edges shared at both ends. If a private column exists, also retain
one edge there. Every discarded edge has its own unused row or column.

At each retained edge the two incident retained degrees sum to at most
five. Indeed the incident union has distinct colors. Equal colors on
disjoint edges contradict separation with the pivot. For edges sharing
an endpoint, at least one belongs to the original core, so a witness
through its other endpoint gives the contradiction.

Each retained edge needs ten units. A row of retained degree d pays
max(11−2d,0) to each such edge. A column pays max(9−2d,0). This covers
the bill and costs at most 15 per row and 10 per column. The retained
private column spends only seven. Each discarded edge can take ten
from its own unused symbol. Hence 10F < 15m+10n.

If no column is private, lower the column price to max(8−2d,0).
Now each edge needs nine units, each column spends at most eight
and discarded edges charge only rows. Thus 9F ≤ 15m+8n, which is
strictly stronger than the desired non-strict bound when 2n > 3m.

## Construction

Start with k disjoint tetrahedra, using vertex-edge incidences colored by
the opposite vertex as in [Four.md](Four.md). Remove the incidence of
vertex 0 with edge 01 in the first copy. In each new column put one
word in that row with color 1. Two new words separate from any third
by columns. With one new word the only dangerous old pair shares a
column and touches that row. It must be the two incidences of 02 or
03, whose colors avoid 1 and differ. Changing the new ink to 2 fails
on the two incidences of 02.

This extends the four-ink research branch. It concerns mixed three-block
perfect hashing. Unrestricted asymptotic trifference (Atlas 378) remains
open. No priority claim.
