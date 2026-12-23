# One-edge growth with a prescribed root

**Written theorem.** For every finite tree T and every vertex r, there is
an explicit L such that adjoining any number of leaves at least L at r
gives a tree reachable from the singleton. At every step attach the new
maximum to zero and optionally replace one edge by an edge of the same
length, retaining a tree. The construction never complements. The root
finishes at zero. Thus the original tree survives as an induced subtree.

This is a statement about the entire growth history. It leaves open
whether every tree has such a history with no extra leaves. See the
[finite search](../477-ranks) for the rule allowing complementation.

## Moving two children

Start with a star at zero. Call an unused leaf joined to zero a spoke.
Work in positive rational coordinates until the final scaling. Suppose a
parent has coordinate c. Put p = 2k+1, k ≥ 2, z = c/p, x = kz and
y = (k+1)z. Suppose z, 2z, …, y are all available spokes.

1. For j = 1,…,k replace (0,jz) by (z,(j+1)z). Immediately before move
   j the vertices z,…,jz in steps of z form a star centered at z attached
   to zero only through jz. The replacement attaches this component to
   the next spoke. This includes the initial singleton.
2. Replace (0,y) by (x,c), of length y. This moves the whole component
   to c. Replace (z,y) by (y,c), of length x. This moves just the leaf y.
3. For j = k−1,…,1 replace (z,(j+1)z) by (0,jz). The detached star on
   z,…,jz is reconnected to zero through jz at each move.

Exactly p moves put x and y at c and restore every other spoke. Each
move joins the two pieces of the cut and preserves the length.
For a single child replace (0,c/2) by (c/2,c) in one move.

## Choosing the coordinates without collisions

Number vertices with parents first, starting at zero. Partition the
children of each nonroot parent into pairs and at most one singleton.
Reserve successive primes starting at 5 for the pairs in processing
order. Give the children of the root distinct prime coordinates larger
than every reserved prime. Process nonroot parents in order.

For a pair, its fresh prime p divides neither numerator nor denominator
of any assigned positive coordinate in lowest terms. All previous
multipliers had numerators smaller than p and denominators with smaller
prime factors. The root's children used different larger primes. Thus
every jz for 1 ≤ j ≤ k+1 has denominator divisible by p in lowest terms
and is free. The two new coordinates are in different equivalence
classes modulo multiplication by integer powers of two, since
1 < (k+1)/k < 2. Neither class occurred earlier, by the same denominator
test. The initial positive coordinates also lie in distinct classes.
Each class therefore consists of a single chain of successive halvings.
A parent about to use its singleton is the last vertex of its chain,
so c/2 is available. Restored temporary spokes impose no constraints.

Multiply by the least common denominator of all final coordinates.
This also clears each temporary z since z = y−x. All temporary labels
are bounded by the maximum scaled coordinate M. Grow the star through
M, then append a fresh maximum before each of the B moves, where B is
the number of singleton moves plus the sum of the reserved primes.
These new leaves never participate. Every unused vertex remains adjacent to
zero. Hence L = M+B−|E(T)| suffices. Append further
maxima for any larger number. For the singleton take M=B=0.

## The first obstruction for prescribed labels

With labels 0,…,m, the last maximum or its complement must have degree
at most two. At m=5 take (0,5), (0,1), (0,4), (5,2), (5,3). Both
extremes have degree three and the lengths are exactly 5,1,4,3,2.
The underlying double star is easy to grow with different labels.
Grow three spokes at zero, complement so the last leaf becomes zero,
then append two maxima.

Here is why every smaller graceful labeling is reachable when complements
are allowed. An extreme leaf peels immediately. Otherwise the extremes
are adjacent and their degrees sum to at most m+1. For m ≤ 4 at least
one has degree two. Orient that one as m. If its other edge has length
d dividing m, remove m. The two remaining components separate 0 from
m−d, so some consecutive pair in 0,d,…,m−d crosses the cut. Insert
that edge as the predecessor's edge of length d. For m=3 both degrees
must be two, so choose the end using length one. For m=4 the only
problem is d=3. If both degrees are two choose the other end. If zero
has degree three its other lengths are 1 and 2, so (0,1), (1,4) and
(0,4) form a forbidden triangle. This proves minimality by induction.

More generally set m=4h+1. Divide the 2h complementary pairs
{i,m−i} of internal ranks evenly between the extremes. Join both
members of each pair to its assigned extreme and join the extremes.
This is graceful since either choice gives the same two lengths.
Any last step needs at least 2h changed old lengths, since the new
maximum began with degree one. The shape still grows with zero exchanges
by the same star and complement construction.

## Replay

Run `python3 novel/477-growth/growth.py` without optimization. It checks
all 46,234 parent arrays through nine vertices, including every rooted
shape, and rejects a missing move. The checker contracts unchanged
spokes before checking for cycles and compares the final edge set
with the requested core and extra leaves. This is a finite test of the
construction, separate from the written proof and from the Lean theorem
on unbounded rank changes.
