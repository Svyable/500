# Every rectangle is a minimal obstruction

Let I and J be nonempty finite sets. Work in the additive group

    (Z/3)^I × (Z/3)^J × (Z/2)^2.

For each cell (i,j) use the graph tile (x,y,[xᵢ≠0],[yⱼ≠0]).
The tiles are distinct. A subfamily admits a common complement with
trivial translation stabilizer **if and only if it omits a cell**.

Thus rectangles of arbitrary dimensions give minimal failures. In
particular a 2 by r rectangle has 2r tiles of size 3^(r+2), even though
only two primes divide the group order. Aperiodicity of the complement
is essential. The entire family has the periodic complement obtained
by fixing x=y=0 and taking all four binary tails.

## The two-line geometry behind the obstruction

For two complement points to be distinguishable at every target in one
cell, either their i-coordinates agree and their first bits differ,
or their j-coordinates agree and their second bits differ. Indeed,
when two ternary entries differ we can make their indicators differ
by targeting one entry, or agree by targeting the third entry. The
two choices of target coordinate are independent.

Quantify over every cell. Each pair agrees on the entire first block
with different first bits, or on the entire second block with different
second bits. All points must therefore agree on one block. If a pair
disagrees on the first block, every other point agrees on the second
block with at least one member of that pair.

Suppose the first block is constant. Target a complement point with
just its second bit flipped. Coverage fixes the first bit, so the pair
rule forces the second block to agree as well. The flipped point belongs
to the complement. This is a nonzero period. The other case is symmetric.

## Removing a cell

Omit (a,b). For each bit pair (u,v) put v at position a and u at
position b, with zeros elsewhere. The two bit equations for a cover
are u=f(v), v=g(u). At least one function is constant at every retained
cell, so there is exactly one solution. A period must be one of these
four points since zero belongs. Adding it to the point with both bits
set would produce a forbidden ternary 2 if either bit of the period
were nonzero.

## Formal scope

Rectangle.classification uses literal unique coverage in the complement
coordinate. Rectangle.cancel supplies uniqueness of the tile summand.
Forward translation closure is equivalent to being a period for a finite
group. The Lean proof also works for arbitrary nonempty index types.
Only the scalar ternary and binary identities are checked by decision.

This is a finite product group analogue of [Grid](../426-period-spectrum/Grid.lean).
The repeated prime factors here do not give a cyclic group.
There is no inference to the integer least-period Helly number or to T2.
See [the integer proof](Integer.md) for the cyclic construction using dilation.
Its graph criterion is formalized below the product theorem. The general
integer transport remains a written argument. The exact replay in replay.cpp
checks every constructed complement against every tile at sizes 390 and
3990. The diagonal controls concern only those complements.
No priority claim.
