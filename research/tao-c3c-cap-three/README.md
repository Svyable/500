# Tao C3c: the exact marginal-cap-three slice

**Result (written reduction plus executable exact certificate; not Lean).**
For finite real sets A, B and G contained in A × B, assume that each of the
four projections x, y, x+y, x+2y on G has size at most 3.
Then the x−y projection has size at most 5, and the bound is attained.
This is a tiny exact slice, not an improvement to the best lower bound on
[Tao's C3c exponent](https://teorth.github.io/optimizationproblems/constants/3c.html).
Priority for this small slice is unaudited.

If there are six differences, restrict to six edges with distinct differences
and their x/y supports. Pad either coordinate support if needed to get three
distinct values and translate separately to make both minima zero. The grid
then has coordinate lists (0,x,x+y) and (0,u,u+v), where
z=(x,y,u,v) has strictly positive entries.

Each equality between two x+y or two x+2y projection values (here the
projection notation refers to grid coordinates, not gap variables) is an
integer linear form in z. A normal whose nonzero entries have all the same
sign cannot vanish. Up to sign and common factors, exactly 18 possible
normals remain. The normals of the equalities that actually hold on this
grid annihilate z, so choose a basis from those normals of size at most 3.
For either positive-slope projection, two edges have the same value exactly
when their difference normal is in the rational span of this basis: the
forward direction uses the choice of basis and the reverse uses
annihilation of z. For the x−y projection we only need the reverse direction:
if the checker finds a forced equality, there is an actual collision.

Run `node check.mjs`. The exact BigInt elimination covers 978 independent
basis charts and all 84 six-edge masks per chart. No mask survives.
Chart realizability need not be checked because enumerating unrealizable
charts only enlarges the search. The certificate is over real grids,
without requiring integral coordinate representatives or bounded gaps.

The five-edge witness is (0,1), (0,2), (1,1), (2,0), (2,1).
All four marginals have size three, and the differences are −1,−2,0,2,1.

## Remaining formalization

Prove the span/annihilation bridge in Lean; then replay the finite table
against an independently specified exact row-span checker. This branch
does not claim kernel replay, an axiom audit, or Palomar readiness.

## Next slice: a cap-four lower witness

The eight edges (0,2), (0,3), (1,2), (2,0), (2,1), (2,2), (4,0), (4,1)
give x-support {0,1,2,4}, y-support {0,1,2,3}, sum-support {2,3,4,5},
and x+2y-support {2,4,5,6}. Their differences are exactly the consecutive
integers −3 through 4. A bounded search through the 14,400 pairs of
four-element coordinate sets in [0,10] containing 0 found no larger
witness (the search enforces all four projection caps). This is not a
real-domain upper bound, a Lean declaration or an exponent improvement.
