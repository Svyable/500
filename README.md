# Exact square packing with one square of a different size and angle

For k ≥ 2, let k² axis-parallel unit squares and one square of side b have
disjoint interiors inside a square of side L. Boundary contact is allowed.

* With one prescribed angle θ in [0,π/2], write c=cos θ, s=sin θ. If
  0 < b ≤ c+s, the exact minimum side is k+b/(c+s).
* With the angle free and 0 < b ≤ √2, the exact minimum is k+b/√2, attained
  by a 45° placement.
* At every positive b, the lower bound k+min(1,b/(c+s)) holds at the
  prescribed angle. No exact formula is claimed beyond the given range.

These are stronger than the [unit-extra-square result](https://github.com/Svyable/500/tree/afae665fca5c633a195ebf190eb8d517c8380a12/novel/square-packing-one-tilt).
They concern a restricted orientation model, not the unrestricted problem
of [packing eleven squares](https://www.proofatlas.ai/collaboration/packing-11-unit-squares/)
or the unequal-size side-sum conjecture. Priority is unconfirmed.

## Proof

Put g=L-k. When g<1, every phase u,v in (g,1) gives a k×k probe grid.
Each half-open aligned square contains a probe and no two squares share a
probe. Consequently all probes are used. The tilted square contains an open
axis-parallel box of half-width h=b/(2(c+s)); its center in both coordinates
lies between b/2 and L-b/2. If g<2h then the intervals (i+g-h,i+1+h)
overlap and cover both center coordinates. Choose each probe phase to put
a probe strictly inside the tilted square; a small positive movement in both
coordinates takes it into its aligned square's interior too. This proves
the truncated bound, even at angles where b/(c+s)>1.

For attainment place the aligned squares in a grid with one vertical and one
horizontal gap of width g=b/(c+s), and center the extra square at their
intersection. At every point of an aligned square, the two centered
coordinates have absolute values at least g/2. The appropriate rotated
coordinate then has magnitude at least (c+s)g/2=b/2. The half-extent of the
tilted square is b(c+s)/2≤(c+s)²/2≤1, so it fits. At 45°, c+s=√2;
the truncated lower bound for every angle is at least k+b/√2 in the
stated range. In Lean a nonnegative unit pair (c,s) encodes the rotation;
the positive parameter r with 2r²=1 encodes 1/√2.

This is a standalone release snapshot. Do not merge this branch into main.
