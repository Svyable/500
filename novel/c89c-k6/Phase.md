# A square determines the cost of a phase change

Keep the hard edges of the [K₆ construction](README.md) fixed. In each
of the eight w layers choose an arbitrary bit on each of the 32 undirected
cube edges in v. This gives 256 independent bits. The bit chooses which
split parity gets the red probability pᵢ in direction i. The other gets 1.
The four probabilities are common across layers. Phases may depend on w
and both v endpoints, but not on u. The original phases are the reference.

Call a square defective if the XOR of its four phase bits is zero.
For D equal to the monochromatic density times 2⁵⁵, the exact formula is

    D = cost(p₀,p₁,p₂,p₃) + 9031680 ∑ (1−pᵢ)²(1−pⱼ)²,

where the sum runs over defective squares once each, with directions i,j.
The first term is the [reference polynomial](Directions.md).
Thus at fixed mean below 1 the minimum requires equal probabilities
and the original phases up to swapping split labels at individual
(w,v) vertices. At mean 1 every phase is irrelevant.

## Why no other cycle contributes

In the basis (1,3,6,14), Q is one exactly at weights 1 and 2.
Within a w layer, a potentially red tuple has distinct v labels with
all distances at most two. The soft edges join neighbors in the cube.
Any simple path of length three must close a square, since three different
directions would leave its endpoints at distance three. A square admits
no fifth label within distance two of all four corners. This leaves
forests and isolated squares. On a forest every phase change can be
absorbed by flipping the split bits along the tree.

For blue, distance two is forbidden. Every component containing a soft
edge therefore has just two distinct labels, possibly with repetitions.
The phase is the same on all edges of this component, so flipping all
copies of one label absorbs any change. This uses independence from u.

## Counting extensions of one fixed square

Fix the four (w,v) corners. The other two samples must have w different
from the square's layer. Translate that layer to zero. If their w labels
are distinct, there are 42 ordered choices. The nine cross-layer equations
in the u labels are independent. At each corner the two nonzero differences
are independent over the binary field, leaving only the last edge.

For seven equal nonzero choices the eight cross equations have rank five.
The XOR between the two right sides at a corner must be constant across
corners. This condition suffices by choosing the four corner projections
and the two outer projections. Of 256 ordered outer v pairs, exactly 16
pass this test and allow red. Indeed, in coordinates where the square
uses directions 1 and 2, the difference must be one of 0000, 0011,
1110, 1101 by the two polar equations for Q. Only 0011 permits red,
and it is hard. Thus the extension probability is

    42/64 · 2⁻⁹ + 7/64 · 1/16 · 2⁻⁵ = 49/32768.

The reference phase is odd on every square. Each of the eight edge
patterns of the prescribed parity has probability 1/8. The difference
of the even and odd sums of red products is (1−pᵢ)²(1−pⱼ)².
There is at most one square in six samples. Hence the coefficient is

    2⁵⁵ · choose(6,4) · 4! · 128⁻⁴ · (49/32768) / 8 = 9031680.

## Verification boundary

[faces.py](faces.py) checks the basis, every square, extension ranks,
outer label counts, split parity and coefficient independently of the
[reference recount](directions.cpp). The reduction from graphon samples
to the displayed formula is a written proof with these external checks.

[Phase.lean](Phase.lean) proves in any finite dimension that agreement
of square parities is equivalent to vertex switches. [Loss.lean](Loss.lean)
counts both orders of each face at half the coefficient. It proves
optimality for the adjusted polynomial on the closed probability cube
and the equality criterion when every probability is below 1. The
fixed-mean statement above also covers mixed boundary points by the
strict direction inequality in [Directions.lean](Directions.lean).

Run bash replay.sh in this directory with the pinned Mathlib environment
on LEAN_PATH. The checker rejects a changed histogram entry. This rules
out a family of improvements and gives no new global Ramsey bound.
