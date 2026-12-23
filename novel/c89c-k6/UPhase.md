# Four-vertex flips cannot improve the K₆ sign split

Use the [reference construction](README.md). Keep every hard edge fixed.
Use four probabilities pᵢ in [0,1], one per soft direction. For every w
and undirected cube edge in v, choose an arbitrary 8 by 8 sign matrix
indexed by the u labels of the two endpoints. A minus sign reverses the
reference split parity. Reversing the edge transposes its matrix. These
are 8 × 32 × 64 = 16384 independent phase bits.

Let D be 2⁵⁵ times the monochromatic K₆ density, m the mean probability,
and C the [reference count polynomial](Directions.md). Then

    D ≥ C(m,m,m,m) + 1818624000 ∑_{i<j} (pᵢ−pⱼ)².

Consequently varying the phases cannot beat the best scalar choice.
The proof below uses an exact external count. Lean checks the inequalities
from the count model. The model's identification with graphon samples
is a written argument.

## What actually fails on four vertices

In one layer take two adjacent v labels, each with u labels 0 and 1.
The soft graph is a rectangle. The two within-side edges are hard blue.
The reference phase admits two blue split assignments. Reversing just
one corner pair leaves none, since the four required parities now XOR
to one. The [earlier argument](Phase.md) for phases independent of u
cannot account for this saving.

## Local accounting

Fix all labels except split bits. In a potentially blue tuple each
nontrivial soft component is complete bipartite between copies of two
adjacent v labels. Two distinct neighbors would be at forbidden distance
two. All soft edges must use the fractional branch. On a connected
component either two assignments work or none do. The reference always
admits two. Failure requires a rectangle with negative sign product.
Indeed, fix one row and column, then use each rectangle through that
corner to reconstruct the signs by vertex switches. The two u labels on
each side of a failing rectangle are distinct.

In a potentially red tuple the soft graph is a forest or contains one
cube square, as in [the square proof](Phase.md). A forest gives the
same contribution after any change, by switching along its trees.
On a square with directions i,j and negative change product, the extra
conditional red probability is tᵢ²tⱼ²/8 where tᵢ = 1−pᵢ. This follows
by subtracting the odd and even parity sums. No other soft edge can
accompany a compatible red square, as checked in the completion count.

For each fixed ordered anchor of four vertices, put S equal to the XOR
of their four u labels. The following weights are probabilities over
the remaining two labels, in units of 1/16384.

| Four fixed vertices | S = 0 | S ≠ 0 |
| --- | ---: | ---: |
| Red square completion | 0 | 28 |
| Blue rectangle completion, upper bound | 119 | 29 |

[extensions.cpp](extensions.cpp) checks all 512 normalized red anchors
and all 512 blue anchors including the 392 with distinct labels on both sides.
The table here concerns these 392. See [Freedom.md](Freedom.md) for repeated rows and columns. Translate the
first u,v,w to zero and permute cube coordinates. These operations
preserve the hard conditions, since Q is one on Hamming weights 1 and 2
in the F basis. For blue the count uses only the reference parity.
Once a compatible assignment on the rectangle is fixed, each additional
vertex touching it by soft edges has its bit determined. A soft edge
joining two otherwise free vertices halves the choices. Ignore factors
from additional fractional edges, each at most one. Thus the count
bounds completions even when the two extra vertices have repeated labels.
For red all compatible extensions use hard edges only. The denominator
for two additional labels including split bits is 2048², so the integer
counts are the displayed weights times 256.

## Comparing the two counts

On one square use f,g,h,l for the four matrices at xz,yz,xw,yw, where
x,y,z,w here denote the four u labels. Write T for the sum over all four
labels of 1 minus the product of the four matrix entries. A denotes its
restriction to S = 0. Write H(f) and J(f) for T and A with all four
matrices equal to f. These counts are twice the corresponding defect
counts. Define R = T−A and B(f) = 29 H(f) + 90 J(f).

Two inequalities from [UPhase.lean](UPhase.lean) control the comparison.

1. **Matching.** 4A ≤ T and 4J ≤ H. With x,y fixed the signs factor
   as a(z)b(w), and S = 0 singles out a permutation matching. For any
   such matching π, sum the squares of
   8(a(z)+b(πz))−∑a−∑b and use (∑a−∑b)² ≥ 0.
2. **Reflection.** ∑ H ≤ 4T over the four edges. First apply
   2ab ≤ a²+b² to the two row inner products at x,y. Interchange the
   summation order and apply the same inequality to the column inner
   products. This works for arbitrary real matrices.

In particular, B ≤ 52H and 16R ≥ 3∑H. At equal probabilities the red
weight 336R exceeds the blue bill ∑B by at least 11∑H.

To see the normalization, choose the four positions and their order.
A fixed square has 360 placements. Each blue rectangle is counted four
times by ordering its two u pairs, and each cube edge belongs to three
squares. Use a union bound on the blue failures. The probability of two
compatible assignments on the four bits is 1/8. Including the doubled
defect convention, the common coefficient is

    2⁵⁵ · 360 / (1024⁴ · 8 · 16384 · 2) = 45.

Thus the contribution to D minus the unmodified cost is bounded below
by the sum over faces of

    45 (28 R tᵢ²tⱼ² − ((B(f)+B(l))tᵢ⁴ + (B(g)+B(h))tⱼ⁴)/12).

This is the loss in [USaving.lean](USaving.lean). For unequal probabilities
use 52x² ≤ 63y² + 320(x−y)² and H ≤ 8192. Each face loses at most
39321600(pᵢ−pⱼ)². There are 32 faces per direction pair. The original
averaging proof gains 3076915200 times the sum of squared pair differences,
leaving the stated margin. The formal theorem UPhase.no_saving even
allows independent copies of the matrices on each face.

## Numerical comparison and scope

[Witness.lean](Witness.lean) uses the 50-digit lower endpoint from
verify.py as a rational probability. The original count polynomial gives

    2¹⁴ D / 2⁵⁵ < 0.740687762935215567873272722295767936873802593199.

It strictly beats both the 32-bit optimum and the exact 135935/313467
candidate listed on [Tao's C89c page](https://teorth.github.io/optimizationproblems/constants/89c.html).
The improvement comes solely from evaluating the existing scalar family.
There is no priority claim. All numerical comparisons are Lean proofs
about the supplied polynomial. The reference enumeration, the extension
counter, the graphon reduction and the limiting argument are external.
Run bash replay.sh in the pinned Mathlib environment to reproduce the checks.
