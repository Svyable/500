# Joint variation of all 256 probabilities and all 16384 phase bits

Keep the [hard edges and binary split](README.md). For each undirected
cube edge e in each w layer independently choose a low red probability
pₑ in [0,1]. Keep the high red probability one. Allow any of the
[u-dependent phase tables](UPhase.md) simultaneously. The probabilities
themselves are independent of u. Write D for the resulting monochromatic
K₆ density multiplied by 2⁵⁵, P for the original scalar count polynomial,
m for the mean of the 256 probabilities and V for the mean of (pₑ−q)².

For **every** q in [0.43,0.44] we obtain

    D ≥ P(q) + P′(q)(m−q) + 200000000 V.

In particular take the stationary point bracketed in verify.py. Since
P is strictly convex (already its quadratic terms suffice), a nonconstant
choice is strictly worse than the continuous scalar optimum. Equality
requires constant probabilities. We make no uniqueness claim on signs.
This result gives no numerical gain over scalar optimization.

This is a computer-assisted argument. [EdgeMeans.lean](EdgeMeans.lean)
proves scalar estimates and a conditional aggregate inequality. The
enumeration, symmetry reductions and assembly below are external to Lean.
The independent [upper bound](Refined.md) does have an end-to-end Lean proof.

## Reference signs

In each contributing product subtract its constant and linear parts at
uniform q (blue uses s=1−q). All incidences of each kind are uniform over
edges by symmetry, so the total subtracted is P(q)+P′(q)(m−q).
Here we work with the full sample space, using the reduced histogram
only for invariant class sizes.

Indeed the cube coordinates in the F basis can be permuted since Q
detects weights one and two. Translations and these permutations preserve
odd parity on every square. The phase difference is therefore a vertex
switch, obtained by integrating from a base vertex since swaps of adjacent
steps and deletion of repeated steps generate all path relations.
Absorb it into the split bits separately in each layer. Affine changes
of w act transitively on ordered distinct layers, by the dual change of u.

We can even translate v independently at any two distinct layers.
Use v ↦ v+Lw+b and u ↦ u+T(v)+Aw. Choose T(v)·z equal to
Q(v+Lz)+Q(v)+Q(Lz), bilinear by the formula for Q, and
(Az)·z=Q(Lz), possible by assigning the linear terms to the diagonal
and cross terms to the upper triangle. This preserves the hard colors
and again only switches split bits on the soft edges.

[directions.cpp](directions.cpp) counts contributing assignments by the
sorted nonzero numbers of fractional factors per layer. Negative blue
keys indicate several different edges in the same layer. The counter
also checks that across layers all factors have the same direction and
use only one edge per participating layer.

| Key | Red | Blue |
|---|---:|---:|
| 2 | 60445163520 | 41964011520 |
| 3 | 11560550400 | 1604321280 |
| 4 | 165150720 | 1246494720 |
| −2 | 0 | 2312110080 |
| −3 | 0 | 660602880 |
| −4 | 0 | 78643200 |
| −5 | 0 | 23592960 |
| 11 | 13377208320 | 13872660480 |
| 12 | 0 | 1981808640 |
| 13 | 0 | 55050240 |
| 14 | 0 | 41287680 |
| 22 | 0 | 82575360 |
| 111 | 165150720 | 165150720 |

Constants and linear terms have zero remainder. Other keys are pure
blue powers with nonnegative remainder by convexity (powers).
The following bounds are per assignment on average, in units of V.

* Pure blue degrees 2,3,4 gain at least 1, 1.12, 0.94 respectively.
  Divide out (x−s)² to get 1, x+2s, x²+2sx+3s² with s ≥ 0.56.
* Red 2 is a wedge by enumeration. Average over the four edges at
  its center. The average product of distinct deviations is at least
  −1/3 times their mean square by squaring their sum. For 11 the
  corresponding lower bound is −1/7. Conditional on direction and
  layers the origins are independent by the shear above. Apply the
  same argument to eight layer means and use Jensen. For −2 use −1.
* For red 3 and both 111 use triple, costing at most 17/8 times
  the corresponding base probability. For −3 and 12 use repeated,
  costing 2s and 2s/7. In a blue layer distinct soft edges use
  disjoint pairs of labels since distance two is red. There are at
  most two such pairs since labels far from both endpoints of one
  edge form its antipodal edge.
* All fourth degrees left cost at most 2 by quartic (even 8/5
  suffices). Both remaining fifth degrees are of type xy⁴ since
  a 2+3 factor split on disjoint pairs needs at least seven vertices.
  Multiply the tangent inequality for y⁴ by x ≥ 0. The remainder
  is at least 4s³(x−s)(y−s), costing at most 4.

Thus margin leaves (200000000+435·4096·2880)V before flips.

## Paying for phase changes

Use the same [extension and union bound](UPhase.md). A red square now
has weight the product X of its four blue factors xᵢ=1−pᵢ, by expanding
the two parity sums. A blue rectangle on edge i has weight xᵢ⁴.
The same extension bounds apply since discarded factors are at most one.
By red_cap and blue_cap the saving per face is at most

    (45/12) Σᵢ Hᵢ (52xᵢ⁴ − 63X).

Here 0 ≤ Hᵢ ≤ 4096 by range_rect in USaving and rect_bound (sum of
64 minus a squared inner product over row pairs). Keep only positive
brackets. Put δᵢ=xᵢ−s and W=Σδᵢ². For any nonempty subset of size k
with indicators Iᵢ, fourth_upper and quartic bound its bracket sum by

    −11ks⁴ + s³ Σᵢ (208Iᵢ−63k)δᵢ + (162+126k/5) W.

Indeed the upper quadratic terms sum over the subset and are bounded
by 162W. The coefficient vector has squared norm 43264k−10332k².
By face_linear the display is at most 435W. The empty sum also satisfies
this bound. Each of the 256 edges occurs on three faces, so total
savings are bounded by (45/12)·4096·435·3·256V. Now apply combine.
