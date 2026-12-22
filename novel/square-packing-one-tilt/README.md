# One tilted square: an exact angle-dependent packing formula

For an integer `k ≥ 2`, pack `k²` axis-parallel unit squares and one unit square
at prescribed angle `0 ≤ θ ≤ π/2` in a square of side L. Boundary contact
is allowed. Then the minimum is exactly

```
L = k + 1/(cos θ + sin θ).
```

In particular, if only the extra square can rotate, the minimum is
`k + 1/√2`, attained at 45°. This is not a claim about allowing all
`k² + 1` squares to rotate, nor about the sum of unequal side lengths.
It is a restricted result related to [ProofAtlas's square-packing
problem](https://www.proofatlas.ai/collaboration/packing-11-unit-squares/).
The five-square free-orientation optimum is already classical; see Erich
Friedman's [survey](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS7).
Priority for the general fixed-angle statement is not asserted.

## Lower bound: move the probes, not the packing

Set `g=L-k`. Suppose `g<1/(cos θ+sin θ)≤1`. For any phases
`g<u,v<1`, the grid of points `(i+u,j+v)`, `0≤i,j<k`, puts
exactly one probe in each aligned unit square when its intervals are
taken half-open. Indeed each interval of length one contains exactly one
point of the corresponding phase and containment rules out all indices
outside the grid. The interiors are disjoint, so the k² squares use all
k² probes.

Let `h=1/(2(cos θ+sin θ))`. The open intervals
`(i+g-h,i+1+h)` overlap between neighbors because `g<2h` and cover
`(g-h,k+h)`. The tilted square's center coordinates both lie in
`[1/2,L-1/2]⊂(g-h,k+h)`: the square contains the disk of radius 1/2
around its center. Thus one can choose the two phases independently
so a probe lies within h of both center coordinates. That entire open
axis-parallel box is in the interior of the tilted square, by its two
rotated coordinate inequalities. The probe belongs to some aligned
square, and an arbitrarily small perturbation into its interior gives
an overlap. Contradiction.

## Attainment: put the whole slack in one crossing

Take `g=1/(cos θ+sin θ)`. Start with the ordinary k×k grid:
shift every column except the first to the right by g, and every row
except the first up by g. Put the tilted center at
`(1+g/2,1+g/2)`. Any point of an aligned square has both centered
coordinate magnitudes at least g/2. According to its quadrant one
rotated coordinate has magnitude at least
`(cos θ+sin θ)g/2=1/2`. Consequently interiors do not intersect.
The tilted extents in either axis are at most 1, so it fits for `k≥2`.

`OneTilt.optimum` gives the exact fixed-angle optimum and
`OneTilt.optimum_free` eliminates the angle. We use a nonnegative
unit pair `(c,s)` instead of trigonometric functions in the interface:
the two defining linear forms are those of an orthogonal rotation.
