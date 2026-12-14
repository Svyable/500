# A quadratic veto guarantee from three rows

Let n = p+1 for a prime p ≥ 5. Work over any field of characteristic p.
Write X = BA⁻¹ for the normalized second basis and Y = X⁻¹. Pick three
ordered labels. For each slot j let P(j) be the 3 by 3 matrix with entries
X(x,j)Y(j,y) restricted to these labels. One simultaneous diagonal
conjugation of the whole collection is allowed.

Suppose t ≥ 3 slots have P(j) = d J, with J all ones and d different from
zero and one. Suppose one further slot has P(c) = d vvᵀ, v = (1,−1,1).
Then at least **t(t−1)** second permutations have winning online
continuations. The opponent may ban any smaller number. See
[SignBreak.lean](SignBreak.lean). The hypotheses involve no Latin counts
and no restrictions on the other labels beyond invertibility.

## A family realizing the hypotheses (written construction)

For n ≥ 8 take t = n−4. Prescribe the first three rows U of X as t
copies of the all-ones column, then v, then the three unit columns.
Prescribe the first three columns V of Y with corresponding rows d times
the transposes of the repeated columns and v, followed by the three rows
of I−tdJ−dvvᵀ. Then UV = I. Complete U to X by adjoining a basis of
the left kernel of V. Multiplication by V shows the resulting rows are
independent and X⁻¹ has first three columns V. The remaining basis can
be arbitrary. For this construction the guarantee is (p−3)(p−4).
The construction is illustrative and does not assert optimality.

## Proof map

* [PatchWeights.lean](PatchWeights.lean) derives the normalized table
  from the signed Latin masses. With the swap mass divided by M equal
  to 2−4d and the outside mass divided by M equal to o, the other four
  weights are 2o−d, 2d−1, 6o−7d+1 and 12o−18d+3. Summing the third image
  removes both occupied letters. For a swap only n−3 = −2 outside
  choices in the field survive.
* [PatchBridge.lean](PatchBridge.lean) groups the three determinant rows
  independently by output slot. Repeated outputs contribute zero.
  The outside row is the corresponding identity row minus the three
  selected rows. The normalizing factors cancel in every determinant.
  Absence of a prescribed triple forces the local polynomial to vanish.
* [PatchCount.lean](PatchCount.lean) transports the outside mass between
  triples. A nonzero test forces every ordered pair from the repeated
  class in a single assignment fiber. Summing disjoint fibers gives
  a cubic count when the distinguished slot is also a repeated slot.
* If fewer than t(t−1) scores exist, some ordered pair of repeated
  slots is absent for the first two labels. Both two-row minors vanish,
  forcing the swap mass relation. The cubic count forces the base
  equation (1+3d)o = 6d². The flipped test also vanishes by the pair
  count. The polynomial identity patch_sign now implies d = 1.

The general quadratic proof still requires control of arbitrary sign
classes and exceptional cells. This is one local case of [Uniform.md](Uniform.md).
No claim of historical priority.
