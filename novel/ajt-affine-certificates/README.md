# Affine avoidance certificate transport

An independent, narrow Lean development in the existing Alon–Jaeger–Tarsi setting. It does **not** prove the nonvanishing theorem required for unrestricted F5.

* `top_coefficient`: for a list of factors of total degree at most one, adding arbitrary scalar offsets leaves every coefficient of degree equal to the list length invariant.
* `exists_avoid_of_coefficient`: an explicit nonzero unshifted coefficient strictly inside the grid's degree box supplies an actual common affine avoidance witness by Mathlib's combinatorial Nullstellensatz.
* `matrix_affine_of_certificate`, `matrix_full_grid_of_certificate`, `f5_pair_of_certificate`: native matrix consumers. The first uses grids excluding specified input coordinates; the second instead includes their linear factors in a full-grid certificate. Multiplicity is encoded by repeating factors, and **every required exclusion must occur**. One cannot drop factors from a coefficient certificate and still claim to avoid them.
* `bordered_iff_affine` and `border_det`: append one homogenizing coordinate with upper-right column equal to the affine offset and bottom row (0,1). The matrix determinant is unchanged; dividing a homogeneous nowhere-zero vector by its last coordinate gives an affine witness. Conversely lift an affine witness with last coordinate 1.
* `twoForms_balanced_zero`, `twoForms_unbalanced`, `twoForms_affine`: a nonzero coefficient elsewhere recovers affine existence even when the specified balanced monomial vanishes, over F5. The two forms are x+y and x−y; all 25 output offsets are allowed.

## Provenance and limits

Mathlib's `combinatorial_nullstellensatz_exists_eval_ne_zero` supplies Alon's classical interpolation theorem (1999). The top-degree offset transport is the elementary coefficient-to-witness seam in the recent affine AJT program, motivated by Guoqing Wang and Wenkai Yang ([Hexagon 2612.08926v1](https://hexagonmath.org/2612.08926v1)) and Peiwei Wu and Qian Peng ([Hexagon 2612.08500v1](https://hexagonmath.org/2612.08500v1)). The latter's MIT source [pinned public repository](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/tree/a98a3f6b5546de9f87ea403a21ec6ecc72299377) includes F7 results and restricted F5 criteria, with original verification scope at 3fdc5c94. No donor code copied or imported. We do not certify either paper's full nonvanishing assertions or claim mathematical priority.

The F5 predicate is the native finite-matrix shape in [Formal Conjectures PR #11252](https://github.com/google-deepmind/formal-conjectures/pull/11252). A certificate is a polynomial coefficient condition, not an assumed witness. This module does not assert the existence of such a certificate for every invertible matrix.

Independent finite controls: `check.py` enumerates all 480 invertible 2×2 matrices over F5 with all 25 output shifts (12,000 cases). Homogeneous border witness counts are exactly four times affine witness counts. A separate three-row arithmetic control excludes fixed uniform-square multiplicity as a universal certificate: the off-diagonal-ones matrix has determinant 2, coefficient of xyz in the row product 2, but coefficient of x²y²z² in its square 10=0 in F5. This is a falsifier of a fixed coefficient search, not AJT or the flexible coefficient hypothesis. The three-row coefficient control is computational, not a separate Lean theorem.

Lean v4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, warning-fatal build and independent fresh kernel replay workflow. Exact verification is the hosted run for the source pin, not this README.
