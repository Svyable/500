# Sharp Euclidean endpoint rounding

Classical theorem of Budish and Reny, *An Improved Bound for the Shapley–Folkman Theorem*, Journal of Mathematical Economics (2020), [DOI 10.1016/j.jmateco.2020.04.003](https://doi.org/10.1016/j.jmateco.2020.04.003). The finite tagged Carathéodory support certificate is extracted from Kristofer Gaudel's Mathlib #42669 formalization (original copyright and source pin retained in the donor module and parent README).

The deterministic proof retains the total support surplus ≤ d. Finite weighted variance is at most (m−1)D²/4 for a stage with m support points and pairwise diameter ≤ D. For any current accumulated error, averaging yields a concrete next original point whose squared error increases by at most that variance. Induction over all stages and the support surplus bound then gives squared endpoint error ≤ dD²/4, hence Euclidean error ≤ D√d/2. No random independence assumptions are needed because the averaging choice is deterministic.

The independent orthogonal choices {0,e_i} in real Euclidean d-space have diameter one. The midpoint belongs to the hull sum, and every original endpoint has squared error exactly d/4. This provides the sharpness witness.

No mathematical priority or new upstream Mathlib submission claimed.
