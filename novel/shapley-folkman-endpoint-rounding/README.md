# Shapley–Folkman endpoint rounding

Donor: Kristofer Gaudel, [Mathlib PR #42669](https://github.com/leanprover-community/mathlib4/pull/42669), frozen at [6cd88cbb7d6b450804555798977f528f2424ee25](https://github.com/kris-gaudel/mathlib4/blob/6cd88cbb7d6b450804555798977f528f2424ee25/Mathlib/Analysis/Convex/ShapleyFolkman.lean). Initial donor Git blob: `9d7607271db7d89b9da567fc706864c54ea4eb5c`. Apache-2.0; original copyright retained. The donor is open upstream, not an accepted Mathlib dependency. The downstream consumer is a separate file.

The scoped consumer derives an upper bound on endpoint rounding error from the number of exceptional stage choices. Uniform diameter gives `dimension * D`, not the sharper Euclidean `D * sqrt(d) / 2`. The coordinate midpoint example proves sharpness of the exceptional-stage count, not of the diameter error estimate.

Classical mathematical results; no first-proof or priority claim. See R. Starr (1969) and R. Schneider as credited by Gaudel; the sharper Euclidean bound is Budish–Reny (2020), DOI 10.1016/j.jmateco.2020.04.003, outside this scope.

Lean 4.37.1 compatibility patch: replace deprecated `Finset.nonempty_iff_ne_empty` by `← Finset.ne_empty_iff_nonempty` at the nonempty-fiber proof. No statement or mathematical change.
