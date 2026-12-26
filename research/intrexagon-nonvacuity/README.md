# Intrexagon audit: non-vacuity certificate

**Label: THEOREM (ours, small), on top of an independently replayed external result.**

Source audited: Aiden, Aiden, Cantarella, Gkountaroulis, Nir, Sumners, *The intrexagon theorem*,
Palomar entry PALOMAR-2026-12-25-000013
(https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000013&version=1),
source https://github.com/FloatingRobotHead/Intrexagon at
`51877d3475e09e9a5f80da5d89a5f2f1e36c2cb2` (Lean 4.36.0, Mathlib `fc4f59e`, Apache-2.0).
Later commits up to `9e858f2` change only docstrings and docs.

## Independent replay of the source (2026-12-25)

- Clean clone, `lake exe cache get`, `lake build`: 9526 jobs, exit 0. `sorry` appears only in
  `Challenge.lean` (the 17 statement stubs).
- `#print axioms` on all 17 compared theorems and `Tame.universal_intrexagon`:
  `[propext, Classical.choice, Quot.sound]`.
- Own statement match: every `PalomarIntrexagon.*` constant (69) has identical type and
  definition-body hash in `Challenge` and `Solution`.
- Second kernel: `leanexport Solution -- <17 names>` (export sha256
  `fbb175b6a1dee23684899bda801f046299fe831a84c0955b69f41c129b16b62e`), `nanoda_bin` 0.4.17
  with only the three standard axioms permitted: 72,820 declarations, no type errors.

## What this folder adds

`IntrexagonNonvacuity.lean`, stated in the Challenge's own definitions:

- `trefoilKnot`: the standard `(2,3)` torus trefoil, parametrized by `[0,1)`, as a `Knot`
  (periodic, continuous, injective on `[0,1)`; injectivity proved here).
- `range_trefoilKnot`: its image is `torusTrefoil false`.
- `trefoilKnot_nontrivial`, `torusTrefoil_not_unknot`: not an unknot, for either chirality.
- `nontrivial_knot_exists`: the hypothesis `¬ IsUnknot (range K.curve)` of the headline theorem and
  of all sixteen corollaries is satisfiable. This establishes non-vacuity of the common
  nontrivial-knot premise, not simultaneous realizability of every corollary's additional hypotheses.
- `trefoilKnot_hexagon`: the headline theorem applied to this concrete knot.

The knot distinction itself is the source's `Tame.Direct.obstruction` (a covering-space
argument: the trefoil complement has a nonabelian three-sheeted cover, the round-circle
complement does not). This folder only packages it as a non-vacuity check.

Axioms: `[propext, Classical.choice, Quot.sound]` for all three printed theorems. Zero `sorry`.

Replay:

```
cd research/intrexagon-nonvacuity
lake exe cache get && lake build
```

No upstream PR, Palomar submission or external message was made.
