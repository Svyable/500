# Low-weight budget of an [[18,4,6]] stabilizer code

**Verdict: THEOREM** (a first constraint toward settling whether an
[[18,4,6]] code exists; not a nonexistence proof).

Declaration `Quantum18_4_6.low_weight_budget` in
[LowWeightBudget.lean](LowWeightBudget.lean):

```lean
theorem low_weight_budget (C : StabilizerCode 18 4)
    (hdist : ∀ g, IsNontrivialLogicalOperator g C.toStabilizerGroup →
      6 ≤ NQubitPauliGroupElement.weight g) :
    enumA C.toStabilizerGroup 1 = 0 ∧ enumA C.toStabilizerGroup 3 = 0 ∧
      enumA C.toStabilizerGroup 2 ≤ 2 ∧ enumA C.toStabilizerGroup 4 ≤ 3 ∧
      enumA C.toStabilizerGroup 5 ≤ 1
```

In words: a binary `[[18,4]]` stabilizer code (QECLean's `StabilizerCode`)
whose nontrivial logicals all have weight at least 6 has no stabilizer of
weight 1 or 3, at most two of weight 2, at most three of weight 4 and at most
one of weight 5. `enumA S j` is the Shor–Laflamme `A_j`.

## Credit

- Shor–Laflamme quantum MacWilliams identity and Rains' shadow positivity,
  as proved for QECLean codes in qwe-lean (`QWE.macWilliams`,
  `QWE.shadow_nonneg`, `QWE.sum_enumA`, `QWE.enumA_eq_enumB_iff`),
  https://github.com/heywoodgeblomi/qwe-lean at
  `cbfd7adc971138dd371461bb413bc9634b15410e`.
- QECLean, https://github.com/QECLean/QECLean at
  `47876ae4e0e204e850ae30993d12a3c22c6e4511`.
- The bounds are what the standard enumerator linear program gives (real
  optima 0.290, 2.25, 0.610, 3.02, 1.89 for A₁ … A₅); the only rows used are
  MacWilliams rows 1–5, shadow rows 1–5, the total 2¹⁴ and A₀ = 1.

## Replay

```bash
./check.sh   # lake update, Mathlib cache, qwe-lean deps, warning-fatal compile, axiom audit, leanchecker
```

Lean `v4.36.0-rc2`, Mathlib `527b85ab` (through qwe-lean's manifest).
Axioms: `propext, Classical.choice, Quot.sound`. Zero `sorry`, no
`native_decide`.

## What remains for [[18,4,6]]

The enumerator LP alone does not exclude the code: impure profiles survive,
and pure profiles allow A₈ = 0, so the weight-8 step used for [[17,3,6]] does
not apply. A new lever is needed (split enumerators, local types, or a
construction).
