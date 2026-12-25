# Weight budget of a pure [[17,3,6]] stabilizer code

**Verdict: THEOREM** (one stage of the no-[[17,3,6]] proof, in Lean).

Declaration `Quantum17_3_6.weight_budget` in [WeightBudget.lean](WeightBudget.lean):

```lean
theorem weight_budget (C : StabilizerCode 17 3)
    (hdist : ∀ g, IsNontrivialLogicalOperator g C.toStabilizerGroup →
      6 ≤ NQubitPauliGroupElement.weight g)
    (hpure : ∀ j, 1 ≤ j → j ≤ 5 → enumA C.toStabilizerGroup j = 0) :
    enumA C.toStabilizerGroup 6 + enumA C.toStabilizerGroup 7 ≤ 2 ∧
      120 ≤ enumA C.toStabilizerGroup 8
```

In words: a binary `[[17,3]]` stabilizer code (QECLean's `StabilizerCode`)
whose nontrivial logicals all have weight at least 6, and which has no
stabilizer of weight 1 to 5, has at most two stabilizers of weight 6 or 7 and
at least 120 of weight 8. `enumA S j` is the number of stabilizer elements of
weight `j` (the Shor–Laflamme `A_j`).

## Credit

- The statement and its certificate are Brandon Li's, from *The shortest
  binary stabilizer code with three logical qubits and distance six*
  (Proposition "Exact enumerator consequences", Lemma "Two weight
  identities"), https://github.com/brandonlign/quantum at commit
  `196bce6`, file `papers/seventeen/paper/main.tex`.
- Shor–Laflamme quantum MacWilliams identity and Rains' shadow positivity,
  as proved for QECLean codes in qwe-lean (`QWE.macWilliams`,
  `QWE.shadow_nonneg`, `QWE.sum_enumA`, `QWE.enumA_eq_enumB_iff`),
  https://github.com/heywoodgeblomi/qwe-lean at
  `cbfd7adc971138dd371461bb413bc9634b15410e`.
- QECLean, https://github.com/QECLean/QECLean at
  `47876ae4e0e204e850ae30993d12a3c22c6e4511`.

## Proof shape

MacWilliams rows `B_1, …, B_5` (with `B_j = A_j` below the distance), shadow
rows `Sh_0, …, Sh_4 ≥ 0`, the total `∑ A_j = 2^14`, `A_0 = 1` and purity give
a rational linear system; the 108 Krawtchouk values `P_i(j; 17)` are
kernel-evaluated by `decide`, and `linarith` finds the Farkas combination for
both conclusions. Li's own combination (multipliers −1835008, 116,
(60,25,11,3,1), purity rows, shadow rows (88,32,18,4,2)) was checked
separately to give `32768 (A_6 + A_7) ≤ 65536`.

## Replay

```bash
./check.sh            # lake update, Mathlib cache, build qwe-lean deps, warning-fatal compile, axiom audit, leanchecker
```

Lean `v4.36.0-rc2`, Mathlib `527b85ab` (through qwe-lean's manifest).
Axioms: `propext, Classical.choice, Quot.sound`. Zero `sorry`, no
`native_decide`. A clean from-scratch run of `check.sh` passed on 2026-12-25.

## What remains for no [[17,3,6]]

1. Purity: every `[[17,3,6]]` code has `A_1 = … = A_5 = 0`. Li proves this
   with split-coset Farkas certificates on split weight enumerators, which are
   not in qwe-lean yet.
2. The nine-coordinate dimension bound, the five local types, the extension
   criterion and Li's exhaustive search.
