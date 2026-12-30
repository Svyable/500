# No weight-5 stabilizer in an [[18,4,6]] code

**Verdict: THEOREM** (a second constraint toward settling whether an
[[18,4,6]] code exists; not a nonexistence proof).

Declaration `Quantum18_4_6.no_weight_five` in
[NoWeightFive.lean](NoWeightFive.lean):

```lean
theorem no_weight_five (C : StabilizerCodeWithDistance 18 4 6) :
    enumA C.toStabilizerGroup 5 = 0
```

In words: a binary `[[18,4,6]]` stabilizer code (QECLean's
`StabilizerCodeWithDistance`) has no stabilizer of weight 5. `enumA S j` is the
Shor–Laflamme `A_j`. The plain enumerator linear program allows `A₅ = 1`
(see the low-weight budget entry); this entry closes that case.

## How it works

1. **Shadow integrality** (`shadow_integral`, Rains: the shadow enumerator
   has nonnegative integer coefficients). For an `[[n,k]]` code,
   `∑_j (-1)^j P_i(j) A_j` is `2^(n-k)` times a natural number. The shadow
   character `g ↦ (-1)^{wt g}(-1)^{⟨E,g⟩}` is a character of the abelian
   stabilizer group, so each of its sums over the group is `0` or `|S|`.
2. Together with integrality of `A_j` and of `B_i`, the standard rows
   (Shor–Laflamme MacWilliams identity, Rains' shadow positivity, `A₀ = 1`,
   `B_i = A_i` below the distance) and the extra row `A₅ ≥ 1` are refuted by an
   **integer split tree**: each node splits an integral linear form `X` at a
   value `v` into `X ≤ v` and `X ≥ v + 1`, and each of the 531 leaves carries an
   exact integer Farkas certificate checked by qwe-lean's `QWE.Cert.checkCert`.
3. `checkTree_sound` and `refutes_split` prove the tree checker sound. The tree
   is cut into 301 subtrees, each evaluated by the kernel in its own
   declaration (`decide +kernel`), which keeps the replay near 6 GB. The tree
   was found outside Lean by linear programming with exact rational
   arithmetic; only the kernel's evaluation is trusted.

## Credit

- Shor–Laflamme quantum MacWilliams identity and Rains' shadow enumerator, as
  proved for QECLean codes in qwe-lean, together with its reflective
  certificate checker `QWE.Cert` (`stdRows`, `stdRows_hold`, `checkCert_sound`,
  `weightLP_feasible`), https://github.com/heywoodgeblomi/qwe-lean at
  `cbfd7adc971138dd371461bb413bc9634b15410e`.
- QECLean, https://github.com/QECLean/QECLean at
  `47876ae4e0e204e850ae30993d12a3c22c6e4511`.

## Replay

```bash
./check.sh   # lake update, Mathlib cache, qwe-lean deps, warning-fatal compile, axiom audit, leanchecker
```

Lean `v4.36.0-rc2`, Mathlib `527b85ab` (through qwe-lean's manifest).
Axioms: `propext, Classical.choice, Quot.sound`. Zero `sorry`, no
`native_decide`. The compile runs single-threaded (`-j1`) and peaks near 6 GB.

## What remains for [[18,4,6]]

The integer program with these rows is still feasible, so the code is not yet
excluded; for example a pure weight profile with `A₈ = 18` survives. Closing
the question needs either a construction or a constraint beyond enumerators.
