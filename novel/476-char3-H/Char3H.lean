import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Field.ZMod

/-!
# Rota rank six, characteristic three: the six-mark form `F` and its
# four-operator reduction `H`

Prior lanes (`novel/476-char23-t10`, `novel/476-char23-divided`) pin the
characteristic-three six-mark value, for six bases in dimension six and
marked rank-one projections `P i = v i * phi i`, as
`E(a) = 2 * D(a) + C(a)`: twice the double-transposition sum plus the
`4`-cycle sum in the transition entries `M i j = phi j (v i)`.  One label
with `E(a) != 0` would finish the vector case in characteristic three;
no such proof for arbitrary bases is claimed here, and nothing here
addresses arbitrary rank-six matroids.

This file certifies the abstract operator form of `E` and a reduction
of the flip to four bases:

* `F A0 ... A5` is the multilinear form with
  `F (P 0) ... (P 5) = E(a)` (written identification in the README:
  `tr (P i) = 1`, `tr (P i * P j) = M i j * M j i`, and the `4`-cycle
  traces are the `4`-cycle products, summed over both orientations);
* `F` is multilinear in every slot (`F_add*`, `F_smul*`);
* in characteristic three `F` is invariant under shifting the first
  slot by a scalar matrix (`F_shift0`; dimension six is used through
  `tr (1 : Matrix (Fin 6) (Fin 6) K) = 6 = 0`);
* if the last four slots have trace zero then
  `F A0 A1 A2 A3 A4 A5 = tr A0 * tr A1 * H A2 A3 A4 A5`
  (`F_reduction`), where `H` is the four-operator form
  `2 * sum of pairing products + sum of 4-cycle traces`;
* consequently (`exists_F_ne_of_H_ne`) a single trace-zero quadruple
  `B2, B3, B4, B5`, each diagonal in its own basis, with `H B2 B3 B4 B5
  != 0` forces a label choice with `E(a) != 0`: expand each `B i` in
  the marked projections of its basis and use multilinearity.  The
  converse is not claimed: `H` vanishing for all trace-zero diagonal
  quadruples would kill this route, not `E` itself.
* `H` is not identically zero: explicit diagonal trace-zero matrices
  over `ZMod 3` give `H = 2` (`H_example`), the identical-bases
  witness.  Shift invariance is characteristic-three specific: over
  `ZMod 5` the same shape gives `F 1 ... = 2 != 0 = F 0 ...`
  (`F_shift_fails_char5`).
-/

namespace Char3H

open Matrix Finset

variable {K : Type*} [Field K]


/-- The four-operator form: twice the sum over the three pairings of
products of pair traces, plus the sum over the six cyclic orderings of
`4`-cycle traces. -/
noncomputable def H (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) : K :=
    2 * (B0 * B1).trace * (B2 * B3).trace +
    2 * (B0 * B2).trace * (B1 * B3).trace +
    2 * (B0 * B3).trace * (B1 * B2).trace +
    (B0 * B1 * B2 * B3).trace +
    (B0 * B1 * B3 * B2).trace +
    (B0 * B2 * B1 * B3).trace +
    (B0 * B2 * B3 * B1).trace +
    (B0 * B3 * B1 * B2).trace +
    (B0 * B3 * B2 * B1).trace

/-- The six-operator form: sum over the fifteen choices of two
"single" slots of `tr A_i * tr A_j * H` of the remaining four slots.
For marked projections this is the characteristic-three six-mark
value `E(a) = 2 * D(a) + C(a)` (see README). -/
noncomputable def F (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) : K :=
    A0.trace * A1.trace * H A2 A3 A4 A5 +
    A0.trace * A2.trace * H A1 A3 A4 A5 +
    A0.trace * A3.trace * H A1 A2 A4 A5 +
    A0.trace * A4.trace * H A1 A2 A3 A5 +
    A0.trace * A5.trace * H A1 A2 A3 A4 +
    A1.trace * A2.trace * H A0 A3 A4 A5 +
    A1.trace * A3.trace * H A0 A2 A4 A5 +
    A1.trace * A4.trace * H A0 A2 A3 A5 +
    A1.trace * A5.trace * H A0 A2 A3 A4 +
    A2.trace * A3.trace * H A0 A1 A4 A5 +
    A2.trace * A4.trace * H A0 A1 A3 A5 +
    A2.trace * A5.trace * H A0 A1 A3 A4 +
    A3.trace * A4.trace * H A0 A1 A2 A5 +
    A3.trace * A5.trace * H A0 A1 A2 A4 +
    A4.trace * A5.trace * H A0 A1 A2 A3


theorem H_add0 (B0 B1 B2 B3 B0' : Matrix (Fin 6) (Fin 6) K) :
    H (B0 + B0') B1 B2 B3 = H B0 B1 B2 B3 + H B0' B1 B2 B3 := by
  simp only [H, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem H_smul0 (c : K) (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) :
    H (c • B0) B1 B2 B3 = c * H B0 B1 B2 B3 := by
  simp only [H, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul]
  ring

theorem H_add1 (B0 B1 B2 B3 B1' : Matrix (Fin 6) (Fin 6) K) :
    H B0 (B1 + B1') B2 B3 = H B0 B1 B2 B3 + H B0 B1' B2 B3 := by
  simp only [H, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem H_smul1 (c : K) (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) :
    H B0 (c • B1) B2 B3 = c * H B0 B1 B2 B3 := by
  simp only [H, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul]
  ring

theorem H_add2 (B0 B1 B2 B3 B2' : Matrix (Fin 6) (Fin 6) K) :
    H B0 B1 (B2 + B2') B3 = H B0 B1 B2 B3 + H B0 B1 B2' B3 := by
  simp only [H, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem H_smul2 (c : K) (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) :
    H B0 B1 (c • B2) B3 = c * H B0 B1 B2 B3 := by
  simp only [H, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul]
  ring

theorem H_add3 (B0 B1 B2 B3 B3' : Matrix (Fin 6) (Fin 6) K) :
    H B0 B1 B2 (B3 + B3') = H B0 B1 B2 B3 + H B0 B1 B2 B3' := by
  simp only [H, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem H_smul3 (c : K) (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) :
    H B0 B1 B2 (c • B3) = c * H B0 B1 B2 B3 := by
  simp only [H, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul]
  ring

theorem F_add0 (A0 A1 A2 A3 A4 A5 A0' : Matrix (Fin 6) (Fin 6) K) :
    F (A0 + A0') A1 A2 A3 A4 A5 = F A0 A1 A2 A3 A4 A5 + F A0' A1 A2 A3 A4 A5 := by
  simp only [F, H_add0, H_add1, H_add2, H_add3, Matrix.trace_add]
  ring

theorem F_smul0 (c : K) (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F (c • A0) A1 A2 A3 A4 A5 = c * F A0 A1 A2 A3 A4 A5 := by
  simp only [F, H_smul0, H_smul1, H_smul2, H_smul3, Matrix.trace_smul]
  ring

theorem F_zero0 (A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F 0 A1 A2 A3 A4 A5 = 0 := by
  simp [F, H]

theorem F_add1 (A0 A1 A2 A3 A4 A5 A1' : Matrix (Fin 6) (Fin 6) K) :
    F A0 (A1 + A1') A2 A3 A4 A5 = F A0 A1 A2 A3 A4 A5 + F A0 A1' A2 A3 A4 A5 := by
  simp only [F, H_add0, H_add1, H_add2, H_add3, Matrix.trace_add]
  ring

theorem F_smul1 (c : K) (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 (c • A1) A2 A3 A4 A5 = c * F A0 A1 A2 A3 A4 A5 := by
  simp only [F, H_smul0, H_smul1, H_smul2, H_smul3, Matrix.trace_smul]
  ring

theorem F_zero1 (A0 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 0 A2 A3 A4 A5 = 0 := by
  simp [F, H]

theorem F_add2 (A0 A1 A2 A3 A4 A5 A2' : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 (A2 + A2') A3 A4 A5 = F A0 A1 A2 A3 A4 A5 + F A0 A1 A2' A3 A4 A5 := by
  simp only [F, H_add0, H_add1, H_add2, H_add3, Matrix.trace_add]
  ring

theorem F_smul2 (c : K) (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 (c • A2) A3 A4 A5 = c * F A0 A1 A2 A3 A4 A5 := by
  simp only [F, H_smul0, H_smul1, H_smul2, H_smul3, Matrix.trace_smul]
  ring

theorem F_zero2 (A0 A1 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 0 A3 A4 A5 = 0 := by
  simp [F, H]

theorem F_add3 (A0 A1 A2 A3 A4 A5 A3' : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 (A3 + A3') A4 A5 = F A0 A1 A2 A3 A4 A5 + F A0 A1 A2 A3' A4 A5 := by
  simp only [F, H_add0, H_add1, H_add2, H_add3, Matrix.trace_add]
  ring

theorem F_smul3 (c : K) (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 (c • A3) A4 A5 = c * F A0 A1 A2 A3 A4 A5 := by
  simp only [F, H_smul0, H_smul1, H_smul2, H_smul3, Matrix.trace_smul]
  ring

theorem F_zero3 (A0 A1 A2 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 0 A4 A5 = 0 := by
  simp [F, H]

theorem F_add4 (A0 A1 A2 A3 A4 A5 A4' : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 (A4 + A4') A5 = F A0 A1 A2 A3 A4 A5 + F A0 A1 A2 A3 A4' A5 := by
  simp only [F, H_add0, H_add1, H_add2, H_add3, Matrix.trace_add]
  ring

theorem F_smul4 (c : K) (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 (c • A4) A5 = c * F A0 A1 A2 A3 A4 A5 := by
  simp only [F, H_smul0, H_smul1, H_smul2, H_smul3, Matrix.trace_smul]
  ring

theorem F_zero4 (A0 A1 A2 A3 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 0 A5 = 0 := by
  simp [F, H]

theorem F_add5 (A0 A1 A2 A3 A4 A5 A5' : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 A4 (A5 + A5') = F A0 A1 A2 A3 A4 A5 + F A0 A1 A2 A3 A4 A5' := by
  simp only [F, H_add0, H_add1, H_add2, H_add3, Matrix.trace_add]
  ring

theorem F_smul5 (c : K) (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 A4 (c • A5) = c * F A0 A1 A2 A3 A4 A5 := by
  simp only [F, H_smul0, H_smul1, H_smul2, H_smul3, Matrix.trace_smul]
  ring

theorem F_zero5 (A0 A1 A2 A3 A4 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 A4 0 = 0 := by
  simp [F, H]

/-- Exact shift formula for `H` in the first slot, over any field:
the defect is `alpha` times twice the three `trace * pair-trace`
terms plus the six triple traces, grouped as `3` times the two cyclic
classes.  In characteristic three with the other slots trace-zero the
defect therefore vanishes (`H_shift0_of_trace_zero`). -/
theorem H_shift0 (alpha : K) (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) :
    H (B0 + alpha • 1) B1 B2 B3 = H B0 B1 B2 B3 + alpha *
      (2 * (B1.trace * (B2 * B3).trace + B2.trace * (B1 * B3).trace +
        B3.trace * (B1 * B2).trace) +
       3 * ((B1 * B2 * B3).trace + (B1 * B3 * B2).trace)) := by
  have t231 : (B2 * B3 * B1).trace = (B1 * B2 * B3).trace := by
    rw [Matrix.trace_mul_comm (B2 * B3) B1, Matrix.mul_assoc]
  have t312 : (B3 * B1 * B2).trace = (B1 * B2 * B3).trace := by
    rw [Matrix.trace_mul_comm (B3 * B1) B2, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (B2 * B3) B1, Matrix.mul_assoc]
  have t321 : (B3 * B2 * B1).trace = (B1 * B3 * B2).trace := by
    rw [Matrix.trace_mul_comm (B3 * B2) B1, Matrix.mul_assoc]
  have t213 : (B2 * B1 * B3).trace = (B1 * B3 * B2).trace := by
    rw [Matrix.trace_mul_comm (B2 * B1) B3, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (B3 * B2) B1, Matrix.mul_assoc]
  simp only [H, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    Matrix.one_mul, Matrix.mul_one, t231, t312, t321, t213]
  ring

theorem H_shift0_of_trace_zero [CharP K 3] (alpha : K)
    (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K)
    (h1 : B1.trace = 0) (h2 : B2.trace = 0) (h3 : B3.trace = 0) :
    H (B0 + alpha • 1) B1 B2 B3 = H B0 B1 B2 B3 := by
  have h3K : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  rw [H_shift0, h1, h2, h3]
  simp [h3K]

/-- Characteristic-three shift invariance of `F` in the first slot.
Dimension six enters through `tr (1) = 6 = 0`; the remaining defect
is `3 * alpha` times an explicit polynomial in the traces, killed by
characteristic three.  By the symmetry of the definition the same
holds in every slot (not formalised separately). -/
theorem F_shift0 [CharP K 3] (alpha : K)
    (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K) :
    F (A0 + alpha • 1) A1 A2 A3 A4 A5 = F A0 A1 A2 A3 A4 A5 := by
  have h3K : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have htr : (A0 + alpha • (1 : Matrix (Fin 6) (Fin 6) K)).trace = A0.trace := by
    have h6 : (6 : K) = 0 := by
      have h66 : (6 : K) = 3 + 3 := by norm_num
      rw [h66, h3K, add_zero]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    simp [h6]
  simp only [F, H_shift0, htr]
  linear_combination (alpha * (2 * A3.trace * A4.trace * A5.trace * (A1 * A2).trace +
      2 * A2.trace * A4.trace * A5.trace * (A1 * A3).trace +
      2 * A2.trace * A3.trace * A5.trace * (A1 * A4).trace +
      2 * A2.trace * A3.trace * A4.trace * (A1 * A5).trace +
      2 * A1.trace * A4.trace * A5.trace * (A2 * A3).trace +
      2 * A1.trace * A3.trace * A5.trace * (A2 * A4).trace +
      2 * A1.trace * A3.trace * A4.trace * (A2 * A5).trace +
      2 * A1.trace * A2.trace * A5.trace * (A3 * A4).trace +
      2 * A1.trace * A2.trace * A4.trace * (A3 * A5).trace +
      2 * A1.trace * A2.trace * A3.trace * (A4 * A5).trace +
      A1.trace * A2.trace * ((A3 * A4 * A5).trace + (A3 * A5 * A4).trace) +
      A1.trace * A3.trace * ((A2 * A4 * A5).trace + (A2 * A5 * A4).trace) +
      A1.trace * A4.trace * ((A2 * A3 * A5).trace + (A2 * A5 * A3).trace) +
      A1.trace * A5.trace * ((A2 * A3 * A4).trace + (A2 * A4 * A3).trace) +
      A2.trace * A3.trace * ((A1 * A4 * A5).trace + (A1 * A5 * A4).trace) +
      A2.trace * A4.trace * ((A1 * A3 * A5).trace + (A1 * A5 * A3).trace) +
      A2.trace * A5.trace * ((A1 * A3 * A4).trace + (A1 * A4 * A3).trace) +
      A3.trace * A4.trace * ((A1 * A2 * A5).trace + (A1 * A5 * A2).trace) +
      A3.trace * A5.trace * ((A1 * A2 * A4).trace + (A1 * A4 * A2).trace) +
      A4.trace * A5.trace * ((A1 * A2 * A3).trace + (A1 * A3 * A2).trace))) * h3K

/-- The reduction: with the last four slots trace-zero, only the
singles pair `{0, 1}` survives in `F`. -/
theorem F_reduction (A0 A1 A2 A3 A4 A5 : Matrix (Fin 6) (Fin 6) K)
    (h2 : A2.trace = 0) (h3 : A3.trace = 0) (h4 : A4.trace = 0)
    (h5 : A5.trace = 0) :
    F A0 A1 A2 A3 A4 A5 = A0.trace * A1.trace * H A2 A3 A4 A5 := by
  simp only [F, h2, h3, h4, h5, mul_zero, zero_mul, add_zero]


theorem F_sum2 (s : Finset (Fin 6)) (f : Fin 6 → Matrix (Fin 6) (Fin 6) K)
    (A0 : Matrix (Fin 6) (Fin 6) K) (A1 : Matrix (Fin 6) (Fin 6) K) (A3 : Matrix (Fin 6) (Fin 6) K) (A4 : Matrix (Fin 6) (Fin 6) K) (A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 (∑ b ∈ s, f b) A3 A4 A5 = ∑ b ∈ s, F A0 A1 (f b) A3 A4 A5 := by
  induction s using Finset.induction with
  | empty => simp [F_zero2]
  | insert b s hb ih => rw [Finset.sum_insert hb, F_add2, ih, Finset.sum_insert hb]

theorem F_sum3 (s : Finset (Fin 6)) (f : Fin 6 → Matrix (Fin 6) (Fin 6) K)
    (A0 : Matrix (Fin 6) (Fin 6) K) (A1 : Matrix (Fin 6) (Fin 6) K) (A2 : Matrix (Fin 6) (Fin 6) K) (A4 : Matrix (Fin 6) (Fin 6) K) (A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 (∑ b ∈ s, f b) A4 A5 = ∑ b ∈ s, F A0 A1 A2 (f b) A4 A5 := by
  induction s using Finset.induction with
  | empty => simp [F_zero3]
  | insert b s hb ih => rw [Finset.sum_insert hb, F_add3, ih, Finset.sum_insert hb]

theorem F_sum4 (s : Finset (Fin 6)) (f : Fin 6 → Matrix (Fin 6) (Fin 6) K)
    (A0 : Matrix (Fin 6) (Fin 6) K) (A1 : Matrix (Fin 6) (Fin 6) K) (A2 : Matrix (Fin 6) (Fin 6) K) (A3 : Matrix (Fin 6) (Fin 6) K) (A5 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 (∑ b ∈ s, f b) A5 = ∑ b ∈ s, F A0 A1 A2 A3 (f b) A5 := by
  induction s using Finset.induction with
  | empty => simp [F_zero4]
  | insert b s hb ih => rw [Finset.sum_insert hb, F_add4, ih, Finset.sum_insert hb]

theorem F_sum5 (s : Finset (Fin 6)) (f : Fin 6 → Matrix (Fin 6) (Fin 6) K)
    (A0 : Matrix (Fin 6) (Fin 6) K) (A1 : Matrix (Fin 6) (Fin 6) K) (A2 : Matrix (Fin 6) (Fin 6) K) (A3 : Matrix (Fin 6) (Fin 6) K) (A4 : Matrix (Fin 6) (Fin 6) K) :
    F A0 A1 A2 A3 A4 (∑ b ∈ s, f b) = ∑ b ∈ s, F A0 A1 A2 A3 A4 (f b) := by
  induction s using Finset.induction with
  | empty => simp [F_zero5]
  | insert b s hb ih => rw [Finset.sum_insert hb, F_add5, ih, Finset.sum_insert hb]

/-- Sufficient test, abstract form.  If `B2, ..., B5` are trace-zero
and `H B2 B3 B4 B5 != 0`, and each `B i` expands in a family `P i` of
matrices (in the application: the marked projections of basis `i`,
with `A0, A1` marked projections of trace one), then some choice of
indices gives `F A0 A1 (P2 b2) (P3 b3) (P4 b4) (P5 b5) != 0` — in the
application, a label with `E(a) != 0`. -/
theorem exists_F_ne_of_H_ne (A0 A1 B2 B3 B4 B5 : Matrix (Fin 6) (Fin 6) K)
    (hA0 : A0.trace = 1) (hA1 : A1.trace = 1)
    (hB2 : B2.trace = 0) (hB3 : B3.trace = 0) (hB4 : B4.trace = 0)
    (hB5 : B5.trace = 0) (hH : H B2 B3 B4 B5 ≠ 0)
    (P2 P3 P4 P5 : Fin 6 → Matrix (Fin 6) (Fin 6) K)
    (lam2 lam3 lam4 lam5 : Fin 6 → K)
    (h2 : B2 = ∑ b, lam2 b • P2 b) (h3 : B3 = ∑ b, lam3 b • P3 b)
    (h4 : B4 = ∑ b, lam4 b • P4 b) (h5 : B5 = ∑ b, lam5 b • P5 b) :
    ∃ b2 b3 b4 b5, F A0 A1 (P2 b2) (P3 b3) (P4 b4) (P5 b5) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hexp : F A0 A1 B2 B3 B4 B5 = 0 := by
    rw [h2, h3, h4, h5]
    simp only [F_sum2, F_sum3, F_sum4, F_sum5,
      F_smul2, F_smul3, F_smul4, F_smul5, hcon, mul_zero,
      Finset.sum_const_zero]
  rw [F_reduction A0 A1 B2 B3 B4 B5 hB2 hB3 hB4 hB5, hA0, hA1,
    one_mul, one_mul] at hexp
  exact hH hexp

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Positive control: `H` is not identically zero.  Diagonal
trace-zero matrices over `ZMod 3` (the identical-bases witness:
eigenvalues `1, -1` on disjoint supports) give `H = 2`. -/
theorem H_example :
    H (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 3)
        else if i = 1 then -1 else 0))
      (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 3)
        else if i = 1 then -1 else 0))
      (Matrix.diagonal (fun i : Fin 6 => if i = 2 then (1 : ZMod 3)
        else if i = 3 then -1 else 0))
      (Matrix.diagonal (fun i : Fin 6 => if i = 2 then (1 : ZMod 3)
        else if i = 3 then -1 else 0)) = 2 := by
  decide

/-- Degenerate control: `H` vanishes at zero. -/
theorem H_zero : H (0 : Matrix (Fin 6) (Fin 6) (ZMod 3)) 0 0 0 = 0 := by
  decide

/-- Boundary control: shift invariance fails in characteristic five.
With diagonal marked projections of labels `(0, 0, 0, 0, 1)` in the
last five slots, `F 1 ... = 2` over `ZMod 5` while `F 0 ... = 0`;
characteristic three (and dimension six, `6 = 0`) is essential. -/
theorem F_shift_fails_char5 :
    F (1 : Matrix (Fin 6) (Fin 6) (ZMod 5))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 1 then (1 : ZMod 5) else 0))
      = 2 ∧
    F (0 : Matrix (Fin 6) (Fin 6) (ZMod 5))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 0 then (1 : ZMod 5) else 0))
        (Matrix.diagonal (fun i : Fin 6 => if i = 1 then (1 : ZMod 5) else 0))
      = 0 := by
  decide

end Char3H

#print axioms Char3H.F_shift0
#print axioms Char3H.F_reduction
#print axioms Char3H.exists_F_ne_of_H_ne
#print axioms Char3H.H_example
#print axioms Char3H.F_shift_fails_char5
