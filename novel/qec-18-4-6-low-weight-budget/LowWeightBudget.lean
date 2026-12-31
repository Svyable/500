import QWE.Enumerator.MacWilliams
import QWE.Enumerator.Shadow
import QWE.Enumerator.Bridge

/-!
# Low-weight budget of an `[[18,4,6]]` stabilizer code

Any binary `[[18,4,d]]` stabilizer code with `d ≥ 6` has no stabilizer of
weight 1 or 3, at most two of weight 2, at most three of weight 4 and at most
one of weight 5.

Ingredients: the Shor–Laflamme quantum MacWilliams identity (rows 1–5, where
`B_j = A_j` below the distance) and Rains' shadow positivity (rows 1–5), as
proved for QECLean codes in qwe-lean (`QWE.macWilliams`, `QWE.shadow_nonneg`,
`QWE.sum_enumA`). Each bound is a Farkas combination over `ℚ`, found and
checked by `linarith`; integrality then rounds `A₁ < 1`, `A₃ < 1`, `A₂ < 3`,
`A₄ < 4`, `A₅ < 2` down.
-/

namespace Quantum18_4_6
open Quantum Quantum.StabilizerGroup QWE

/-! Krawtchouk values `P_i(j; 18)`, `1 ≤ i ≤ 5`, kernel-evaluated. -/

theorem kraw18_1_0 : kraw 18 1 0 = 54 := by decide
theorem kraw18_1_1 : kraw 18 1 1 = 50 := by decide
theorem kraw18_1_2 : kraw 18 1 2 = 46 := by decide
theorem kraw18_1_3 : kraw 18 1 3 = 42 := by decide
theorem kraw18_1_4 : kraw 18 1 4 = 38 := by decide
theorem kraw18_1_5 : kraw 18 1 5 = 34 := by decide
theorem kraw18_1_6 : kraw 18 1 6 = 30 := by decide
theorem kraw18_1_7 : kraw 18 1 7 = 26 := by decide
theorem kraw18_1_8 : kraw 18 1 8 = 22 := by decide
theorem kraw18_1_9 : kraw 18 1 9 = 18 := by decide
theorem kraw18_1_10 : kraw 18 1 10 = 14 := by decide
theorem kraw18_1_11 : kraw 18 1 11 = 10 := by decide
theorem kraw18_1_12 : kraw 18 1 12 = 6 := by decide
theorem kraw18_1_13 : kraw 18 1 13 = 2 := by decide
theorem kraw18_1_14 : kraw 18 1 14 = -2 := by decide
theorem kraw18_1_15 : kraw 18 1 15 = -6 := by decide
theorem kraw18_1_16 : kraw 18 1 16 = -10 := by decide
theorem kraw18_1_17 : kraw 18 1 17 = -14 := by decide
theorem kraw18_1_18 : kraw 18 1 18 = -18 := by decide
theorem kraw18_2_0 : kraw 18 2 0 = 1377 := by decide
theorem kraw18_2_1 : kraw 18 2 1 = 1173 := by decide
theorem kraw18_2_2 : kraw 18 2 2 = 985 := by decide
theorem kraw18_2_3 : kraw 18 2 3 = 813 := by decide
theorem kraw18_2_4 : kraw 18 2 4 = 657 := by decide
theorem kraw18_2_5 : kraw 18 2 5 = 517 := by decide
theorem kraw18_2_6 : kraw 18 2 6 = 393 := by decide
theorem kraw18_2_7 : kraw 18 2 7 = 285 := by decide
theorem kraw18_2_8 : kraw 18 2 8 = 193 := by decide
theorem kraw18_2_9 : kraw 18 2 9 = 117 := by decide
theorem kraw18_2_10 : kraw 18 2 10 = 57 := by decide
theorem kraw18_2_11 : kraw 18 2 11 = 13 := by decide
theorem kraw18_2_12 : kraw 18 2 12 = -15 := by decide
theorem kraw18_2_13 : kraw 18 2 13 = -27 := by decide
theorem kraw18_2_14 : kraw 18 2 14 = -23 := by decide
theorem kraw18_2_15 : kraw 18 2 15 = -3 := by decide
theorem kraw18_2_16 : kraw 18 2 16 = 33 := by decide
theorem kraw18_2_17 : kraw 18 2 17 = 85 := by decide
theorem kraw18_2_18 : kraw 18 2 18 = 153 := by decide
theorem kraw18_3_0 : kraw 18 3 0 = 22032 := by decide
theorem kraw18_3_1 : kraw 18 3 1 = 17136 := by decide
theorem kraw18_3_2 : kraw 18 3 2 = 13008 := by decide
theorem kraw18_3_3 : kraw 18 3 3 = 9584 := by decide
theorem kraw18_3_4 : kraw 18 3 4 = 6800 := by decide
theorem kraw18_3_5 : kraw 18 3 5 = 4592 := by decide
theorem kraw18_3_6 : kraw 18 3 6 = 2896 := by decide
theorem kraw18_3_7 : kraw 18 3 7 = 1648 := by decide
theorem kraw18_3_8 : kraw 18 3 8 = 784 := by decide
theorem kraw18_3_9 : kraw 18 3 9 = 240 := by decide
theorem kraw18_3_10 : kraw 18 3 10 = -48 := by decide
theorem kraw18_3_11 : kraw 18 3 11 = -144 := by decide
theorem kraw18_3_12 : kraw 18 3 12 = -112 := by decide
theorem kraw18_3_13 : kraw 18 3 13 = -16 := by decide
theorem kraw18_3_14 : kraw 18 3 14 = 80 := by decide
theorem kraw18_3_15 : kraw 18 3 15 = 112 := by decide
theorem kraw18_3_16 : kraw 18 3 16 = 16 := by decide
theorem kraw18_3_17 : kraw 18 3 17 = -272 := by decide
theorem kraw18_3_18 : kraw 18 3 18 = -816 := by decide
theorem kraw18_4_0 : kraw 18 4 0 = 247860 := by decide
theorem kraw18_4_1 : kraw 18 4 1 = 174420 := by decide
theorem kraw18_4_2 : kraw 18 4 2 = 118260 := by decide
theorem kraw18_4_3 : kraw 18 4 3 = 76500 := by decide
theorem kraw18_4_4 : kraw 18 4 4 = 46516 := by decide
theorem kraw18_4_5 : kraw 18 4 5 = 25940 := by decide
theorem kraw18_4_6 : kraw 18 4 6 = 12660 := by decide
theorem kraw18_4_7 : kraw 18 4 7 = 4820 := by decide
theorem kraw18_4_8 : kraw 18 4 8 = 820 := by decide
theorem kraw18_4_9 : kraw 18 4 9 = -684 := by decide
theorem kraw18_4_10 : kraw 18 4 10 = -780 := by decide
theorem kraw18_4_11 : kraw 18 4 11 = -300 := by decide
theorem kraw18_4_12 : kraw 18 4 12 = 180 := by decide
theorem kraw18_4_13 : kraw 18 4 13 = 340 := by decide
theorem kraw18_4_14 : kraw 18 4 14 = 116 := by decide
theorem kraw18_4_15 : kraw 18 4 15 = -300 := by decide
theorem kraw18_4_16 : kraw 18 4 16 = -460 := by decide
theorem kraw18_4_17 : kraw 18 4 17 = 340 := by decide
theorem kraw18_4_18 : kraw 18 4 18 = 3060 := by decide
theorem kraw18_5_0 : kraw 18 5 0 = 2082024 := by decide
theorem kraw18_5_1 : kraw 18 5 1 = 1310904 := by decide
theorem kraw18_5_2 : kraw 18 5 2 = 781704 := by decide
theorem kraw18_5_3 : kraw 18 5 3 = 433944 := by decide
theorem kraw18_5_4 : kraw 18 5 4 = 217896 := by decide
theorem kraw18_5_5 : kraw 18 5 5 = 93560 := by decide
theorem kraw18_5_6 : kraw 18 5 6 = 29640 := by decide
theorem kraw18_5_7 : kraw 18 5 7 = 2520 := by decide
theorem kraw18_5_8 : kraw 18 5 8 = -4760 := by decide
theorem kraw18_5_9 : kraw 18 5 9 = -3528 := by decide
theorem kraw18_5_10 : kraw 18 5 10 = -504 := by decide
theorem kraw18_5_11 : kraw 18 5 11 = 1176 := by decide
theorem kraw18_5_12 : kraw 18 5 12 = 936 := by decide
theorem kraw18_5_13 : kraw 18 5 13 = -264 := by decide
theorem kraw18_5_14 : kraw 18 5 14 = -952 := by decide
theorem kraw18_5_15 : kraw 18 5 15 = -168 := by decide
theorem kraw18_5_16 : kraw 18 5 16 = 1512 := by decide
theorem kraw18_5_17 : kraw 18 5 17 = 952 := by decide
theorem kraw18_5_18 : kraw 18 5 18 = -8568 := by decide

/-- **Low-weight budget.** In a `[[18,4,d≥6]]` stabilizer code, `A₁ = A₃ = 0`,
`A₂ ≤ 2`, `A₄ ≤ 3` and `A₅ ≤ 1`. -/
theorem low_weight_budget (C : StabilizerCode 18 4)
    (hdist : ∀ g, IsNontrivialLogicalOperator g C.toStabilizerGroup →
      6 ≤ NQubitPauliGroupElement.weight g) :
    enumA C.toStabilizerGroup 1 = 0 ∧ enumA C.toStabilizerGroup 3 = 0 ∧
      enumA C.toStabilizerGroup 2 ≤ 2 ∧ enumA C.toStabilizerGroup 4 ≤ 3 ∧
      enumA C.toStabilizerGroup 5 ≤ 1 := by
  set S := C.toStabilizerGroup with hS
  have hAB : ∀ j, j < 6 → enumB S j = enumA S j := fun j hj =>
    ((enumA_eq_enumB_iff S j).2 (by
      rintro ⟨g, hg, hw⟩
      have := hdist g hg
      omega)).symm
  have mw : ∀ i : ℕ, i < 19 → (enumB S i : ℚ) =
      (2 ^ 4 / 2 ^ 18) * ∑ j ∈ Finset.range 19, (kraw 18 i j : ℚ) * (enumA S j : ℚ) := by
    intro i hi
    have h := macWilliams C ⟨i, hi⟩
    simp only [enumerators, macWilliamsM] at h
    rw [h, Fin.sum_univ_eq_sum_range (fun j => (kraw 18 i j : ℚ) * (enumA S j : ℚ))]
  have sh : ∀ i : ℕ, i < 19 → 0 ≤ ∑ j ∈ Finset.range 19,
      (-1 : ℚ) ^ j * (kraw 18 i j : ℚ) * (enumA S j : ℚ) := by
    intro i hi
    have h := shadow_nonneg C ⟨i, hi⟩
    simp only [enumerators, shadowM] at h
    rwa [Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℚ) ^ j * (kraw 18 i j : ℚ) * (enumA S j : ℚ))] at h
  have tot : ∑ j ∈ Finset.range 19, (enumA S j : ℚ) = 2 ^ 14 := by
    exact_mod_cast sum_enumA C
  have a0 : (enumA S 0 : ℚ) = 1 := by rw [enumA_zero]; norm_num
  have m1 := mw 1 (by norm_num)
  have b1 := hAB 1 (by norm_num)
  have m2 := mw 2 (by norm_num)
  have b2 := hAB 2 (by norm_num)
  have m3 := mw 3 (by norm_num)
  have b3 := hAB 3 (by norm_num)
  have m4 := mw 4 (by norm_num)
  have b4 := hAB 4 (by norm_num)
  have m5 := mw 5 (by norm_num)
  have b5 := hAB 5 (by norm_num)
  have s1 := sh 1 (by norm_num)
  have s2 := sh 2 (by norm_num)
  have s3 := sh 3 (by norm_num)
  have s4 := sh 4 (by norm_num)
  have s5 := sh 5 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, kraw18_1_0, kraw18_1_1, kraw18_1_2, kraw18_1_3, kraw18_1_4, kraw18_1_5, kraw18_1_6, kraw18_1_7, kraw18_1_8, kraw18_1_9, kraw18_1_10, kraw18_1_11, kraw18_1_12, kraw18_1_13, kraw18_1_14, kraw18_1_15, kraw18_1_16, kraw18_1_17, kraw18_1_18, kraw18_2_0, kraw18_2_1, kraw18_2_2, kraw18_2_3, kraw18_2_4, kraw18_2_5, kraw18_2_6, kraw18_2_7, kraw18_2_8, kraw18_2_9, kraw18_2_10, kraw18_2_11, kraw18_2_12, kraw18_2_13, kraw18_2_14, kraw18_2_15, kraw18_2_16, kraw18_2_17, kraw18_2_18, kraw18_3_0, kraw18_3_1, kraw18_3_2, kraw18_3_3, kraw18_3_4, kraw18_3_5, kraw18_3_6, kraw18_3_7, kraw18_3_8, kraw18_3_9, kraw18_3_10, kraw18_3_11, kraw18_3_12, kraw18_3_13, kraw18_3_14, kraw18_3_15, kraw18_3_16, kraw18_3_17, kraw18_3_18, kraw18_4_0, kraw18_4_1, kraw18_4_2, kraw18_4_3, kraw18_4_4, kraw18_4_5, kraw18_4_6, kraw18_4_7, kraw18_4_8, kraw18_4_9, kraw18_4_10, kraw18_4_11, kraw18_4_12, kraw18_4_13, kraw18_4_14, kraw18_4_15, kraw18_4_16, kraw18_4_17, kraw18_4_18, kraw18_5_0, kraw18_5_1, kraw18_5_2, kraw18_5_3, kraw18_5_4, kraw18_5_5, kraw18_5_6, kraw18_5_7, kraw18_5_8, kraw18_5_9, kraw18_5_10, kraw18_5_11, kraw18_5_12, kraw18_5_13, kraw18_5_14, kraw18_5_15, kraw18_5_16, kraw18_5_17, kraw18_5_18] at m1 m2 m3 m4 m5 s1 s2 s3 s4 s5 tot
  rw [b1] at m1; rw [b2] at m2; rw [b3] at m3; rw [b4] at m4; rw [b5] at m5
  have nn : ∀ j, (0 : ℚ) ≤ enumA S j := fun j => by positivity
  have n1 := nn 1
  have n2 := nn 2
  have n3 := nn 3
  have n4 := nn 4
  have n5 := nn 5
  have n6 := nn 6
  have n7 := nn 7
  have n8 := nn 8
  have n9 := nn 9
  have n10 := nn 10
  have n11 := nn 11
  have n12 := nn 12
  have n13 := nn 13
  have n14 := nn 14
  have n15 := nn 15
  have n16 := nn 16
  have n17 := nn 17
  have n18 := nn 18
  norm_num at m1 m2 m3 m4 m5 s1 s2 s3 s4 s5 tot
  have h1 : (enumA S 1 : ℚ) < 1 := by linarith
  have h3 : (enumA S 3 : ℚ) < 1 := by linarith
  have h2 : (enumA S 2 : ℚ) < 3 := by linarith
  have h4 : (enumA S 4 : ℚ) < 4 := by linarith
  have h5 : (enumA S 5 : ℚ) < 2 := by linarith
  have e1 : enumA S 1 < 1 := by exact_mod_cast h1
  have e3 : enumA S 3 < 1 := by exact_mod_cast h3
  have e2 : enumA S 2 < 3 := by exact_mod_cast h2
  have e4 : enumA S 4 < 4 := by exact_mod_cast h4
  have e5 : enumA S 5 < 2 := by exact_mod_cast h5
  omega

end Quantum18_4_6

#print axioms Quantum18_4_6.low_weight_budget
