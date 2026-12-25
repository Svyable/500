import QWE.Enumerator.MacWilliams
import QWE.Enumerator.Shadow
import QWE.Enumerator.Bridge

/-!
# Weight budget of a pure `[[17,3,6]]` stabilizer code

Brandon Li's enumerator consequence (Proposition "Exact enumerator
consequences" and Lemma "Two weight identities" in *The shortest binary
stabilizer code with three logical qubits and distance six*,
https://github.com/brandonlign/quantum): if a binary `[[17,3,d]]` stabilizer
code with `d ≥ 6` has no stabilizer of weight `1, …, 5`, then
`A₆ + A₇ ≤ 2` and `A₈ ≥ 120`.

Ingredients: the Shor–Laflamme quantum MacWilliams identity and Rains' shadow
positivity, both proved for QECLean codes in qwe-lean (`QWE.macWilliams`,
`QWE.shadow_nonneg`), and `QWE.sum_enumA`. The last step is a Farkas
combination over `ℚ`, found and checked by `linarith`.
-/

namespace Quantum17_3_6
open Quantum Quantum.StabilizerGroup QWE

/-! Krawtchouk values `P_i(j; 17)`, `i ≤ 5`, kernel-evaluated. -/

theorem kraw17_0_0 : kraw 17 0 0 = 1 := by decide
theorem kraw17_0_1 : kraw 17 0 1 = 1 := by decide
theorem kraw17_0_2 : kraw 17 0 2 = 1 := by decide
theorem kraw17_0_3 : kraw 17 0 3 = 1 := by decide
theorem kraw17_0_4 : kraw 17 0 4 = 1 := by decide
theorem kraw17_0_5 : kraw 17 0 5 = 1 := by decide
theorem kraw17_0_6 : kraw 17 0 6 = 1 := by decide
theorem kraw17_0_7 : kraw 17 0 7 = 1 := by decide
theorem kraw17_0_8 : kraw 17 0 8 = 1 := by decide
theorem kraw17_0_9 : kraw 17 0 9 = 1 := by decide
theorem kraw17_0_10 : kraw 17 0 10 = 1 := by decide
theorem kraw17_0_11 : kraw 17 0 11 = 1 := by decide
theorem kraw17_0_12 : kraw 17 0 12 = 1 := by decide
theorem kraw17_0_13 : kraw 17 0 13 = 1 := by decide
theorem kraw17_0_14 : kraw 17 0 14 = 1 := by decide
theorem kraw17_0_15 : kraw 17 0 15 = 1 := by decide
theorem kraw17_0_16 : kraw 17 0 16 = 1 := by decide
theorem kraw17_0_17 : kraw 17 0 17 = 1 := by decide
theorem kraw17_1_0 : kraw 17 1 0 = 51 := by decide
theorem kraw17_1_1 : kraw 17 1 1 = 47 := by decide
theorem kraw17_1_2 : kraw 17 1 2 = 43 := by decide
theorem kraw17_1_3 : kraw 17 1 3 = 39 := by decide
theorem kraw17_1_4 : kraw 17 1 4 = 35 := by decide
theorem kraw17_1_5 : kraw 17 1 5 = 31 := by decide
theorem kraw17_1_6 : kraw 17 1 6 = 27 := by decide
theorem kraw17_1_7 : kraw 17 1 7 = 23 := by decide
theorem kraw17_1_8 : kraw 17 1 8 = 19 := by decide
theorem kraw17_1_9 : kraw 17 1 9 = 15 := by decide
theorem kraw17_1_10 : kraw 17 1 10 = 11 := by decide
theorem kraw17_1_11 : kraw 17 1 11 = 7 := by decide
theorem kraw17_1_12 : kraw 17 1 12 = 3 := by decide
theorem kraw17_1_13 : kraw 17 1 13 = -1 := by decide
theorem kraw17_1_14 : kraw 17 1 14 = -5 := by decide
theorem kraw17_1_15 : kraw 17 1 15 = -9 := by decide
theorem kraw17_1_16 : kraw 17 1 16 = -13 := by decide
theorem kraw17_1_17 : kraw 17 1 17 = -17 := by decide
theorem kraw17_2_0 : kraw 17 2 0 = 1224 := by decide
theorem kraw17_2_1 : kraw 17 2 1 = 1032 := by decide
theorem kraw17_2_2 : kraw 17 2 2 = 856 := by decide
theorem kraw17_2_3 : kraw 17 2 3 = 696 := by decide
theorem kraw17_2_4 : kraw 17 2 4 = 552 := by decide
theorem kraw17_2_5 : kraw 17 2 5 = 424 := by decide
theorem kraw17_2_6 : kraw 17 2 6 = 312 := by decide
theorem kraw17_2_7 : kraw 17 2 7 = 216 := by decide
theorem kraw17_2_8 : kraw 17 2 8 = 136 := by decide
theorem kraw17_2_9 : kraw 17 2 9 = 72 := by decide
theorem kraw17_2_10 : kraw 17 2 10 = 24 := by decide
theorem kraw17_2_11 : kraw 17 2 11 = -8 := by decide
theorem kraw17_2_12 : kraw 17 2 12 = -24 := by decide
theorem kraw17_2_13 : kraw 17 2 13 = -24 := by decide
theorem kraw17_2_14 : kraw 17 2 14 = -8 := by decide
theorem kraw17_2_15 : kraw 17 2 15 = 24 := by decide
theorem kraw17_2_16 : kraw 17 2 16 = 72 := by decide
theorem kraw17_2_17 : kraw 17 2 17 = 136 := by decide
theorem kraw17_3_0 : kraw 17 3 0 = 18360 := by decide
theorem kraw17_3_1 : kraw 17 3 1 = 14040 := by decide
theorem kraw17_3_2 : kraw 17 3 2 = 10440 := by decide
theorem kraw17_3_3 : kraw 17 3 3 = 7496 := by decide
theorem kraw17_3_4 : kraw 17 3 4 = 5144 := by decide
theorem kraw17_3_5 : kraw 17 3 5 = 3320 := by decide
theorem kraw17_3_6 : kraw 17 3 6 = 1960 := by decide
theorem kraw17_3_7 : kraw 17 3 7 = 1000 := by decide
theorem kraw17_3_8 : kraw 17 3 8 = 376 := by decide
theorem kraw17_3_9 : kraw 17 3 9 = 24 := by decide
theorem kraw17_3_10 : kraw 17 3 10 = -120 := by decide
theorem kraw17_3_11 : kraw 17 3 11 = -120 := by decide
theorem kraw17_3_12 : kraw 17 3 12 = -40 := by decide
theorem kraw17_3_13 : kraw 17 3 13 = 56 := by decide
theorem kraw17_3_14 : kraw 17 3 14 = 104 := by decide
theorem kraw17_3_15 : kraw 17 3 15 = 40 := by decide
theorem kraw17_3_16 : kraw 17 3 16 = -200 := by decide
theorem kraw17_3_17 : kraw 17 3 17 = -680 := by decide
theorem kraw17_4_0 : kraw 17 4 0 = 192780 := by decide
theorem kraw17_4_1 : kraw 17 4 1 = 132300 := by decide
theorem kraw17_4_2 : kraw 17 4 2 = 86940 := by decide
theorem kraw17_4_3 : kraw 17 4 3 = 54012 := by decide
theorem kraw17_4_4 : kraw 17 4 4 = 31084 := by decide
theorem kraw17_4_5 : kraw 17 4 5 = 15980 := by decide
theorem kraw17_4_6 : kraw 17 4 6 = 6780 := by decide
theorem kraw17_4_7 : kraw 17 4 7 = 1820 := by decide
theorem kraw17_4_8 : kraw 17 4 8 = -308 := by decide
theorem kraw17_4_9 : kraw 17 4 9 = -756 := by decide
theorem kraw17_4_10 : kraw 17 4 10 = -420 := by decide
theorem kraw17_4_11 : kraw 17 4 11 = 60 := by decide
theorem kraw17_4_12 : kraw 17 4 12 = 300 := by decide
theorem kraw17_4_13 : kraw 17 4 13 = 172 := by decide
theorem kraw17_4_14 : kraw 17 4 14 = -196 := by decide
theorem kraw17_4_15 : kraw 17 4 15 = -420 := by decide
theorem kraw17_4_16 : kraw 17 4 16 = 140 := by decide
theorem kraw17_4_17 : kraw 17 4 17 = 2380 := by decide
theorem kraw17_5_0 : kraw 17 5 0 = 1503684 := by decide
theorem kraw17_5_1 : kraw 17 5 1 = 914004 := by decide
theorem kraw17_5_2 : kraw 17 5 2 = 520884 := by decide
theorem kraw17_5_3 : kraw 17 5 3 = 271908 := by decide
theorem kraw17_5_4 : kraw 17 5 4 = 124644 := by decide
theorem kraw17_5_5 : kraw 17 5 5 = 45620 := by decide
theorem kraw17_5_6 : kraw 17 5 6 = 9300 := by decide
theorem kraw17_5_7 : kraw 17 5 7 = -2940 := by decide
theorem kraw17_5_8 : kraw 17 5 8 = -3836 := by decide
theorem kraw17_5_9 : kraw 17 5 9 = -1260 := by decide
theorem kraw17_5_10 : kraw 17 5 10 = 756 := by decide
theorem kraw17_5_11 : kraw 17 5 11 = 996 := by decide
theorem kraw17_5_12 : kraw 17 5 12 = 36 := by decide
theorem kraw17_5_13 : kraw 17 5 13 = -780 := by decide
theorem kraw17_5_14 : kraw 17 5 14 = -364 := by decide
theorem kraw17_5_15 : kraw 17 5 15 = 1092 := by decide
theorem kraw17_5_16 : kraw 17 5 16 = 1092 := by decide
theorem kraw17_5_17 : kraw 17 5 17 = -6188 := by decide

/-- **Weight budget.** A `[[17,3,d≥6]]` stabilizer code with no stabilizer of
weight `1, …, 5` has at most two stabilizers of weight 6 or 7 and at least
120 of weight 8. -/
theorem weight_budget (C : StabilizerCode 17 3)
    (hdist : ∀ g, IsNontrivialLogicalOperator g C.toStabilizerGroup →
      6 ≤ NQubitPauliGroupElement.weight g)
    (hpure : ∀ j, 1 ≤ j → j ≤ 5 → enumA C.toStabilizerGroup j = 0) :
    enumA C.toStabilizerGroup 6 + enumA C.toStabilizerGroup 7 ≤ 2 ∧
      120 ≤ enumA C.toStabilizerGroup 8 := by
  set S := C.toStabilizerGroup with hS
  have hAB : ∀ j, j < 6 → enumB S j = enumA S j := fun j hj =>
    ((enumA_eq_enumB_iff S j).2 (by
      rintro ⟨g, hg, hw⟩
      have := hdist g hg
      omega)).symm
  have mw : ∀ i : ℕ, i < 18 → (enumB S i : ℚ) =
      (2 ^ 3 / 2 ^ 17) * ∑ j ∈ Finset.range 18, (kraw 17 i j : ℚ) * (enumA S j : ℚ) := by
    intro i hi
    have h := macWilliams C ⟨i, hi⟩
    simp only [enumerators, macWilliamsM] at h
    rw [h, Fin.sum_univ_eq_sum_range (fun j => (kraw 17 i j : ℚ) * (enumA S j : ℚ))]
  have sh : ∀ i : ℕ, i < 18 → 0 ≤ ∑ j ∈ Finset.range 18,
      (-1 : ℚ) ^ j * (kraw 17 i j : ℚ) * (enumA S j : ℚ) := by
    intro i hi
    have h := shadow_nonneg C ⟨i, hi⟩
    simp only [enumerators, shadowM] at h
    rwa [Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℚ) ^ j * (kraw 17 i j : ℚ) * (enumA S j : ℚ))] at h
  have tot : ∑ j ∈ Finset.range 18, (enumA S j : ℚ) = 2 ^ 14 := by
    exact_mod_cast sum_enumA C
  have a0 : (enumA S 0 : ℚ) = 1 := by rw [enumA_zero]; norm_num
  have m1 := mw 1 (by norm_num)
  have b1 := hAB 1 (by norm_num)
  have p1 : (enumA S 1 : ℚ) = 0 := by exact_mod_cast hpure 1 (by norm_num) (by norm_num)
  have m2 := mw 2 (by norm_num)
  have b2 := hAB 2 (by norm_num)
  have p2 : (enumA S 2 : ℚ) = 0 := by exact_mod_cast hpure 2 (by norm_num) (by norm_num)
  have m3 := mw 3 (by norm_num)
  have b3 := hAB 3 (by norm_num)
  have p3 : (enumA S 3 : ℚ) = 0 := by exact_mod_cast hpure 3 (by norm_num) (by norm_num)
  have m4 := mw 4 (by norm_num)
  have b4 := hAB 4 (by norm_num)
  have p4 : (enumA S 4 : ℚ) = 0 := by exact_mod_cast hpure 4 (by norm_num) (by norm_num)
  have m5 := mw 5 (by norm_num)
  have b5 := hAB 5 (by norm_num)
  have p5 : (enumA S 5 : ℚ) = 0 := by exact_mod_cast hpure 5 (by norm_num) (by norm_num)
  have s0 := sh 0 (by norm_num)
  have s1 := sh 1 (by norm_num)
  have s2 := sh 2 (by norm_num)
  have s3 := sh 3 (by norm_num)
  have s4 := sh 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, kraw17_0_0, kraw17_0_1, kraw17_0_2, kraw17_0_3, kraw17_0_4, kraw17_0_5, kraw17_0_6, kraw17_0_7, kraw17_0_8, kraw17_0_9, kraw17_0_10, kraw17_0_11, kraw17_0_12, kraw17_0_13, kraw17_0_14, kraw17_0_15, kraw17_0_16, kraw17_0_17, kraw17_1_0, kraw17_1_1, kraw17_1_2, kraw17_1_3, kraw17_1_4, kraw17_1_5, kraw17_1_6, kraw17_1_7, kraw17_1_8, kraw17_1_9, kraw17_1_10, kraw17_1_11, kraw17_1_12, kraw17_1_13, kraw17_1_14, kraw17_1_15, kraw17_1_16, kraw17_1_17, kraw17_2_0, kraw17_2_1, kraw17_2_2, kraw17_2_3, kraw17_2_4, kraw17_2_5, kraw17_2_6, kraw17_2_7, kraw17_2_8, kraw17_2_9, kraw17_2_10, kraw17_2_11, kraw17_2_12, kraw17_2_13, kraw17_2_14, kraw17_2_15, kraw17_2_16, kraw17_2_17, kraw17_3_0, kraw17_3_1, kraw17_3_2, kraw17_3_3, kraw17_3_4, kraw17_3_5, kraw17_3_6, kraw17_3_7, kraw17_3_8, kraw17_3_9, kraw17_3_10, kraw17_3_11, kraw17_3_12, kraw17_3_13, kraw17_3_14, kraw17_3_15, kraw17_3_16, kraw17_3_17, kraw17_4_0, kraw17_4_1, kraw17_4_2, kraw17_4_3, kraw17_4_4, kraw17_4_5, kraw17_4_6, kraw17_4_7, kraw17_4_8, kraw17_4_9, kraw17_4_10, kraw17_4_11, kraw17_4_12, kraw17_4_13, kraw17_4_14, kraw17_4_15, kraw17_4_16, kraw17_4_17, kraw17_5_0, kraw17_5_1, kraw17_5_2, kraw17_5_3, kraw17_5_4, kraw17_5_5, kraw17_5_6, kraw17_5_7, kraw17_5_8, kraw17_5_9, kraw17_5_10, kraw17_5_11, kraw17_5_12, kraw17_5_13, kraw17_5_14, kraw17_5_15, kraw17_5_16, kraw17_5_17] at m1 m2 m3 m4 m5 s0 s1 s2 s3 s4 tot
  rw [b1] at m1; rw [b2] at m2; rw [b3] at m3; rw [b4] at m4; rw [b5] at m5
  have nn : ∀ j, (0 : ℚ) ≤ enumA S j := fun j => by positivity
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
  norm_num at m1 m2 m3 m4 m5 s0 s1 s2 s3 s4 tot
  constructor
  · have : (enumA S 6 : ℚ) + enumA S 7 ≤ 2 := by linarith
    exact_mod_cast this
  · have : (120 : ℚ) ≤ enumA S 8 := by linarith
    exact_mod_cast this

end Quantum17_3_6

#print axioms Quantum17_3_6.weight_budget
