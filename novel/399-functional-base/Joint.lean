import Uniform
import Rate

namespace Atlas399
set_option maxHeartbeats 3000000

private lemma small_range {n : ℕ} {C : Finset (Fin n → Fin 3)}
    (h : Contact399.Trifferent C) (hn : n ≤ 200000000000) :
    (n:ℚ)*Contact399.density C ^ 2 < 3199971/100000 := by
  let m := Contact399.density C
  have hm : 0 ≤ m := (Contact399.density_bounds h).1
  have save : (n:ℚ)*m^2 + 5*m < 32 := Contact399.uniform_saving h
  change (n:ℚ)*m^2 < _
  by_cases high : 1/1000 ≤ m
  · linarith
  have up : (n:ℚ) ≤ 200000000000 := by exact_mod_cast hn
  by_cases low : m ≤ 1/80000
  · have b := mul_le_mul up (pow_le_pow_left₀ hm low 2) (sq_nonneg _) (by norm_num)
    linarith
  by_cases mid : 39 ≤ n
  · obtain ⟨ha,hb⟩ := Contact399.threshold_coefficients n mid
    have q : ((n:ℚ)-26)*m^2 + 24*m ≤ 32 := by
      unfold m
      linarith only [Contact399.finite_size h,Contact399.defect_nonneg C,
        mul_le_mul_of_nonneg_right ha (sq_nonneg (Contact399.density C)),
        mul_le_mul_of_nonneg_right hb (Contact399.density_bounds h).1]
    nlinarith only [q,not_le.mp low,mul_le_mul_of_nonneg_left (not_le.mp high).le hm]
  have sn : (n:ℚ) ≤ 39 := by exact_mod_cast (show n ≤ 39 by omega)
  linarith only [mul_le_mul sn (pow_le_pow_left₀ hm (not_le.mp high).le 2)
    (sq_nonneg _) (by norm_num)]

private lemma tail (x : ℝ) (hx : 200000000000 ≤ x) :
    x * Real.exp (4 - 104616/10^15*x)^2 < 3 := by
  let y := 104616/10^15*x - 4
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2+1)
    (Real.add_one_le_exp (1/2:ℝ)) 64
  rw [← Real.exp_natCast_mul] at e
  norm_num at e
  have f : x/200000000000 ≤ Real.exp (y+y-32) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold y
    linarith
  have g := mul_le_mul (show (100000000000:ℝ) ≤ Real.exp 32 by linarith only [e])
    f (by linarith : 0 ≤ x/200000000000) (Real.exp_pos _).le
  rw [← Real.exp_add,show 32+(y+y-32) = y+y by ring] at g
  rw [show 4-104616/10^15*x = -y by unfold y; ring, sq, ← Real.exp_add,
      show -y + -y = -(y+y) by ring,Real.exp_neg,← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)

/-- Strict improvement of the all-length squared constant 32. -/
theorem joint (n : ℕ) (C : Finset (Fin n → Fin 3))
    (hc : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    (n:ℝ)*((C.card:ℝ)*(2/3:ℝ)^n)^2 < 3199971/100000 := by
  by_cases hn : n ≤ 200000000000
  · have h := small_range (C := C) hc hn
    unfold Contact399.density at h
    have r := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at r
    exact r
  have h := density_gap n (by omega) C hc
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le 2)
    (Nat.cast_nonneg (α := ℝ) n)
  exact b.trans_lt ((tail n (by exact_mod_cast (show 200000000000 ≤ n by omega))).trans (by norm_num))

#print axioms joint
end Atlas399
