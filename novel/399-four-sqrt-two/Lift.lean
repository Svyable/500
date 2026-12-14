module

public import Uniform

@[expose] public section

/-! Uniform linear saving in the normalized trifference bound. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}
theorem lift_short (h : Trifferent C) {d c : ℚ} (hs : Supports d c)
    (cert : 0 < 8-d-2*c*(3/4:ℚ)^n ∧
      (n:ℚ)*(8/(8-d-2*c*(3/4:ℚ)^n))^2 + (57/10)*(8/(8-d-2*c*(3/4:ℚ)^n)) < 32) :
    (n:ℚ)*density C^2 + (57/10)*density C < 32 := by
  obtain ⟨hm,cap⟩ := density_bounds h
  have w := mul_nonneg hs.2.1 (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/4) n)
  have le : density C ≤ 8/(8-d-2*c*(3/4:ℚ)^n) := by
    apply (le_div_iff₀ cert.1).mpr
    linarith only [shifted h hs,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap hm) w]
  linarith only [cert.2,le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm le 2)
    (Nat.cast_nonneg (α := ℚ) n)]

theorem lift_test (N A B m : ℚ) (ha : 0 < A) (hb : (57/10) < B) (hd : 0 ≤ N-A)
    (test : 32*A^2 < N*(B-(57/10))^2 + (57/10)*(B-(57/10))*A) (hm : 0 ≤ m)
    (ineq : (N-A)*m^2 + B*m ≤ 32) : N*m^2 + (57/10)*m < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have le : B-(57/10) ≤ m*A := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [bad,ineq]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hb.le) le 2
  have u := mul_le_mul_of_nonneg_left t hd
  have v := mul_le_mul_of_nonneg_right le (mul_nonneg (show 0 ≤ B by linarith) ha.le)
  have w := mul_le_mul_of_nonneg_right ineq (sq_nonneg A)
  linarith only [test,u,v,w]

set_option maxHeartbeats 16000000 in
theorem uniform_lift (h : Trifferent C) : (n:ℚ)*density C^2 + (57/10)*density C < 32 := by
  obtain ⟨hm,cap⟩ := density_bounds h
  by_cases tiny : n ≤ 4
  · have hn : (n:ℚ) ≤ 4 := by exact_mod_cast tiny
    linarith only [cap,mul_le_mul hn (pow_le_pow_left₀ hm cap 2)
      (sq_nonneg _) (by norm_num : (0:ℚ) ≤ 4)]
  by_cases h12 : n ≤ 12
  · have hs : Supports 2 4 := by
      apply support_test 2 4 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h18 : n ≤ 18
  · have hs : Supports 1 16 := by
      apply support_test 1 16 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h25 : n ≤ 25
  · have hs : Supports 0 64 := by
      apply support_test 0 64 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases med : n ≤ 59
  · have cert : 0 < 16 + pairAlpha n ∧ (57/10) < 32 - pairBeta n ∧
        0 ≤ (n:ℚ)-(16 + pairAlpha n) ∧
        32*(16 + pairAlpha n)^2 < (n:ℚ)*(32 - pairBeta n - (57/10))^2 +
          (57/10)*(32 - pairBeta n - (57/10))*(16 + pairAlpha n) := by
      interval_cases n <;> decide +kernel
    obtain ⟨a,b,c,d⟩ := cert
    exact lift_test _ _ _ _ a b c d hm (by linarith only [finite_pairs h,defect_nonneg C])
  have hn : (60:ℚ) ≤ n := by exact_mod_cast (show 60 ≤ n by omega)
  obtain ⟨ha,hb⟩ := threshold_coefficients n (by omega)
  apply lift_test n 26 24 _ (by norm_num) (by norm_num) (by linarith) (by linarith) hm
  linarith only [finite_size h,defect_nonneg C,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (density C)),
    mul_le_mul_of_nonneg_right hb hm]

end Contact399

namespace Trifference
theorem uniform_lift (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    (n:ℝ)*(C.card * (2/3:ℝ)^n)^2 + (57/10:ℝ)*(C.card * (2/3:ℝ)^n) < 32 := by
  have q := Contact399.uniform_lift (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  exact qr

end Trifference
