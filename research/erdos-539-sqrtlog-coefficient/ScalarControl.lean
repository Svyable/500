/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
-/
import ImprovedSolution
open Erdos539Sharp
namespace Erdos539Control

-- The finite scalar hypotheses cannot yield an arbitrary coefficient.
theorem scalar_not_10 :
    ∃ (d : ℕ) (s t B : ℝ), 0<d ∧ BigS≤s ∧ 0≤t ∧ t<Real.sqrt s ∧
      (d:ℝ)≤2+2*t/Real.log 2 ∧ 0≤B ∧ B≤Real.log (96*s) ∧
      delta d*s≤(3/2)*t+2+32*(d:ℝ)*Real.log 2+
        32*(Real.log (2*(d:ℝ))/Real.log 2)*B ∧ t<Real.sqrt s/10 := by
  let T : ℝ := 10^32
  let d : ℕ := 2*10^32
  have hT : 0<T := by norm_num [T]
  have hd : (d:ℝ)=2*T := by norm_num [d,T]
  have hroot : Real.sqrt ((18*T)^2)=18*T := by rw [Real.sqrt_sq (by positivity)]
  have hlo : (2/3:ℝ)≤Real.log 2 := by
    have hh := Real.le_log_one_add_of_nonneg (x := (1:ℝ)) (by norm_num)
    norm_num at hh ⊢
    exact hh
  refine ⟨d,(18*T)^2,T,0,by norm_num [d],by norm_num [BigS,T],hT.le,?_,?_,le_rfl,?_,?_,?_⟩
  · rw [hroot]; linarith
  · rw [hd]
    have hh : 2*T≤2*T/Real.log 2 := by
      apply (le_div_iff₀ log2_pos).mpr
      nlinarith [mul_nonneg hT.le (show 0≤1-Real.log 2 by linarith [log2_bounds.2])]
    linarith
  · exact Real.log_nonneg (by norm_num [T])
  · simp only [mul_zero,add_zero,delta,hd]
    have hp : 0<4*(2*T)-2 := by norm_num [T]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hp).mpr
    have hlog := mul_le_mul_of_nonneg_left hlo (show 0≤32*(2*T) by positivity)
    have hp' := mul_le_mul_of_nonneg_right hlog hp.le
    dsimp [T] at *
    norm_num at *
    nlinarith
  · rw [hroot]; linarith

#print axioms scalar_not_10
end Erdos539Control
