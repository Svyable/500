import Phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp

namespace Phase
open Real
noncomputable section
set_option maxHeartbeats 800000

variable {r x y : ℝ}

def angle (r x : ℝ) := arctan (x / r)

lemma difference (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    angle r y - angle r x = arctan (r * (y-x) / (r^2+x*y)) := by
  have h : y/r * (-(x/r)) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (by positivity))) zero_lt_one
  unfold angle
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add h]
  congr 1
  have u : 0 < 1 - y/r * (-(x/r)) := by linarith
  have v : 0 < r^2+x*y := by positivity
  field_simp <;> ring

lemma smallAngle (hr : 0 < r) : r ≤ arctan r * (1+r^2) := by
  have a := Real.sin_le (arctan_nonneg.mpr hr.le)
  rw [sin_arctan] at a
  apply (div_le_iff₀ (by positivity : 0 < 1+r^2)).mp
  apply le_trans _ a
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+r^2), sq_nonneg (√(1+r^2)-1)]

lemma complement (hr : 0 < r) (hx : 0 < x) :
    π/2 - angle r x = arctan (r/x) := by
  unfold angle
  rw [← arctan_inv_of_pos (by positivity : 0 < x/r), inv_div]

def deficit (P : Arm) (i : ℕ) :=
  1 - (if i = 0 then 1 else P.b (i-1))

lemma progress {P : Arm} {m : ℕ} (hr : 0 < r) (h : Rigid P (r^2) m)
    (i : ℕ) (hi : i ≤ m) :
    0 ≤ deficit P i ∧ (i:ℝ) * arctan r ≤ angle r (deficit P i) := by
  induction i with
  | zero => simp [deficit,angle]
  | succ i ih =>
    obtain ⟨hx,ha⟩ := ih (by omega)
    let x := deficit P i
    let y := deficit P (i+1)
    have by' : P.b i = 1-y := by simp [y,deficit]
    have u : 1+x+r^2 < P.a i := by
      unfold x deficit
      linarith [h i (by omega)]
    have a := P.unit i
    rw [by'] at a
    have e : x + r^2 < y := by
      nlinarith only [a,u,sq_nonneg (P.a i - 1),sq_nonneg y]
    have hy : 0 ≤ y := by change 0 ≤ x at hx; nlinarith
    have z : r^2+x*y < y-x := by
      change 0 ≤ x at hx
      nlinarith only [a,u,sq_nonneg (P.a i - 1 - y),
        mul_nonneg hy (show 0 ≤ P.a i - 1 - x by nlinarith)]
    have b : arctan r ≤ angle r y - angle r x := by
      rw [difference hr hx hy]
      apply arctan_mono
      apply (le_div_iff₀ (by change 0 ≤ x at hx; positivity : 0 < r^2+x*y)).mpr
      exact mul_le_mul_of_nonneg_left z.le hr.le
    refine ⟨hy,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    change (i:ℝ) * arctan r ≤ angle r x at ha
    change _ ≤ angle r y
    linarith only [ha,b]

theorem angularUpper (hr : 0 < r) (hs : r ≤ 1/16) {m : ℕ} (h : Hard (r^2) m) :
    (m:ℝ)*r < π/2 := by
  obtain ⟨P,k⟩ := necessity (sq_nonneg r) h
  have b := (progress hr k m le_rfl).2
  have q : deficit P m ≤ 1 := by
    unfold deficit
    split
    · norm_num
    · linarith [(P.pos (m-1)).2]
  have c : angle r (deficit P m) ≤ angle r 1 :=
    arctan_mono (div_le_div_of_nonneg_right q hr.le)
  have t := complement hr (show (0:ℝ) < 1 by norm_num)
  rw [div_one] at t
  have a : ((m:ℝ)+1)*arctan r ≤ π/2 := by linarith only [b,c,t]
  have z : π/2*r < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hr.le]
  linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1+r^2),
    mul_le_mul_of_nonneg_left (smallAngle hr) (by positivity : 0 ≤ (m:ℝ)+1),
    mul_lt_mul_of_pos_right z hr]

end
end Phase
