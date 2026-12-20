import HexagonSharp
import Mathlib.MeasureTheory.Group.Integral

/-! Lift the sharp normalized bound to all measurable scalar defects.
The kernel takes value zero at the origin by real division in Lean.
Only the attaining envelope needs symmetry. -/
open Real Set MeasureTheory
noncomputable section
namespace Hexagon

def envelope (K v R t : ℝ) :=
  K * min (v*|t|) (v^2 * |t|^2 * exp (v*|t|-R))

def weighted (g : ℝ → ℝ) (t : ℝ) := π * g t / sinh (π*t)^2

lemma weight_eq {v : ℝ} (hv : 0 < v) (K a t : ℝ) :
    weighted (envelope K v (v*a)) t = (π*K*v) * cap π a v |t| := by
  have h : sinh (π*t)^2 = sinh (π*|t|)^2 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, mul_neg, sinh_neg, neg_sq]
  unfold weighted envelope cap
  rw [h, factor, show v*|t|-v*a = v*(|t|-a) by ring]
  have ht := abs_nonneg t
  have hf : 0 ≤ far π |t| := by unfold far; positivity
  have H : v^2 * |t|^2 * exp (v*(|t|-a)) = v*|t| * (v*|t| * exp (v*(|t|-a))) := by ring
  rw [H]
  rcases le_total 1 (v*|t| * exp (v*(|t|-a))) with hh | hh
  · rw [min_eq_left (le_mul_of_one_le_right (mul_nonneg hv.le ht) hh),
        min_eq_right (le_mul_of_one_le_right hf hh)]
    unfold far
    ring
  · rw [min_eq_right (mul_le_of_le_one_right (mul_nonneg hv.le ht) hh),
        min_eq_left (mul_le_of_le_one_right hf hh)]
    unfold far
    ring

lemma reflect_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hz : f 0 = 0) :
    Integrable (fun t : ℝ => f |t|) ∧
    (∫ t : ℝ, f |t|) = 2 * ∫ t in Ioi (0:ℝ), f t := by
  let p := (Ioi (0:ℝ)).indicator f
  have hp : Integrable p := hf.integrable_indicator measurableSet_Ioi
  have he : (fun t : ℝ => f |t|) = fun t => p t + p (-t) := by
    funext t
    rcases lt_trichotomy 0 t with h | h | h
    · simp [p, h, abs_of_pos h, not_lt.mpr (neg_nonpos.mpr h.le)]
    · subst t; simp [p, hz]
    · simp [p, h.not_gt, abs_of_neg h, neg_pos.mpr h]
  rw [he]
  refine ⟨hp.add hp.comp_neg, ?_⟩
  rw [integral_add hp hp.comp_neg, integral_neg_eq_self, ← two_mul]
  unfold p
  rw [integral_indicator measurableSet_Ioi]

lemma envelope_exact {v R : ℝ} (hv : 1 ≤ v) (hR : 2*v ≤ R) (K : ℝ) :
    Integrable (weighted (envelope K v R)) ∧
    (∫ t, weighted (envelope K v R) t) = Q v R * (K*v*exp (-(R/(4*v)))) := by
  have hp : 0 < v := by linarith
  obtain ⟨a,ha,rfl⟩ : ∃ a, 2 ≤ a ∧ R = v*a :=
    ⟨R/v, (le_div_iff₀ hp).mpr hR, (mul_div_cancel₀ _ hp.ne').symm⟩
  have h : 0 < a := by linarith
  obtain ⟨_, hi, hj⟩ := split two_le_pi hp (show a ∈ Ioc 0 a from ⟨h,le_rfl⟩)
  have hi' := hi.union hj
  rw [Ioc_union_Ioi_eq_Ioi h.le] at hi'
  obtain ⟨hint, he⟩ := reflect_integral hi' (by simp [cap, near, far])
  rw [show weighted (envelope K v (v*a)) = fun t => (π*K*v) * cap π a v |t| from
    funext (weight_eq hp K a)]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, he, Q_eq hp, show v*a/(4*v) = a/4 by field_simp]
  change π*K*v * (2 * mass π a v) = _
  rw [exp_neg]
  field_simp

def Admissible (C : ℝ) : Prop :=
  ∀ (K v R : ℝ) (g : ℝ → ℝ), 0 ≤ K → 1 ≤ v → 2*v ≤ R →
    Measurable g → (∀ t, 0 ≤ g t) → (∀ t, g t ≤ envelope K v R t) →
    Integrable (weighted g) ∧
      (∫ t, weighted g t) ≤ C * (K*v*exp (-(R/(4*v))))

theorem sharp_defect : IsLeast {C : ℝ | Admissible C} (Q 1 2) := by
  constructor
  · intro K v R g hK hv hR hm hg hu
    obtain ⟨hi,he⟩ := envelope_exact hv hR K
    have hb (t : ℝ) : weighted g t ≤ weighted (envelope K v R) t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu t) pi_pos.le) (sq_nonneg _)
    have hint : Integrable (weighted g) := by
      apply hi.mono'
      · unfold weighted
        exact (by fun_prop : Measurable (fun t => π * g t / sinh (π*t)^2)).aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro t
      have hn : 0 ≤ weighted g t := div_nonneg (mul_nonneg pi_pos.le (hg t)) (sq_nonneg _)
      rw [norm_of_nonneg hn]
      exact hb t
    refine ⟨hint, (integral_mono hint hi hb).trans ?_⟩
    rw [he]
    exact mul_le_mul_of_nonneg_right (scalar_constant_optimal hv hR)
      (mul_nonneg (mul_nonneg hK (by linarith)) (exp_pos _).le)
  · intro C hc
    have hm : Measurable (envelope 1 1 2) := by
      apply Continuous.measurable
      unfold envelope
      fun_prop
    have h := (hc 1 1 2 (envelope 1 1 2) zero_le_one le_rfl (by norm_num)
      hm (by intro t; unfold envelope; positivity) (fun _ => le_rfl)).2
    rw [(envelope_exact (v := 1) (R := 2) le_rfl (by norm_num) 1).2] at h
    exact le_of_mul_le_mul_right h (by positivity)

#print axioms sharp_defect
end Hexagon
