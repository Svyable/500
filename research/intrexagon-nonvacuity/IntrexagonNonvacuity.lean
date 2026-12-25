import Solution
import Obstruction

/-!
# Intrexagon audit: the nontriviality hypothesis is satisfiable

The standard `(2,3)` torus trefoil, parametrized by `[0,1)`, is a `PalomarIntrexagon.Knot`
whose image is `PalomarIntrexagon.torusTrefoil false`, and it is not an unknot in the
Challenge's sense.  So `universal_intrexagon` and its sixteen corollaries are not vacuous.

Credit: the knot distinction is `Tame.Direct.obstruction` from Aiden et al.'s Intrexagon source
(a covering-space argument: a nonabelian three-sheeted cover of the complement).
-/

namespace IntrexagonAudit
open Set PalomarIntrexagon Real

noncomputable section

/-- The `(2,3)` torus trefoil at angle `t`. -/
def trefoilPoint (t : ℝ) : Space :=
  !₂[(2+Real.cos (3*t))*Real.cos (2*t), (2+Real.cos (3*t))*Real.sin (2*t), Real.sin (3*t)]

lemma trefoilPoint_periodic : Function.Periodic trefoilPoint (2*π) := by
  intro t
  have h3 : 3*(t+2*π) = 3*t + (3:ℕ)*(2*π) := by push_cast; ring
  have h2 : 2*(t+2*π) = 2*t + (2:ℕ)*(2*π) := by push_cast; ring
  simp only [trefoilPoint, h3, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma trefoilPoint_continuous : Continuous trefoilPoint := by
  unfold trefoilPoint
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- Equality of angles modulo `2π` from equal cosine and sine. -/
lemma exists_int_of_cos_sin {a b : ℝ} (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    ∃ k : ℤ, a - b = k * (2*π) := by
  have : (a : Real.Angle) = b := Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using hs)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp this
  exact ⟨k, by rw [hk]; ring⟩

lemma trefoilPoint_injOn : InjOn trefoilPoint (Ico 0 (2*π)) := by
  intro a ha b hb e
  have e0 := congrArg (fun p : Space => p 0) e
  have e1 := congrArg (fun p : Space => p 1) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp [trefoilPoint] at e0 e1 e2
  have ca := Real.cos_le_one (3*a); have cb := Real.cos_le_one (3*b)
  have ca' := Real.neg_one_le_cos (3*a); have cb' := Real.neg_one_le_cos (3*b)
  have sq : (2+Real.cos (3*a))^2 = (2+Real.cos (3*b))^2 := by
    have pa := Real.sin_sq_add_cos_sq (2*a); have pb := Real.sin_sq_add_cos_sq (2*b)
    have ha' : (2+Real.cos (3*a))^2 = ((2+Real.cos (3*a))*Real.cos (2*a))^2
        + ((2+Real.cos (3*a))*Real.sin (2*a))^2 := by
      linear_combination (-(2+Real.cos (3*a))^2) * pa
    have hb' : (2+Real.cos (3*b))^2 = ((2+Real.cos (3*b))*Real.cos (2*b))^2
        + ((2+Real.cos (3*b))*Real.sin (2*b))^2 := by
      linear_combination (-(2+Real.cos (3*b))^2) * pb
    rw [ha', hb', e0, e1]
  have c3 : Real.cos (3*a) = Real.cos (3*b) := by nlinarith
  have rpos : 0 < 2 + Real.cos (3*a) := by linarith
  have c2 : Real.cos (2*a) = Real.cos (2*b) := by
    rw [← c3] at e0; exact mul_left_cancel₀ rpos.ne' e0
  have s2 : Real.sin (2*a) = Real.sin (2*b) := by
    rw [← c3] at e1; exact mul_left_cancel₀ rpos.ne' e1
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin c2 s2
  obtain ⟨m, hm⟩ := exists_int_of_cos_sin c3 e2
  have pi_pos := Real.pi_pos
  have hab : a - b = k * π := by nlinarith
  have hk1 : (k:ℝ) * π < 2 * π := by linarith [ha.1, ha.2, hb.1, hb.2]
  have hk2 : -2 * π < (k:ℝ) * π := by linarith [ha.1, ha.2, hb.1, hb.2]
  have hk1' : (k:ℝ) < 2 := by nlinarith
  have hk2' : (-2:ℝ) < k := by nlinarith
  have km : ((3*k : ℤ):ℝ) = ((2*m : ℤ):ℝ) := by
    push_cast
    have : 3 * (a - b) = m * (2*π) := by linarith
    nlinarith
  have km' : 3*k = 2*m := by exact_mod_cast km
  have k2 : k < 2 := by exact_mod_cast hk1'
  have k3 : -2 < k := by exact_mod_cast hk2'
  have k0 : k = 0 := by omega
  subst k0
  simp at hab
  linarith

/-- The `(2,3)` torus trefoil as a Challenge knot, parametrized by `[0,1)`. -/
def trefoilKnot : Knot where
  curve := fun s => trefoilPoint (2*π*s)
  periodic := by
    intro s
    simp only [mul_add, mul_one]
    exact trefoilPoint_periodic _
  continuous := trefoilPoint_continuous.comp (continuous_const.mul continuous_id)
  embedded := by
    intro s hs t ht e
    have pi_pos := Real.pi_pos
    have := trefoilPoint_injOn
      (show 2*π*s ∈ Ico 0 (2*π) from ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
      (show 2*π*t ∈ Ico 0 (2*π) from ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) e
    have h2 : (2*π) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 this

theorem range_trefoilKnot : range trefoilKnot.curve = torusTrefoil false := by
  ext x
  simp only [mem_range, torusTrefoil, trefoilKnot, trefoilPoint, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨2*π*s, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / (2*π), ?_⟩
    have : 2*π*(t/(2*π)) = t := by field_simp
    rw [this]

/-- The torus trefoil knot is not an unknot (Challenge definitions). -/
theorem trefoilKnot_nontrivial : ¬ IsUnknot (range trefoilKnot.curve) := by
  rintro ⟨H, -, -, -, h1⟩
  rw [range_trefoilKnot] at h1
  exact Tame.Direct.obstruction false ⟨H ⟨1, by constructor <;> norm_num⟩, h1⟩

/-- Non-vacuity: the hypothesis of `universal_intrexagon` is satisfiable. -/
theorem nontrivial_knot_exists : ∃ K : Knot, ¬ IsUnknot (range K.curve) :=
  ⟨trefoilKnot, trefoilKnot_nontrivial⟩

/-- Both chiralities of the standard torus trefoil are distinct from the round circle
under ambient isotopy. -/
theorem torusTrefoil_not_unknot (m : Bool) : ¬ IsUnknot (torusTrefoil m) := by
  rintro ⟨H, -, -, -, h1⟩
  exact Tame.Direct.obstruction m ⟨H ⟨1, by constructor <;> norm_num⟩, h1⟩

/-- The headline theorem applied to a concrete knot. -/
theorem trefoilKnot_hexagon : HasTrefoilHexagon trefoilKnot :=
  universal_intrexagon trefoilKnot trefoilKnot_nontrivial

end
end IntrexagonAudit

#print axioms IntrexagonAudit.nontrivial_knot_exists
#print axioms IntrexagonAudit.torusTrefoil_not_unknot
#print axioms IntrexagonAudit.trefoilKnot_hexagon
