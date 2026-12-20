import HexagonSpeed

/-! Sharp scalar envelope in the normalization of HEXAGON-SCALAR-EXTREMAL.md.
The separation derivative is computed on a touching support. Its cutoff stays
fixed while the comparison parameter varies. No differentiability of the
moving cutoff or of the minimum is assumed. -/

open Real Set MeasureTheory
noncomputable section
namespace Hexagon

lemma cap_integrable {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (cap π a 1) (Ioi 0) := by
  have hp : 0 < a := by linarith
  obtain ⟨_, h, g⟩ := split two_le_pi zero_lt_one (show a ∈ Ioc 0 a from ⟨hp, le_rfl⟩)
  simpa only [Ioc_union_Ioi_eq_Ioi hp.le] using h.union g

theorem separation_continuous : ContinuousOn (fun a => mass π a 1) (Ici 2) := by
  apply continuousOn_of_dominated (F := fun a => cap π a 1) _ _
    (cap_integrable (le_refl 2)).integrable
  · exact Filter.Eventually.of_forall fun t => by unfold cap near far; fun_prop
  · exact fun a ha => (cap_integrable ha).integrable.aestronglyMeasurable
  · intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 2 ≤ a at ha
    unfold cap near far
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact min_le_min (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by linarith : 1 * (t-a) ≤ 1 * (t-2))) zero_le_one) (sq_nonneg _)) le_rfl

/-- Extend the support comparison even to separations smaller than the chosen cut. -/
lemma upper {s y : ℝ} (hs : 0 < s) (hy : 2 ≤ y) :
    mass π y 1 ≤ support π y s 1 := by
  have hi := cap_integrable hy
  have hl := hi.mono_set (show Ioc 0 s ⊆ Ioi 0 from fun _ hx => hx.1)
  have hr := hi.mono_set (Ioi_subset_Ioi hs.le)
  have hn : IntegrableOn (near π y 1) (Ioc 0 s) :=
    ((tilt_integrable pi_pos hs).mul_continuousOn
      (g := fun t => 1 * exp (1*(t-y))) (by fun_prop)).1
  unfold mass support
  rw [intervalIntegral.integral_of_le hs.le, ← Ioc_union_Ioi_eq_Ioi hs.le,
    setIntegral_union (t := Ioi s) (disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h')
      measurableSet_Ioi hl hr]
  exact add_le_add (integral_mono hl hn (fun _ => min_le_left _ _))
    (integral_mono hr (far_int two_le_pi hs) (fun _ => min_le_right _ _))

/-- A single exponential bounds the whole saturated tail relative to the cut. -/
lemma decay {s t : ℝ} (hs : 1 ≤ s) (ht : s ≤ t) :
    far π t ≤ far π s * exp s * exp (-t) := by
  have hp : 0 < s := by linarith
  have hsp := sinh_pos_iff.mpr (mul_pos pi_pos hp)
  have hu := sub_nonneg.mpr ht
  have h : exp (t-s) * sinh (π*s) ≤ sinh (π*t) := by
    calc
      _ ≤ exp (π*(t-s)) * sinh (π*s) :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr
          (le_mul_of_one_le_left hu (by linarith [two_le_pi]))) hsp.le
      _ ≤ sinh (π*s + π*(t-s)) := by
        rw [← cosh_add_sinh, sinh_add]
        nlinarith [mul_le_mul_of_nonneg_right (sinh_lt_cosh (π*s)).le
          (sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le hu))]
      _ = _ := by ring_nf
  have ht' : t ≤ s * exp (t-s) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (t-s)) hp.le]
  unfold far
  rw [mul_assoc, ← exp_add, show s + -t = -(t-s) by ring, exp_neg, ← div_eq_mul_inv,
    div_div]
  have htp := sinh_pos_iff.mpr (mul_pos pi_pos (hp.trans_le ht))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (s * exp (t-s)) * (sinh (π*s)^2 * exp (t-s)) :=
      mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = s * (exp (t-s) * sinh (π*s))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hp.le

def A (a s : ℝ) := ∫ t in (0:ℝ)..s, near π a 1 t
def B (s : ℝ) := ∫ t in Ioi s, far π t

lemma tail_bound {s : ℝ} (hs : 1 ≤ s) : B s ≤ far π s := by
  have hp : 0 < s := by linarith
  calc
    _ ≤ ∫ t in Ioi s, far π s * exp s * exp (-t) := by
      apply integral_mono_ae (far_int two_le_pi hp).integrable
        ((integrableOn_exp_neg_Ioi s).integrable.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact decay hs (show s < t from ht).le
    _ = far π s := by
      rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← exp_add, add_neg_cancel,
        exp_zero, mul_one]

lemma near_bound {s a : ℝ} (hs : 1 ≤ s)
    (he : 1*s + log (1*s) = 1*a) : far π s ≤ 2 * A a s := by
  have hp : 0 < s := by linarith
  have hc : near π a 1 s = far π s := by
    rw [factor, (switch zero_lt_one hp he).2, mul_one]
  have hn : IntervalIntegrable (near π a 1) volume 0 s :=
    (tilt_integrable pi_pos hp).mul_continuousOn
      (g := fun t => 1 * exp (1*(t-a))) (by fun_prop)
  have h : near π a 1 s * exp (-s) * (exp s - 1) ≤ A a s := by
    have hi : (∫ t in (0:ℝ)..s, exp t) = exp s - 1 := by rw [integral_exp, exp_zero]
    rw [← hi, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hp.le
      ((continuous_exp.intervalIntegrable _ _).const_mul _) hn
    intro t ht
    calc
      _ = (s / sinh (π*s))^2 * (1 * exp (1*(t-a))) := by
        unfold near
        simp only [one_mul, mul_assoc, ← exp_add]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (tilt_anti pi_pos ht.1 hp ht.2.le) (by positivity)
  have h2 : exp (-s) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp s]
  rw [hc, mul_sub, mul_one, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h
  have hf : 0 ≤ far π s := by unfold far; positivity
  linarith [mul_le_mul_of_nonneg_left h2 hf]


lemma support_eq (a s y : ℝ) :
    support π y s 1 = exp (a-y) * A a s + B s := by
  unfold support A B
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [near, one_mul]
  rw [mul_left_comm (exp (a-y)), ← exp_add, show a-y+(t-a) = t-y by ring]

lemma support_derivative {a s : ℝ} (hs : 1 ≤ s)
    (he : 1*s + log (1*s) = 1*a) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun y => exp (y/4) * support π y s 1) d a := by
  have h1 := near_bound hs he
  have h2 := tail_bound hs
  have hp : 0 < s := by linarith
  have hf : 0 ≤ far π s := by unfold far; positivity
  have hd := (((hasDerivAt_id' a).div_const 4).exp).mul
    (((((hasDerivAt_id' a).const_sub a).exp).mul_const (A a s)).add_const (B s))
  simp only [sub_self, exp_zero, one_mul] at hd
  simp_rw [support_eq a s]
  refine ⟨_, ?_, hd⟩
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos (a/4)).le
    (show B s - 3 * A a s ≤ 0 by linarith)]


theorem separation_antitone : AntitoneOn (Q 1) (Ici 2) := by
  intro l hl r _ hlr
  have h : exp (r/4) * mass π r 1 ≤ exp (l/4) * mass π l 1 := by
    apply support_transport (f := fun x => exp (x/4) * mass π x 1) hlr
      ((show Continuous (fun x : ℝ => exp (x/4)) by fun_prop).continuousOn.mul
        (separation_continuous.mono fun _ hx => le_trans hl hx.1))
    intro x hx
    have hx2 : 2 ≤ x := le_trans hl hx.1
    obtain ⟨s,hs,he⟩ := cutoff (le_refl 1) hx2
    have hs1 : 1 ≤ s := by
      have hb := log_le_sub_one_of_pos hs.1
      simp only [one_mul] at he
      linarith
    obtain ⟨d,hd,hder⟩ := support_derivative hs1 he
    refine ⟨fun y => exp (y/4) * support π y s 1, d, hd, hder, ?_, ?_⟩
    · rw [mass_touch two_le_pi hs zero_lt_one he]
    · intro y hy
      exact mul_le_mul_of_nonneg_left (upper hs.1 (le_trans hl hy.1)) (exp_pos _).le
  have hq (x : ℝ) : Q 1 x = 2 * π * (exp (x/4) * mass π x 1) := by
    simpa only [one_mul, mul_assoc] using Q_eq zero_lt_one x
  rw [hq, hq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem scalar_constant_optimal {v R : ℝ} (hv : 1 ≤ v) (hR : 2*v ≤ R) :
    Q v R ≤ Q 1 2 := by
  have h : 2 ≤ R/v := (le_div_iff₀ (by linarith : 0 < v)).mpr hR
  exact (eliminate_speed hv hR).trans (separation_antitone (mem_Ici.mpr le_rfl) h h)

theorem scalar_constant_isLeast :
    IsLeast {C : ℝ | ∀ v R : ℝ, 1 ≤ v → 2*v ≤ R → Q v R ≤ C} (Q 1 2) := by
  constructor
  · exact fun _ _ hv hR => scalar_constant_optimal hv hR
  · exact fun _ h => h 1 2 le_rfl (by norm_num)

#print axioms separation_antitone
#print axioms scalar_constant_optimal
#print axioms scalar_constant_isLeast
end Hexagon
