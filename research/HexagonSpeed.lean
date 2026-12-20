import HexagonFrozen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Upper supports for the capped scalar envelope. We never differentiate
the saturation point. The infinite tail is constant in the speed. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Hexagon

theorem support_transport {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn f (Icc l r))
    (h : ∀ x ∈ Ico l r, ∃ g : ℝ → ℝ, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d x ∧
      f x = g x ∧ ∀ y ∈ Icc l r, f y ≤ g y) : f r ≤ f l := by
  apply image_le_of_liminf_slope_right_le_deriv_boundary (B := fun _ => f l)
    (B' := fun _ => 0) hc le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x (f l)).hasDerivWithinAt) _ ⟨hlr, le_rfl⟩
  intro x hx b hb
  obtain ⟨g,d,hd,hg,he,hbound⟩ := h x hx
  have ht := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE x)
  apply Eventually.frequently
  filter_upwards [ht.eventually (gt_mem_nhds (hd.trans_lt hb)), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.2)] with y hy hxy hyr
  change x < y at hxy
  change y < r at hyr
  rw [slope_def_field, he]
  rw [slope_def_field] at hy
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub_right (hbound y ⟨hx.1.trans hxy.le, hyr.le⟩) _) (sub_nonneg.mpr hxy.le)) hy


def near (k a v t : ℝ) := (t / sinh (k*t))^2 * (v * exp (v*(t-a)))
def far (k t : ℝ) := t / sinh (k*t)^2
def cap (k a v t : ℝ) := min (near k a v t) (far k t)
def core (k a v : ℝ) := ∫ t in (0:ℝ)..a, cap k a v t

lemma cap_bound {k a v t : ℝ} (hv : 0 < v) (ht : t ∈ Ioc 0 a) :
    ‖cap k a v t‖ ≤ (t / sinh (k*t))^2 * v := by
  have ht0 := ht.1
  unfold cap near far
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (min_le_left _ _).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hv.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hv.le
      (sub_nonpos.mpr ht.2)))) (sq_nonneg _)

lemma cap_int {k a v : ℝ} (hk : 0 < k) (ha : 0 < a) (hv : 0 < v) :
    IntervalIntegrable (cap k a v) volume 0 a := by
  apply ((tilt_integrable hk ha).mul_const v).mono_fun'
  · unfold cap near far
    exact (by fun_prop : Measurable (fun t : ℝ =>
      min ((t / sinh (k*t))^2 * (v * exp (v*(t-a)))) (t / sinh (k*t)^2))).aestronglyMeasurable
  rw [uIoc_of_le ha.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact cap_bound hv ht

theorem core_cont {k a v : ℝ} (hk : 0 < k) (ha : 0 < a) (hv : 0 < v) :
    ContinuousAt (core k a) v := by
  unfold core
  apply intervalIntegral.continuousAt_of_dominated_interval (F := cap k a)
    _ _ ((tilt_integrable hk ha).mul_const (v+1))
  · apply Eventually.of_forall
    intro t _
    unfold cap near far
    fun_prop
  · filter_upwards [lt_mem_nhds hv] with u hu
    exact (cap_int hk ha hu).def'.aestronglyMeasurable
  · filter_upwards [lt_mem_nhds hv, gt_mem_nhds (show v < v+1 by linarith)] with u hu hu'
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le ha.le] at ht
    exact (cap_bound hu ht).trans (mul_le_mul_of_nonneg_left hu'.le (sq_nonneg _))

lemma cutoff {v a : ℝ} (hv : 1 ≤ v) (ha : 2 ≤ a) :
    ∃ s ∈ Ioc (0:ℝ) a, v*s + log (v*s) = v*a := by
  have hp : 0 < v := by linarith
  have h : 2 ≤ v*a := by nlinarith
  have hc : ContinuousOn (fun w : ℝ => w + log w) (Icc 1 (v*a)) :=
    continuousOn_id.add (continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (by linarith : 1 ≤ v*a) hc
    (show v*a ∈ Icc (1 + log 1) (v*a + log (v*a)) from
      ⟨by rw [log_one]; linarith, le_add_of_nonneg_right (log_nonneg (by linarith))⟩)
  refine ⟨w/v, ⟨div_pos (lt_of_lt_of_le zero_lt_one hw.1) hp,
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact hw.2)⟩, ?_⟩
  rwa [mul_div_cancel₀ _ hp.ne']

lemma switch {v a s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (he : v*s + log (v*s) = v*a) :
    MonotoneOn (fun t : ℝ => v*t * exp (v*(t-a))) (Ici 0) ∧
    v*s * exp (v*(s-a)) = 1 := by
  constructor
  · intro x hx y _ hxy
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxy hv.le)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hv.le))
      (exp_pos _).le (mul_nonneg hv.le (le_trans hx hxy))
  · calc
      _ = exp (log (v*s)) * exp (v*(s-a)) := by rw [exp_log (mul_pos hv hs)]
      _ = 1 := by rw [← exp_add, show log (v*s) + v*(s-a) = 0 by linarith, exp_zero]

lemma factor (k a v t : ℝ) : near k a v t = far k t * (v*t * exp (v*(t-a))) := by
  unfold near far
  rw [div_pow]
  ring

lemma far_int {k s : ℝ} (hk : 2 ≤ k) (hs : 0 < s) :
    IntegrableOn (far k) (Ioi s) := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hs).integrable.mono'
  · unfold far
    exact (by fun_prop : Measurable (fun t : ℝ => t / sinh (k*t)^2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := hs.trans (show s < t from ht)
  have ht' := self_le_sinh_iff.mpr hp.le
  have h : t^2 ≤ sinh (k*t) := by
    apply le_trans _ (sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right hk hp.le))
    rw [sinh_two_mul, sq]
    exact mul_le_mul (by linarith) (ht'.trans (sinh_lt_cosh _).le) hp.le (by linarith)
  change ‖t / sinh (k*t)^2‖ ≤ t ^ (-3:ℝ)
  rw [norm_of_nonneg (by positivity), rpow_neg hp.le, show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,
    rpow_natCast, ← one_div, div_le_div_iff₀ (by have := lt_of_lt_of_le (by positivity : 0 < t^2) h; positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg t) h 2]


def mass (k a v : ℝ) := ∫ t in Ioi (0:ℝ), cap k a v t
def support (k a s v : ℝ) := (∫ t in (0:ℝ)..s, near k a v t) +
    ∫ t in Ioi s, far k t

lemma split {k a v s : ℝ} (hk : 2 ≤ k) (hv : 0 < v) (hs : s ∈ Ioc 0 a) :
    mass k a v = (∫ t in (0:ℝ)..s, cap k a v t) + ∫ t in Ioi s, cap k a v t ∧
    IntegrableOn (cap k a v) (Ioc 0 s) ∧ IntegrableOn (cap k a v) (Ioi s) := by
  have h1 := (cap_int (by linarith : 0 < k) (hs.1.trans_le hs.2) hv).1.mono_set
    (Ioc_subset_Ioc_right hs.2)
  have h2 : IntegrableOn (cap k a v) (Ioi s) := by
    apply (far_int hk hs.1).integrable.mono'
    · unfold cap near far
      exact (by fun_prop : Measurable (fun t : ℝ =>
        min ((t / sinh (k*t))^2 * (v * exp (v*(t-a)))) (t / sinh (k*t)^2))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := hs.1.trans (show s < t from ht)
    unfold cap near far
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact min_le_right _ _
  refine ⟨?_,h1,h2⟩
  unfold mass
  rw [intervalIntegral.integral_of_le hs.1.le, ← setIntegral_union (t := Ioi s)
    (disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h') measurableSet_Ioi h1 h2,
    Ioc_union_Ioi_eq_Ioi hs.1.le]

lemma tail_eq {k a v s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (he : 1 ≤ v*s * exp (v*(s-a))) :
    (∫ t in Ioi s, cap k a v t) = ∫ t in Ioi s, far k t := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp := hs.trans (show s < t from ht)
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (show s < t from ht).le hv.le)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (show s < t from ht).le a) hv.le))
    (exp_pos _).le (mul_pos hv hp).le
  unfold cap
  rw [factor]
  exact min_eq_right (le_mul_of_one_le_right (by unfold far; positivity) (he.trans h))

theorem mass_cont {k a : ℝ} (hk : 2 ≤ k) (ha : 2 ≤ a) :
    ContinuousOn (mass k a) (Ici 1) := by
  have hp : 0 < a := by linarith
  apply (show ContinuousOn (fun v => core k a v + ∫ t in Ioi a, far k t) (Ici 1) from
    fun v hv => ((core_cont (by linarith : 0 < k) hp (lt_of_lt_of_le zero_lt_one hv)).add
      continuousAt_const).continuousWithinAt).congr
  intro v hv
  have hv' := lt_of_lt_of_le zero_lt_one (show 1 ≤ v from hv)
  rw [(split hk hv' (show a ∈ Ioc 0 a from ⟨hp,le_rfl⟩)).1, tail_eq hv' hp
    (by rw [sub_self, mul_zero, exp_zero, mul_one]; change 1 ≤ v at hv; nlinarith)]
  rfl

theorem mass_le_support {k a s v : ℝ} (hk : 2 ≤ k) (hs : s ∈ Ioc 0 a) (hv : 0 < v) :
    mass k a v ≤ support k a s v := by
  obtain ⟨he,hi,hj⟩ := split hk hv hs
  rw [he, support, intervalIntegral.integral_of_le hs.1.le,
    intervalIntegral.integral_of_le hs.1.le]
  have hn : IntegrableOn (near k a v) (Ioc 0 s) :=
    ((tilt_integrable (by linarith : 0 < k) hs.1).mul_continuousOn
      (g := fun t => v * exp (v*(t-a))) (by fun_prop)).1
  exact add_le_add (integral_mono hi hn (fun _ => min_le_left _ _))
    (integral_mono hj (far_int hk hs.1) (fun _ => min_le_right _ _))

theorem mass_touch {k a s v : ℝ} (hk : 2 ≤ k) (hs : s ∈ Ioc 0 a) (hv : 0 < v)
    (he : v*s + log (v*s) = v*a) : mass k a v = support k a s v := by
  obtain ⟨hm,h1⟩ := switch hv hs.1 he
  rw [(split hk hv hs).1, support, tail_eq hv hs.1 h1.ge,
    intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hp := ht.1
  unfold cap
  apply min_eq_left
  rw [factor]
  exact mul_le_of_le_one_right (by unfold far; positivity)
    ((hm hp.le hs.1.le ht.2).trans h1.le)

theorem speed_antitone {k a : ℝ} (hk : 2 ≤ k) (ha : 2 ≤ a) :
    AntitoneOn (mass k a) (Ici 1) := by
  intro l hl r _ hlr
  apply support_transport hlr ((mass_cont hk ha).mono (fun _ hx => le_trans hl hx.1))
  intro v hv
  have hv1 : 1 ≤ v := le_trans hl hv.1
  have hp : 0 < v := by linarith
  obtain ⟨s,hs,he⟩ := cutoff hv1 ha
  obtain ⟨d,hd,hder⟩ := frozen_derivative (by linarith : 0 < k) hp hs.1 (by nlinarith) he
  exact ⟨support k a s, d, hd, hder.add_const (∫ t in Ioi s, far k t),
    mass_touch hk hs hp he, fun u hu => mass_le_support hk hs
      (lt_of_lt_of_le zero_lt_one (le_trans hl hu.1))⟩

/-- The normalized scalar objective, in the original (speed, separation) coordinates. -/
def Q (v R : ℝ) := 2 * π * exp (R / (4*v)) *
  ∫ t in Ioi (0:ℝ), t * min 1 (v*t * exp (v*t-R)) / sinh (π*t)^2

lemma Q_eq {v : ℝ} (hv : 0 < v) (a : ℝ) :
    Q v (v*a) = 2 * π * exp (a/4) * mass π a v := by
  unfold Q mass
  rw [show v*a/(4*v) = a/4 by field_simp]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  simp only [cap]
  rw [factor, show v*t-v*a = v*(t-a) by ring]
  rcases le_total 1 (v*t * exp (v*(t-a))) with h | h
  · rw [min_eq_left h, min_eq_right (le_mul_of_one_le_right (by unfold far; positivity) h)]
    simp [far]
  · rw [min_eq_right h, min_eq_left (mul_le_of_le_one_right (by unfold far; positivity) h)]
    unfold far
    ring

theorem Q_speed {a u v : ℝ} (ha : 2 ≤ a) (hu : 1 ≤ u) (huv : u ≤ v) :
    Q v (v*a) ≤ Q u (u*a) := by
  rw [Q_eq (by linarith : 0 < v), Q_eq (by linarith : 0 < u)]
  exact mul_le_mul_of_nonneg_left
    (speed_antitone Real.two_le_pi ha hu (hu.trans huv) huv)
    (by positivity)

theorem Q_continuous {a : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun v => Q v (v*a)) (Ici 1) := by
  apply (continuousOn_const.mul (mass_cont Real.two_le_pi ha) :
    ContinuousOn (fun v => 2 * π * exp (a/4) * mass π a v) (Ici 1)).congr
  intro v hv
  exact Q_eq (lt_of_lt_of_le zero_lt_one hv) a

theorem eliminate_speed {v R : ℝ} (hv : 1 ≤ v) (hR : 2*v ≤ R) :
    Q v R ≤ Q 1 (R/v) := by
  have hp : 0 < v := by linarith
  have h := Q_speed ((le_div_iff₀ hp).mpr hR) le_rfl hv
  rwa [mul_div_cancel₀ _ hp.ne', one_mul] at h

#print axioms Q_continuous
#print axioms Q_speed
#print axioms eliminate_speed
end Hexagon
