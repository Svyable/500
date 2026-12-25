/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Actual normalized terminal branch from alternating half-line Volterra
iterates. Credits Long Paper I §6 and Corey Leander's factorial estimate.
-/
module
public import VolterraRay

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open MeasureTheory Set Filter NormedSpace
open scoped Topology Interval

/-- The weighted moment can be re-anchored anywhere at finite distance. -/
theorem moment_reanchor {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (b : ℝ) :
    IntegrableOn (momentDensity Q b) (Ioi b) := by
  have h1 := integrable_ray_all (momentDensity_continuous hQ a) hm b
  have h2 := integrable_ray_all hQ (moment_implies_integrable hQ hm) b
  have he : momentDensity Q b = fun s => momentDensity Q a s + (a-b) * |Q s| := by
    funext s
    unfold momentDensity
    ring
  rw [he]
  exact h1.add (h2.abs.const_mul (a-b))

/-- A continuous input need only be bounded on each finite-start ray.
The weights and bounds may depend on the starting point. -/
def BoundedOnRays (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ a, |f s| ≤ C

theorem bounded_one : BoundedOnRays (fun _ => (1 : ℝ)) :=
  fun _ => ⟨1,zero_le_one,fun _ _ => by norm_num⟩

noncomputable def responseTerm (Q f : ℝ → ℝ) (n : Nat) (u : ℝ) : ℝ :=
  (-1 : ℝ)^n * rayIterate Q f n u

noncomputable def rayResponse (Q f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' n, responseTerm Q f n u

theorem responseTerm_zero (Q f : ℝ → ℝ) (u : ℝ) : responseTerm Q f 0 u = f u := by
  simp [responseTerm,rayIterate]

theorem factorial_series (M : ℝ) :
    HasSum (fun n : Nat => M^n/(n.factorial : ℝ)) (Real.exp M) := by
  rw [Real.exp_eq_exp_ℝ]
  exact expSeries_div_hasSum_exp M

theorem responseTerm_continuous {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f)
    {a : ℝ} (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hb : BoundedOnRays f)
    (n : Nat) : Continuous (responseTerm Q f n) := by
  obtain ⟨C,_,hC⟩ := hb a
  exact continuous_const.mul ((ray_iterate_factorial hQ hf hm hC n).1)

theorem responseTerm_bound {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a C : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb : ∀ s ≥ a, |f s| ≤ C) (n : Nat) {u : ℝ} (hu : a ≤ u) :
    ‖responseTerm Q f n u‖ ≤ C * ((rayMoment Q a u)^n/(n.factorial : ℝ)) := by
  have h := (ray_iterate_factorial hQ hf hm hb n).2 u hu
  simpa [responseTerm, Real.norm_eq_abs, abs_mul, abs_pow, mul_div_assoc] using h

theorem responseTerm_uniform {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a C : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hC : 0 ≤ C) (hb : ∀ s ≥ a, |f s| ≤ C) (n : Nat) {u : ℝ}
    (hu : a ≤ u) : ‖responseTerm Q f n u‖ ≤ C * ((rayMoment Q a a)^n/(n.factorial : ℝ)) := by
  have hp (s : ℝ) (hs : a ≤ s) : 0 ≤ momentDensity Q a s :=
    mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _)
  exact (responseTerm_bound hQ hf hm hb n hu).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (rayTail_nonneg hp hu)
        (rayTail_le (momentDensity_continuous hQ a) hm hp hu) _) (by positivity)) hC)

theorem responseTerm_summable {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hb : BoundedOnRays f) (u : ℝ) :
    Summable (fun n => responseTerm Q f n u) := by
  obtain ⟨C,_,hC⟩ := hb u
  exact Summable.of_norm_bounded ((factorial_series (rayMoment Q u u)).summable.mul_left C)
    (fun n => responseTerm_bound hQ hf (moment_reanchor hQ hm u) hC n le_rfl)

theorem rayResponse_continuous {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hb : BoundedOnRays f) :
    Continuous (rayResponse Q f) := by
  have hcont (b : ℝ) : ContinuousOn (rayResponse Q f) (Ici b) := by
    obtain ⟨C,hC,hcb⟩ := hb b
    exact continuousOn_tsum (fun n => (responseTerm_continuous hQ hf hm hb n).continuousOn)
      ((factorial_series (rayMoment Q b b)).summable.mul_left C)
      (fun n u hu => responseTerm_uniform hQ hf (moment_reanchor hQ hm b) hC hcb n hu)
  rw [continuous_iff_continuousAt]
  intro u
  exact (hcont (u-1)).continuousAt (Ici_mem_nhds (by linarith))

/-- Actual function-space resolvent bound; no abstract norm premise. -/
theorem rayResponse_bound {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a C : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a))
    (hb : ∀ s ≥ a, |f s| ≤ C) {u : ℝ} (hu : a ≤ u) :
    ‖rayResponse Q f u‖ ≤ C * Real.exp (rayMoment Q a u) := by
  have hs := (factorial_series (rayMoment Q a u)).mul_left C
  have hbound := fun n => responseTerm_bound hQ hf hm hb n hu
  have hn : Summable (fun n => ‖responseTerm Q f n u‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hs.summable
  unfold rayResponse
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hbound hs.summable).trans_eq hs.tsum_eq)

theorem rayResponse_bounded {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hb : BoundedOnRays f) :
    BoundedOnRays (rayResponse Q f) := by
  intro b
  obtain ⟨C,hC,hcb⟩ := hb b
  let hMb := moment_reanchor hQ hm b
  have hp (s : ℝ) (hs : b ≤ s) : 0 ≤ momentDensity Q b s :=
    mul_nonneg (sub_nonneg.mpr hs) (abs_nonneg _)
  refine ⟨C * Real.exp (rayMoment Q b b),mul_nonneg hC (Real.exp_pos _).le,?_⟩
  intro u hu
  rw [← Real.norm_eq_abs]
  exact (rayResponse_bound hQ hf hMb hcb hu).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (rayTail_le (momentDensity_continuous hQ b) hMb hp hu)) hC)

theorem responseTerm_shift (Q f : ℝ → ℝ) (n : Nat) (u : ℝ) :
    rayVolterra Q (responseTerm Q f n) u = -responseTerm Q f (n+1) u := by
  unfold rayVolterra
  change (∫ s in Ioi u, (s-u)*Q s*((-1 : ℝ)^n * rayIterate Q f n s))
    = -((-1 : ℝ)^(n+1)*rayVolterra Q (rayIterate Q f n) u)
  have he : (fun s : ℝ => (s-u)*Q s*((-1 : ℝ)^n*rayIterate Q f n s))
      = (fun s => (-1 : ℝ)^n*((s-u)*Q s*rayIterate Q f n s)) := by
    funext s
    ring
  rw [he,integral_const_mul]
  unfold rayVolterra
  rw [pow_succ]
  ring

/-- Actual constructed solution of every bounded continuous forcing,
using dominated HasSum-integral interchange on the improper ray. -/
theorem rayResponse_volterra {Q f : ℝ → ℝ} (hQ : Continuous Q) (hf : Continuous f) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (hb : BoundedOnRays f) (u : ℝ) :
    rayResponse Q f u + rayVolterra Q (rayResponse Q f) u = f u := by
  obtain ⟨C,hC,hcb⟩ := hb u
  let m := momentDensity Q u
  let A : Nat → ℝ := fun n => C * ((rayMoment Q u u)^n/(n.factorial : ℝ))
  let k : ℝ → ℝ := fun s => (s-u)*Q s
  let G : Nat → ℝ → ℝ := fun n s => k s*responseTerm Q f n s
  let B : Nat → ℝ → ℝ := fun n s => m s*A n
  have hMu := moment_reanchor hQ hm u
  have hAs : HasSum A (C * Real.exp (rayMoment Q u u)) := (factorial_series _).mul_left C
  have hG (n : Nat) : Continuous (G n) :=
    ((continuous_id.sub continuous_const).mul hQ).mul (responseTerm_continuous hQ hf hm hb n)
  have hmeas (n : Nat) : AEStronglyMeasurable (G n) (volume.restrict (Ioi u)) :=
    (hG n).aestronglyMeasurable
  have hdom (n : Nat) : ∀ᵐ s ∂volume.restrict (Ioi u), ‖G n s‖ ≤ B n s := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ (fun s hs => by
      change ‖(s-u)*Q s*responseTerm Q f n s‖ ≤ (s-u) * |Q s| * A n
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.le)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using responseTerm_uniform hQ hf hMu hC hcb n hs.le)
        (mul_nonneg (sub_nonneg.mpr hs.le) (abs_nonneg _)))
  have hBs : ∀ᵐ s ∂volume.restrict (Ioi u), Summable (fun n => B n s) :=
    Eventually.of_forall (fun s => hAs.summable.mul_left (m s))
  have hBi : Integrable (fun s => ∑' n, B n s) (volume.restrict (Ioi u)) := by
    have he : (fun s => ∑' n, B n s) = fun s => m s * (C * Real.exp (rayMoment Q u u)) :=
      funext (fun s => (hAs.mul_left (m s)).tsum_eq)
    rw [he]
    exact hMu.mul_const _
  have hlim : ∀ᵐ s ∂volume.restrict (Ioi u),
      HasSum (fun n => G n s) (k s*rayResponse Q f s) :=
    Eventually.of_forall (fun s => (responseTerm_summable hQ hf hm hb s).hasSum.mul_left (k s))
  have hsum : HasSum (fun n => rayVolterra Q (responseTerm Q f n) u)
      (rayVolterra Q (rayResponse Q f) u) :=
    hasSum_integral_of_dominated_convergence B hmeas hdom hBs hBi hlim
  simp_rw [responseTerm_shift] at hsum
  have hsplit : f u + (∑' n, responseTerm Q f (n+1) u) = rayResponse Q f u := by
    simpa only [Finset.sum_range_one, responseTerm_zero, rayResponse] using
      (responseTerm_summable hQ hf hm hb u).sum_add_tsum_nat_add 1
  rw [← hsum.tsum_eq,tsum_neg,← hsplit]
  ring

noncomputable def terminalTerm (Q : ℝ → ℝ) (n : Nat) (u : ℝ) : ℝ :=
  responseTerm Q (fun _ => 1) n u

noncomputable def terminalSolution (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  rayResponse Q (fun _ => 1) u

theorem terminalTerm_zero (Q : ℝ → ℝ) (u : ℝ) : terminalTerm Q 0 u = 1 :=
  responseTerm_zero Q _ u

theorem terminalTerm_bound {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (n : Nat) {u : ℝ}
    (hu : a ≤ u) : ‖terminalTerm Q n u‖ ≤ (rayMoment Q a u)^n/(n.factorial : ℝ) := by
  simpa only [terminalTerm,one_mul] using responseTerm_bound hQ continuous_const hm
    (C := 1) (fun _ _ => by norm_num) n hu

theorem terminalTerm_summable {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (u : ℝ) :
    Summable (fun n => terminalTerm Q n u) :=
  responseTerm_summable hQ continuous_const hm bounded_one u

theorem terminalSolution_continuous {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) : Continuous (terminalSolution Q) :=
  rayResponse_continuous hQ continuous_const hm bounded_one

theorem terminalSolution_bound {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) {u : ℝ} (hu : a ≤ u) :
    ‖terminalSolution Q u‖ ≤ Real.exp (rayMoment Q a u) := by
  simpa only [terminalSolution,one_mul] using rayResponse_bound hQ continuous_const hm
    (C := 1) (fun _ _ => by norm_num) hu

theorem terminalSolution_volterra {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) (u : ℝ) :
    terminalSolution Q u + rayVolterra Q (terminalSolution Q) u = 1 :=
  rayResponse_volterra hQ continuous_const hm bounded_one u

/-- Tail convergence follows from the omitted constant term of the
same exponential majorant, with no smallness on initial weighted mass. -/
theorem terminalSolution_sub_one_bound {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) {u : ℝ} (hu : a ≤ u) :
    ‖terminalSolution Q u - 1‖ ≤ Real.exp (rayMoment Q a u) - 1 := by
  have hs := factorial_series (rayMoment Q a u)
  have hb := fun n => terminalTerm_bound hQ hm (n+1) hu
  have hshift : Summable (fun n : Nat => (rayMoment Q a u)^(n+1)/((n+1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs.summable
  have hn : Summable (fun n => ‖terminalTerm Q (n+1) u‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hshift
  have hsum : 1 + (∑' n, terminalTerm Q (n+1) u) = terminalSolution Q u := by
    simpa only [Finset.sum_range_one, terminalTerm_zero, terminalSolution, rayResponse, terminalTerm] using
      (terminalTerm_summable hQ hm u).sum_add_tsum_nat_add 1
  have hsum2 : 1 + (∑' n : Nat, (rayMoment Q a u)^(n+1)/((n+1).factorial : ℝ)) =
      Real.exp (rayMoment Q a u) := by
    rw [← hs.tsum_eq]
    simpa using hs.summable.sum_add_tsum_nat_add 1
  have he : terminalSolution Q u - 1 = ∑' n, terminalTerm Q (n+1) u := by linarith
  rw [he]
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hshift).trans_eq (by linarith))

theorem terminalSolution_tendsto_one {Q : ℝ → ℝ} (hQ : Continuous Q) {a : ℝ}
    (hm : IntegrableOn (momentDensity Q a) (Ioi a)) :
    Tendsto (terminalSolution Q) atTop (𝓝 1) := by
  have ht : Tendsto (rayMoment Q a) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := momentDensity Q a) tendsto_id
  have he : Tendsto (fun u => Real.exp (rayMoment Q a u) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp ht).sub_const 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
  filter_upwards [eventually_ge_atTop a] with u hu
  exact terminalSolution_sub_one_bound hQ hm hu

#print axioms moment_reanchor
#print axioms responseTerm_summable
#print axioms rayResponse_continuous
#print axioms rayResponse_bound
#print axioms rayResponse_bounded
#print axioms rayResponse_volterra
#print axioms terminalTerm_summable
#print axioms terminalSolution_continuous
#print axioms terminalSolution_bound
#print axioms terminalSolution_volterra
#print axioms terminalSolution_sub_one_bound
#print axioms terminalSolution_tendsto_one

end Svyable.AgingSpring
