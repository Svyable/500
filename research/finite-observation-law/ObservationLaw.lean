/-
Copyright 2026 Svyable.
Released under the Apache License 2.0.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
Finite empirical observation laws and closed-interval frequencies.
The analytic engine is Mathlib's Portmanteau theorem, not a new proof of weak convergence.
Source motivation: OpenAI math family 387, Sato–Tate continuous-test formulation
(0364b3e06d1c3b91010358658966a9ae79491f15), and the FC rational interval formulation
(d3dbc6f0a6e87ee69238d653b045db30ca5a6c63). No donor proof or arithmetic classification is copied.
-/

@[expose] public noncomputable section
namespace Svyable.ObservationLaw

open MeasureTheory Filter Set
open scoped ENNReal Topology Classical

variable {ι : Type*}

private theorem sum_dirac_univ (s : Finset ι) (score : ι → ℝ) :
    (∑ i ∈ s, Measure.dirac (score i)) univ = (s.card : ℝ≥0∞) := by
  simp [sum_apply]

/-- Uniform observations from a finite population, with a harmless default only when empty. -/
noncomputable def law (s : Finset ι) (score : ι → ℝ) : ProbabilityMeasure ℝ := by
  classical
  exact if h : s.Nonempty then
    ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (score i), ⟨by
      rw [smul_apply, sum_dirac_univ, smul_eq_mul, ENNReal.inv_mul_cancel]
      · exact_mod_cast h.card_ne_zero
      · simp⟩⟩
  else diracProba 0

theorem law_nonempty (s : Finset ι) (score : ι → ℝ) (h : s.Nonempty) :
    (law s score : Measure ℝ) =
      (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (score i) := by
  classical
  simp [law, h]

theorem law_empty (score : ι → ℝ) : law ∅ score = diracProba 0 := by
  simp [law]

/-- Actual normalized finite population count, with repetitions counted by index. -/
theorem law_measureReal (s : Finset ι) (score : ι → ℝ) (h : s.Nonempty) (A : Set ℝ) :
    (law s score : Measure ℝ).real A =
      ((s.filter (fun i => score i ∈ A)).card : ℝ) / s.card := by
  classical
  have hs : (∑ i ∈ s, Measure.dirac (score i)) A =
      ((s.filter (fun i => score i ∈ A)).card : ℝ≥0∞) := by
    simp [sum_apply, Measure.dirac_apply, Set.indicator_apply, ← Finset.sum_filter]
  rw [law_nonempty s score h, measureReal_def, smul_apply, smul_eq_mul, hs,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_inv_mul, mul_comm]

/-- Bounded continuous complex tests are exactly empirical averages. -/
theorem law_integral (s : Finset ι) (score : ι → ℝ) (h : s.Nonempty) (f : ℝ →ᵇ ℂ) :
    (∫ x, f x ∂(law s score : Measure ℝ)) =
      (∑ i ∈ s, f (score i)) / s.card := by
  rw [law_nonempty s score h, integral_smul_measure,
    integral_finsetSum_measure (fun i _ => f.integrable (Measure.dirac (score i)))]
  simp [ENNReal.toReal_inv, Algebra.smul_def, div_eq_inv_mul, mul_comm]

/-- The portmanteau specialization: only the two boundary atoms can obstruct the interval limit. -/
theorem interval_of_weak {κ : Type*} {l : Filter κ} {u : κ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (ht : Tendsto u l (𝓝 μ))
    {a b : ℝ} (hab : a ≤ b)
    (ha : (μ : Measure ℝ) {a} = 0) (hb : (μ : Measure ℝ) {b} = 0) :
    Tendsto (fun n => (u n : Measure ℝ).real (Icc a b)) l
      (𝓝 ((μ : Measure ℝ).real (Icc a b))) := by
  have hbd : (μ : Measure ℝ) (frontier (Icc a b)) = 0 := by
    rw [frontier_Icc hab]
    exact measure_union_null ha hb
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hbd)

/-- Weak observations plus eventual nonempty sampling imply the closed interval frequency.
No arithmetic or Haar-distribution premise is manufactured by this adapter. -/
theorem interval_frequency {κ : Type*} {l : Filter κ} (s : κ → Finset ι) (score : ι → ℝ)
    (hn : ∀ᶠ n in l, (s n).Nonempty) (μ : ProbabilityMeasure ℝ)
    (h : ∀ f : ℝ →ᵇ ℂ,
      Tendsto (fun n => (∑ i ∈ s n, f (score i)) / (s n).card) l
        (𝓝 (∫ x, f x ∂(μ : Measure ℝ))))
    {a b : ℝ} (hab : a ≤ b) (ha : (μ : Measure ℝ) {a} = 0) (hb : (μ : Measure ℝ) {b} = 0) :
    Tendsto (fun n => (((s n).filter (fun i => a ≤ score i ∧ score i ≤ b)).card : ℝ) /
      (s n).card) l (𝓝 ((μ : Measure ℝ).real (Icc a b))) := by
  classical
  have hw : Tendsto (fun n => law (s n) score) l (𝓝 μ) := by
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
    intro f
    apply (h f).congr'
    filter_upwards [hn] with n hp
    exact (law_integral (s n) score hp f).symm
  apply (interval_of_weak hw hab ha hb).congr'
  filter_upwards [hn] with n hp
  exact law_measureReal (s n) score hp (Icc a b)

/-- The exact all-primes-below-N denominator in the FC formulation. -/
theorem prime_interval_frequency (score : ℕ → ℝ) (μ : ProbabilityMeasure ℝ)
    (h : ∀ f : ℝ →ᵇ ℂ,
      Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N, f (score p)) /
        (Nat.primesBelow N).card) atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))))
    {a b : ℝ} (hab : a ≤ b) (ha : (μ : Measure ℝ) {a} = 0) (hb : (μ : Measure ℝ) {b} = 0) :
    Tendsto (fun N : ℕ =>
      (((Nat.primesBelow N).filter (fun p => a ≤ score p ∧ score p ≤ b)).card : ℝ) /
        (Nat.primesBelow N).card) atTop (𝓝 ((μ : Measure ℝ).real (Icc a b))) := by
  classical
  apply interval_frequency Nat.primesBelow score _ μ h hab ha hb
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
  exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩⟩

/-- At an atom, weak convergence does not force even singleton interval probabilities to converge. -/
theorem boundary_atom_counterexample :
    Tendsto (fun n : ℕ => diracProba (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (diracProba (0 : ℝ))) ∧
    (∀ n : ℕ, (diracProba (1 / ((n : ℝ) + 1)) : Measure ℝ).real (Icc 0 0) = 0) ∧
    (diracProba (0 : ℝ) : Measure ℝ).real (Icc 0 0) = 1 := by
  refine ⟨continuous_diracProba.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat,
    ?_, ?_⟩
  · intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp [measureReal_def, Set.indicator_apply, hn.ne']
  · simp [measureReal_def, Set.indicator_apply]

#print axioms law_measureReal
#print axioms law_integral
#print axioms law_empty
#print axioms interval_of_weak
#print axioms interval_frequency
#print axioms prime_interval_frequency
#print axioms boundary_atom_counterexample

end Svyable.ObservationLaw
