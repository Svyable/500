/-
Copyright 2026 Svyable.
Released under the Apache License 2.0.
The definitions ratRed, affineSolutions, affineAp, normalisedAp and cdf, and the
calculus sanity argument for cdf, are adapted from the Formal Conjectures Authors
(2025–2026), Apache-2.0, at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63,
FormalConjectures/Wikipedia/{ModularityConjecture,SatoTateConjecture}.lean.
This file modifies their names and adds the native measure/point-count/limit adapters.
-/
module

public import ObservationLaw
public import Mathlib

/-! Native arithmetic and measure interfaces for the FC-shaped Sato–Tate frequency.
This does not identify a donor maximal compact group with SU(2), or its Haar pushforward.
OpenAI family 387 (0364b3e06d1c3b91010358658966a9ae79491f15) is the motivating
continuous-test source, not a proof dependency here. -/

@[expose] public noncomputable section

namespace Svyable.SatoTateAdapter

open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical BoundedContinuousFunction

/-- Real CDF used verbatim in the FC statement. -/
def cdf (t : ℝ) : ℝ := (t * √(1 - t ^ 2) + arcsin t) / π + 1 / 2

/-- Semicircle density on the real line, zero outside the unit interval. -/
def density (x : ℝ) : ℝ := 2 / π * √(1 - x ^ 2)

theorem density_nonneg (x : ℝ) : 0 ≤ density x := by
  unfold density
  positivity

theorem density_continuous : Continuous density := by
  unfold density
  fun_prop

theorem cdf_integral {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, density x) = cdf b - cdf a := by
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt cdf (density x) x := by
    intro x hx
    have hx1 : -1 < x := ha.trans_lt hx.1
    have hx2 : x < 1 := hx.2.trans_le hb
    have hpos : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have heq : 1 * √(1 - x ^ 2) + x * (-(2 * x) / (2 * √(1 - x ^ 2))) + 1 / √(1 - x ^ 2) =
        2 * √(1 - x ^ 2) := by grind
    change HasDerivAt cdf (2 / π * √(1 - x ^ 2)) x
    have h2 : (2 : ℝ) / π * √(1 - x ^ 2) = (2 * √(1 - x ^ 2)) / π := by ring
    rw [h2, ← heq]
    exact ((((hasDerivAt_id x).mul (hsq.sqrt hpos.ne')).add <|
      hasDerivAt_arcsin hx1.ne' hx2.ne).div_const π).add_const (1 / 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (by
    fun_prop [cdf]) hderiv (density_continuous.intervalIntegrable a b)

private theorem cdf_one : cdf 1 = 1 := by
  simp [cdf]
  field_simp
  ring

private theorem cdf_neg_one : cdf (-1) = 0 := by
  simp [cdf]
  field_simp
  ring

/-- An actual native measure, not merely a real-valued interval mass. -/
noncomputable def semicircleMeasure : Measure ℝ :=
  (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (density x))

theorem semicircle_interval {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    semicircleMeasure (Icc a b) = ENNReal.ofReal (cdf b - cdf a) := by
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun _ hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [semicircleMeasure, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict_of_subset hsub]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (density_continuous.continuousOn.integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall density_nonneg)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, cdf_integral ha hab hb]

theorem semicircle_univ : semicircleMeasure univ = 1 := by
  have he : semicircleMeasure univ = semicircleMeasure (Icc (-1 : ℝ) 1) := by
    simp [semicircleMeasure, withDensity_apply]
  rw [he, semicircle_interval (by norm_num) (by norm_num) (by norm_num), cdf_one, cdf_neg_one]
  norm_num

noncomputable def semicircleLaw : ProbabilityMeasure ℝ :=
  ⟨semicircleMeasure, ⟨semicircle_univ⟩⟩

theorem semicircle_singleton (x : ℝ) : (semicircleLaw : Measure ℝ) {x} = 0 := by
  change semicircleMeasure {x} = 0
  unfold semicircleMeasure
  exact measure_singleton x

theorem semicircle_real_interval {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (semicircleLaw : Measure ℝ).real (Icc a b) = cdf b - cdf a := by
  change (semicircleMeasure (Icc a b)).toReal = _
  rw [semicircle_interval ha hab hb, ENNReal.toReal_ofReal]
  rw [← cdf_integral ha hab hb]
  exact intervalIntegral.integral_nonneg hab (fun x _ => density_nonneg x)

/-- Exact FC rational coefficient reduction. -/
def ratRed (q : ℚ) (p : ℕ) : ZMod p := (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- The actual Weierstrass equation obtained by FC coefficient reduction. -/
def reduced (E : WeierstrassCurve ℚ) (p : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨ratRed E.a₁ p, ratRed E.a₂ p, ratRed E.a₃ p, ratRed E.a₄ p, ratRed E.a₆ p⟩

def affineSolutions (E : WeierstrassCurve ℚ) (p : ℕ) :=
  {P : ZMod p × ZMod p |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ p * x * y + ratRed E.a₃ p * y =
      x ^ 3 + ratRed E.a₂ p * x ^ 2 + ratRed E.a₄ p * x + ratRed E.a₆ p}

noncomputable def affineAp (E : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  (p : ℤ) - Cardinal.toNat (Cardinal.mk (affineSolutions E p))

noncomputable def normalisedAp (E : WeierstrassCurve ℚ) (p : ℕ) : ℝ :=
  (affineAp E p : ℝ) / (2 * √p)

/-- Exact native point-set comparison in good reduction: the affine count omits one point. -/
theorem reduced_point_card (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    [(reduced E p).IsElliptic] :
    Nat.card (reduced E p).toAffine.Point = Nat.card (affineSolutions E p) + 1 := by
  classical
  let W := (reduced E p).toAffine
  let e : {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2} ≃ (affineSolutions E p) :=
    Equiv.subtypeEquivProp (by
      funext xy
      apply propext
      rcases xy with ⟨x,y⟩
      exact W.equation_iff x y)
  rw [Nat.card_congr (W.pointEquiv.trans e.optionCongr)]
  change Nat.card (Option (affineSolutions E p)) = _
  let : Fintype (affineSolutions E p) := Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card]

theorem good_prime_trace (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    [(reduced E p).IsElliptic] :
    affineAp E p = (p : ℤ) + 1 - Nat.card (reduced E p).toAffine.Point := by
  rw [reduced_point_card]
  unfold affineAp
  change (p : ℤ) - (Nat.card (affineSolutions E p) : ℤ) = _
  push_cast
  ring

theorem good_prime_normalised_trace (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]
    [(reduced E p).IsElliptic] :
    normalisedAp E p = ((p : ℝ) + 1 - Nat.card (reduced E p).toAffine.Point) / (2 * √p) := by
  rw [normalisedAp, good_prime_trace]
  push_cast
  rfl

/-- Exact cardinal tariff: changing membership only on a finite exception set. -/
theorem finite_exception_tariff {ι : Type*} (s bad : Finset ι) (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i ∈ s, i ∉ bad → (P i ↔ Q i)) :
    |((s.filter P).card : ℝ) / s.card - ((s.filter Q).card : ℝ) / s.card| ≤
      (bad.card : ℝ) / s.card := by
  classical
  let A := s.filter P
  let B := s.filter Q
  have hAB : A ⊆ B ∪ bad := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, hiP⟩
    by_cases hib : i ∈ bad
    · exact Finset.mem_union.mpr (Or.inr hib)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨his, (h i his hib).mp hiP⟩))
  have hBA : B ⊆ A ∪ bad := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, hiQ⟩
    by_cases hib : i ∈ bad
    · exact Finset.mem_union.mpr (Or.inr hib)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨his, (h i his hib).mpr hiQ⟩))
  have h1 : A.card ≤ B.card + bad.card :=
    (Finset.card_le_card hAB).trans (Finset.card_union_le B bad)
  have h2 : B.card ≤ A.card + bad.card :=
    (Finset.card_le_card hBA).trans (Finset.card_union_le A bad)
  have h1r : (A.card : ℝ) ≤ B.card + bad.card := by exact_mod_cast h1
  have h2r : (B.card : ℝ) ≤ A.card + bad.card := by exact_mod_cast h2
  change |(A.card : ℝ) / s.card - (B.card : ℝ) / s.card| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (s.card : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- All-prime frequency transport: no prime number theorem needed. -/
theorem prime_frequency_congr_finset (bad : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p, p.Prime → p ∉ bad → (P p ↔ Q p)) {r : ℝ}
    (hQ : Tendsto (fun N : ℕ =>
      (((Nat.primesBelow N).filter Q).card : ℝ) / (Nat.primesBelow N).card)
      atTop (𝓝 r)) :
    Tendsto (fun N : ℕ =>
      (((Nat.primesBelow N).filter P).card : ℝ) / (Nat.primesBelow N).card)
      atTop (𝓝 r) := by
  classical
  have hx : Tendsto (fun N : ℕ => (bad.card : ℝ) / (Nat.primesBelow N).card) atTop (𝓝 0) := by
    simp_rw [Nat.primesBelow_card_eq_primeCounting']
    exact (tendsto_const_div_atTop_nhds_zero_nat (bad.card : ℝ)).comp Nat.tendsto_primeCounting'
  have hd : Tendsto (fun N : ℕ =>
    (((Nat.primesBelow N).filter P).card : ℝ) / (Nat.primesBelow N).card -
    (((Nat.primesBelow N).filter Q).card : ℝ) / (Nat.primesBelow N).card) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hx
    intro N
    simpa only [Real.norm_eq_abs] using finite_exception_tariff (Nat.primesBelow N) bad P Q
      (fun p hp hbad => h p (Nat.mem_primesBelow.mp hp).2 hbad)
  convert hd.add hQ using 1
  · ext N
    ring
  · simp

set_option maxHeartbeats 1000000 in
/-- The exact FC numerical limit once the continuous observation law is the semicircle law
and the score agrees with FC's normalized point count outside finitely many indices. -/
theorem fc_interval_from_semicircle (E : WeierstrassCurve ℚ) (score : ℕ → ℝ) (bad : Finset ℕ)
    (hscore : ∀ p, p.Prime → p ∉ bad → normalisedAp E p = score p)
    (h : ∀ f : ℝ →ᵇ ℂ, Tendsto (fun N : ℕ =>
      (∑ p ∈ Nat.primesBelow N, f (score p)) / (Nat.primesBelow N).card) atTop
      (𝓝 (∫ x, f x ∂(semicircleLaw : Measure ℝ))))
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Nat.primesBelow N).filter (fun p => a ≤ normalisedAp E p ∧ normalisedAp E p ≤ b)).card : ℝ) /
      (Nat.primesBelow N).card) atTop (𝓝 (cdf b - cdf a)) := by
  have hf := ObservationLaw.prime_interval_frequency score semicircleLaw h hab
    (semicircle_singleton a) (semicircle_singleton b)
  rw [semicircle_real_interval ha hab hb] at hf
  exact prime_frequency_congr_finset bad
    (fun p => a ≤ normalisedAp E p ∧ normalisedAp E p ≤ b)
    (fun p => a ≤ score p ∧ score p ≤ b)
    (fun p hprime hp => by rw [hscore p hprime hp]) (r := cdf b - cdf a) hf

/-- One changed label among three observations attains the tariff exactly. -/
theorem finite_exception_sharp :
    |((( ({2, 3, 5} : Finset ℕ).filter (fun _ => False)).card : ℝ) / 3) -
      ((( ({2, 3, 5} : Finset ℕ).filter (fun p => p = 2)).card : ℝ) / 3)| = 1 / 3 := by
  have hfilter : ( ({2,3,5} : Finset ℕ).filter (fun p => p = 2)) = {2} := by
    ext n
    simp
    exact Or.inl
  rw [hfilter]
  norm_num

#print axioms density_nonneg
#print axioms cdf_integral
#print axioms semicircle_univ
#print axioms semicircle_singleton
#print axioms semicircle_real_interval
#print axioms reduced_point_card
#print axioms good_prime_trace
#print axioms good_prime_normalised_trace
#print axioms finite_exception_tariff
#print axioms prime_frequency_congr_finset
#print axioms fc_interval_from_semicircle
#print axioms finite_exception_sharp

end Svyable.SatoTateAdapter
