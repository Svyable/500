import FormalConjectures.Wikipedia.RamanujanTau
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.Divisors

/-!
# Formal and analytic discriminant coefficients

A native comparison of the two definitions used in Formal Conjectures and
classical modular-form analysis. The remaining analytic hypothesis is stated
explicitly; no assertion from an external mathematical corpus is imported.
-/

open Filter
open scoped Topology Polynomial PowerSeries.WithPiTopology

namespace TauFidelity

/-- Finite Euler product as an integer polynomial, with the leading `X`
normalization and positive exponents `i+1`. -/
def finiteDelta (S : Finset ℕ) : ℤ[X] :=
  Polynomial.X * ∏ i ∈ S, (1 - Polynomial.X ^ (i + 1)) ^ 24

/-- Coefficients of finite Euler products converge to the exact FC coefficients. -/
theorem finiteDelta_coeff_tendsto (n : ℕ) :
    Tendsto (fun S : Finset ℕ => (finiteDelta S).coeff n) atTop
      (𝓝 (RamanujanTau.τ n)) := by
  have hm := (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ).pow 24
  have hprod : Tendsto
      (fun S : Finset ℕ => ∏ i ∈ S, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i+1)) ^ 24)
      atTop (𝓝 (∏' i : ℕ, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i+1)) ^ 24)) :=
    hm.hasProd
  have hdelta : Tendsto
      (fun S : Finset ℕ => PowerSeries.X * ∏ i ∈ S,
        ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i+1)) ^ 24)
      atTop (𝓝 RamanujanTau.Δ) := by
    rw [RamanujanTau.Δ, tprod_pnat_eq_tprod_succ]
    exact tendsto_const_nhds.mul hprod
  have hc := ((PowerSeries.WithPiTopology.continuous_coeff ℤ n).continuousAt.tendsto).comp hdelta
  have hcoe (S : Finset ℕ) :
      (finiteDelta S : PowerSeries ℤ) =
        PowerSeries.X * ∏ i ∈ S, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i+1)) ^ 24 := by
    change Polynomial.coeToPowerSeries.ringHom (finiteDelta S) = _
    simp [finiteDelta, map_prod]
  change Tendsto _ _ (𝓝 (PowerSeries.coeff n RamanujanTau.Δ))
  convert hc using 1
  funext S
  rw [← hcoe, Polynomial.coeff_coe]

/-- A polynomial's analytic iterated derivative is evaluation of its algebraic derivative. -/
theorem polynomial_iteratedDeriv (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => P.eval z) =
      fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- Taylor coefficient of a polynomial, expressed as a derivative at zero. -/
theorem polynomial_deriv_zero (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => P.eval z) 0 =
      (n.factorial : ℂ) * P.coeff n := by
  rw [polynomial_iteratedDeriv, Polynomial.eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

/-- Locally uniform limits of complex polynomials preserve any convergent coefficient. -/
theorem coefficient_of_local_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → ℂ[X]} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (h : TendstoLocallyUniformlyOn (fun j z => (P j).eval z) f l U)
    (n : ℕ) {c : ℂ} (hc : Tendsto (fun j => (P j).coeff n) l (𝓝 c)) :
    c = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
  have hD (m : ℕ) : TendstoLocallyUniformlyOn
      (fun j => iteratedDeriv m (fun z => (P j).eval z)) (iteratedDeriv m f) l U := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have hd : ∀ᶠ j in l, DifferentiableOn ℂ (iteratedDeriv m (fun z => (P j).eval z)) U :=
        Filter.Eventually.of_forall fun j => by
          rw [polynomial_iteratedDeriv]
          exact ((Polynomial.derivative^[m]) (P j)).differentiableOn
      simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hd hU
  have heval := (hD n).tendsto_at h0
  simp_rw [polynomial_deriv_zero] at heval
  have heq := tendsto_nhds_unique (hc.const_mul (n.factorial : ℂ)) heval
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

/-- Exact analytic convergence obligation for the finite integer Euler products. -/
def AnalyticEulerConvergence : Prop :=
  TendstoLocallyUniformlyOn
    (fun (S : Finset ℕ) z => ((finiteDelta S).map (Int.castRingHom ℂ)).eval z)
    (UpperHalfPlane.cuspFunction 1 ModularForm.discriminant)
    atTop (Metric.ball 0 1)

/-- Once the explicit analytic convergence obligation is proved, the two
discriminant coefficient definitions agree at every index. -/
theorem coeff_bridge_of_euler_convergence (h : AnalyticEulerConvergence) (n : ℕ) :
    (RamanujanTau.τ n : ℂ) =
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n := by
  have hc : Tendsto (fun S : Finset ℕ =>
      ((finiteDelta S).map (Int.castRingHom ℂ)).coeff n) atTop
      (𝓝 (RamanujanTau.τ n : ℂ)) := by
    have castCont : Continuous (fun z : ℤ => (z : ℂ)) := continuous_of_discreteTopology
    simpa only [Polynomial.coeff_map, Int.castRingHom_apply] using
      castCont.continuousAt.tendsto.comp (finiteDelta_coeff_tendsto n)
  rw [UpperHalfPlane.qExpansion_coeff]
  exact coefficient_of_local_limit Metric.isOpen_ball (Metric.mem_ball_self one_pos) h n hc

/-- Exact native transfer of a Deligne-type divisor bound, with a stated
coefficient identity, to FC's prime Ramanujan–Petersson statement. -/
theorem ramanujan_of_discriminant_bound
    (hcoeff : ∀ n, (RamanujanTau.τ n : ℂ) =
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n)
    (hbound : ∀ n : ℕ,
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤
        n.divisors.card * Real.sqrt (n : ℝ) ^ 11) :
    ∀ p : ℕ, Nat.Prime p → abs (RamanujanTau.τ p) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  intro p hp
  have h := hbound p
  have hcard : p.divisors.card = 2 := by rw [hp.divisors]; simp [hp.ne_one]
  have hpow : Real.sqrt (p : ℝ) ^ 11 = (p : ℝ) ^ ((11 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [← hcoeff, Complex.norm_intCast, hcard, hpow] at h
  simpa only [← Int.cast_abs, Nat.cast_ofNat] using h

/-- Normalization control: the integer and analytic first coefficients are one. -/
theorem q_one_control :
    RamanujanTau.τ 1 = 1 ∧ (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff 1 = 1 :=
  ⟨RamanujanTau.τ_one, ModularForm.discriminant_qExpansion_coeff_one⟩

/-- The raw coefficient at two differs from its normalized Satake trace. -/
theorem raw_two_ne_normalised :
    (RamanujanTau.τ 2 : ℝ) / Real.sqrt 2 ^ 11 ≠ (RamanujanTau.τ 2 : ℝ) := by
  rw [RamanujanTau.τ_two]
  have hs : 1 < Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_nonneg (2 : ℝ)]
  have hp : 1 < Real.sqrt (2 : ℝ) ^ 11 := one_lt_pow₀ hs (by decide)
  intro h
  have hmul := (div_eq_iff (by positivity : Real.sqrt (2 : ℝ) ^ 11 ≠ 0)).mp h
  norm_num at hmul
  linarith

#print axioms finiteDelta_coeff_tendsto
#print axioms polynomial_iteratedDeriv
#print axioms polynomial_deriv_zero
#print axioms coefficient_of_local_limit
#print axioms coeff_bridge_of_euler_convergence
#print axioms ramanujan_of_discriminant_bound
#print axioms q_one_control
#print axioms raw_two_ne_normalised

end TauFidelity
