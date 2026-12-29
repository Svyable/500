import FormalConjectures.Wikipedia.RamanujanTau
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Formal and analytic discriminant coefficients

A native comparison of the two definitions used in Formal Conjectures and
classical modular-form analysis. The analytic Euler-product convergence is stated and proved using locally
uniform convergence on compact subsets. No external mathematical corpus is imported.
-/

open Filter
open scoped Topology Polynomial PowerSeries.WithPiTopology

namespace TauFidelity

/-- Finite Euler product as an integer polynomial, with the leading `X`
normalization and positive exponents `i+1`. -/
noncomputable def finiteDelta (S : Finset ℕ) : ℤ[X] :=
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
    rw [RamanujanTau.Δ, tprod_pnat_eq_tprod_succ (f := fun i : ℕ =>
      ((1 : PowerSeries ℤ) - PowerSeries.X ^ i) ^ 24)]
    exact tendsto_const_nhds.mul hprod
  have hc := ((PowerSeries.WithPiTopology.continuous_coeff ℤ n).continuousAt.tendsto).comp hdelta
  have hcoe (S : Finset ℕ) :
      (finiteDelta S : PowerSeries ℤ) =
        PowerSeries.X * ∏ i ∈ S, ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i+1)) ^ 24 := by
    change Polynomial.coeToPowerSeries.ringHom (finiteDelta S) = _
    unfold finiteDelta
    simp only [map_mul, map_prod, map_pow, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  change Tendsto _ _ (𝓝 (PowerSeries.coeff n RamanujanTau.Δ))
  convert hc using 1
  funext S
  change (finiteDelta S).coeff n = PowerSeries.coeff n (PowerSeries.X * ∏ i ∈ S,
    ((1 : PowerSeries ℤ) - PowerSeries.X ^ (i+1)) ^ 24)
  rw [← hcoe S, Polynomial.coeff_coe]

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
  rw [polynomial_iteratedDeriv]
  change ((Polynomial.derivative^[n] P).eval 0) = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]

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
    simp_rw [Polynomial.coeff_map]
    exact castCont.continuousAt.tendsto.comp (finiteDelta_coeff_tendsto n)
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
  have hcard : p.divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 1)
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


set_option maxHeartbeats 2000000 in
/-- The locally uniform analytic limit does agree with the finite integer Euler
products. Work on an arbitrary compact subset of the disk so the restrictions
are continuous maps and multiplication/powers preserve convergence. -/
theorem analytic_euler_convergence : AnalyticEulerConvergence := by
  unfold AnalyticEulerConvergence
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
  intro K hK hKc
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let H (S : Finset ℕ) (z : ℂ) := ∏ i ∈ S, (1 - z ^ (i+1))
  let f (z : ℂ) := ∏' i : ℕ, (1 - z ^ (i+1))
  have hH : TendstoLocallyUniformlyOn H f atTop (Metric.ball 0 1) :=
    hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hUni : TendstoUniformlyOn H f atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hH K hK hKc
  have hFC (S : Finset ℕ) : ContinuousOn (H S) K := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa [H] using (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℂ)) K)
    | insert i S hi ih =>
      have hiC : ContinuousOn (fun z : ℂ => 1 - z ^ (i+1)) K :=
        continuousOn_const.sub (continuousOn_id.pow (i+1))
      have hc := hiC.mul ih
      change ContinuousOn (fun z : ℂ => (1 - z ^ (i+1)) * H S z) K at hc
      convert hc using 1
      funext z
      simp [H, Finset.prod_insert hi]
  have hfC : ContinuousOn f K :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.mono hK
  let Hc (S : Finset ℕ) : C(K, ℂ) := ⟨_, (hFC S).domRestrict⟩
  let fc : C(K, ℂ) := ⟨_, hfC.domRestrict⟩
  have hC : Tendsto Hc atTop (𝓝 fc) :=
    (hfC.tendsto_domRestrict_iff_tendstoUniformlyOn hFC).mpr hUni
  let idC : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hid : Tendsto (fun _ : Finset ℕ => idC) atTop (𝓝 idC) := tendsto_const_nhds
  let G (S : Finset ℕ) (z : ℂ) := z * H S z ^ 24
  let g (z : ℂ) := z * f z ^ 24
  have hGC (S : Finset ℕ) : ContinuousOn (G S) K :=
    continuousOn_id.mul ((hFC S).pow 24)
  have hgC : ContinuousOn g K := continuousOn_id.mul (hfC.pow 24)
  have hG : TendstoUniformlyOn G g atTop K := by
    apply (hgC.tendsto_domRestrict_iff_tendstoUniformlyOn hGC).mp
    change Tendsto (fun S => idC * Hc S ^ 24) atTop (𝓝 (idC * fc ^ 24))
    exact hid.mul (hC.pow 24)
  have eval_eq (S : Finset ℕ) (z : ℂ) :
      ((finiteDelta S).map (Int.castRingHom ℂ)).eval z = G S z := by
    simp [finiteDelta, G, H, Finset.prod_pow, Polynomial.map_prod, Polynomial.eval_prod]
  refine (hG.congr (Filter.Eventually.of_forall fun S z _ => (eval_eq S z).symm)).congr_right ?_
  intro z hz
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK hz
  rw [ModularForm.discriminant_cuspFunction_eqOn (hK hz)]
  change z * (∏' i : ℕ, (1 - z ^ (i+1))) ^ 24 = z * ∏' i : ℕ, (1 - z ^ (i+1)) ^ 24
  rw [(ModularForm.multipliable_one_sub_pow hzn).tprod_pow]

/-- Exact unconditional coefficient identity (from the preceding convergence theorem). -/
theorem coeff_bridge (n : ℕ) : (RamanujanTau.τ n : ℂ) =
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n :=
  coeff_bridge_of_euler_convergence analytic_euler_convergence n

/-- The analytic divisor bound is now the only remaining hypothesis for the
native FC Ramanujan–Petersson bound. -/
theorem ramanujan_of_analytic_bound
    (hbound : ∀ n : ℕ,
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤
        n.divisors.card * Real.sqrt (n : ℝ) ^ 11) :
    ∀ p : ℕ, Nat.Prime p → abs (RamanujanTau.τ p) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  ramanujan_of_discriminant_bound coeff_bridge hbound

#print axioms analytic_euler_convergence
#print axioms coeff_bridge
#print axioms ramanujan_of_analytic_bound
#print axioms finiteDelta_coeff_tendsto
#print axioms polynomial_iteratedDeriv
#print axioms polynomial_deriv_zero
#print axioms coefficient_of_local_limit
#print axioms coeff_bridge_of_euler_convergence
#print axioms ramanujan_of_discriminant_bound
#print axioms q_one_control
#print axioms raw_two_ne_normalised

end TauFidelity
