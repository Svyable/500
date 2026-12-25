/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Actual physical weighted majorants and uniform response.
-/
module
public import PhysicalTaylor

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open Set MeasureTheory

/-- Polynomial price of the exact exponent Lagrange point on the
positive ray. The envelope exponent may be any N ≥ p−4. -/
theorem exponentR_tail_bound {p h u ξ : ℝ} {N : Nat}
    (hp : 0 < p) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hu : 1 ≤ u)
    (hN : p-4 ≤ (N:ℝ)) (hξ : ξ ∈ uIcc 1 (1+2*h*u/p)) :
    |exponentR p u ξ| ≤
      |(2/3)*(p-1)*(p-2)*(p-3)/p^3| * (1+2/p)^N * u^(N+4) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hbase : 1 ≤ 1+2*h*u/p := le_add_of_nonneg_right (by positivity)
  rw [uIcc_of_le hbase] at hξ
  have hξupper : ξ ≤ (1+2/p)*u := by
    have ht : 2*h*u/p ≤ 2*u/p := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 2*h ≤ 2 by linarith) hu0.le) hp.le
    calc
      ξ ≤ 1+2*h*u/p := hξ.2
      _ ≤ 1+2*u/p := by linarith
      _ ≤ (1+2/p)*u := by
        have hd : (1+2/p)*u-(1+2*u/p)=u-1 := by ring
        linarith
  have hpow : ξ^(p-4) ≤ ((1+2/p)*u)^N := by
    calc
      ξ^(p-4) ≤ ξ^(N:ℝ) := Real.rpow_le_rpow_of_exponent_le hξ.1 hN
      _ = ξ^N := Real.rpow_natCast _ _
      _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hξ.1) hξupper _
  unfold exponentR
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu0.le _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hξ.1) _)]
  calc
    _ ≤ (|(2/3)*(p-1)*(p-2)*(p-3)/p^3| * u^4)*((1+2/p)*u)^N :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_pow,pow_add]; ring

#print axioms exponentR_tail_bound

/-- On the positive tail the polynomial price from the exact
remainder is dominated by a single integrable stretched exponential,
uniformly in the physical perturbation. -/
theorem physical_taylor_tail_envelope {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : Nat,
      ∀ h u : ℝ, 0 < h → h ≤ 1 → 1 ≤ u →
        |physicalRemainder p h u| ≤ h^3*C*u^N*
          Real.exp (-tailCoef p*u^(tailPower p)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (p-4)
  let A0 := |2*(p-1)/p|
  let B0 := |(4/3)*(p-1)*(p-2)/p^2|
  let R0 := |(2/3)*(p-1)*(p-2)*(p-3)/p^3| * (1+2/p)^N
  let D := A0+B0+R0
  let k := N+4
  have hA0 : 0 ≤ A0 := abs_nonneg _
  have hB0 : 0 ≤ B0 := abs_nonneg _
  have hR0 : 0 ≤ R0 := by dsimp [R0]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D+D^2+D^3/6,by positivity,3*k,?_⟩
  intro h u hh hh1 hu
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hbase : 0 < 1+2*h*u/p := by positivity
  obtain ⟨ξ,hξ,he⟩ := physical_taylor_pointwise hp hh hh1 hbase
  let S := |exponentA p u|+|exponentB p u|+|exponentR p u ξ|
  let Q := max (universalQ u) (physicalQ p h u)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hA : |exponentA p u| ≤ A0*u^k := by
    unfold exponentA
    rw [abs_mul,abs_of_nonneg (pow_nonneg hu0 _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hu (show 2≤k by dsimp [k]; omega)) hA0
  have hB : |exponentB p u| ≤ B0*u^k := by
    unfold exponentB
    rw [abs_mul,abs_of_nonneg (pow_nonneg hu0 _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hu (show 3≤k by dsimp [k]; omega)) hB0
  have hR : |exponentR p u ξ| ≤ R0*u^k :=
    exponentR_tail_bound hp hh.le hh1 hu hN hξ
  have hbound : S ≤ D*u^k := by dsimp only [S,D]; nlinarith
  have hQ : Q ≤ Real.exp (-tailCoef p*u^(tailPower p)) := by
    apply max_le
    · have h0 := physicalQ_tail_bound hp (h:=0) le_rfl (by norm_num) hu
      simpa [physicalQ,universalQ] using h0
    · exact physicalQ_tail_bound hp hh.le hh1 hu
  have hPoly : S+S^2+S^3/6 ≤ (D+D^2+D^3/6)*u^(3*k) := by
    have hpow (j : Nat) (hj : j≤3) : S^j ≤ D^j*u^(3*k) := by
      calc
        _ ≤ (D*u^k)^j := pow_le_pow_left₀ hS hbound _
        _ = D^j*u^(k*j) := by rw [mul_pow,pow_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hu (show k*j≤3*k by simpa [mul_comm] using Nat.mul_le_mul_left k hj)) (pow_nonneg hD _)
    have h1 := hpow 1 (by omega)
    have h2 := hpow 2 (by omega)
    have h3 := hpow 3 (by omega)
    simp only [pow_one] at h1
    nlinarith
  calc
    _ ≤ h^3*Q*(S+S^2+S^3/6) := he
    _ ≤ h^3*Real.exp (-tailCoef p*u^(tailPower p))*((D+D^2+D^3/6)*u^(3*k)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity)) hPoly (by positivity) (by positivity)
    _ = _ := by ring

#print axioms physical_taylor_tail_envelope

/-- Uniform compact-window bound for all three exact exponent
coefficients. Positivity of the base and the Lagrange interval are
explicit; no global Taylor series is assumed. -/
theorem exponent_compact_price {p : ℝ} (hp : 0 < p) (a : ℝ) :
    ∃ H > 0, H ≤ 1 ∧ ∃ S0 : ℝ, 0 ≤ S0 ∧
      ∀ h u : ℝ, 0 < h → h ≤ H → a ≤ u → u ≤ 1 →
        0 < 1+2*h*u/p ∧
        ∀ ξ ∈ uIcc 1 (1+2*h*u/p),
          |exponentA p u|+|exponentB p u|+|exponentR p u ξ| ≤ S0 := by
  let U := 1+|a|
  have hU : 0 < U := by dsimp [U]; positivity
  let H := min 1 (p/(4*U))
  have hH : 0 < H := lt_min zero_lt_one (by positivity)
  let A0 := |2*(p-1)/p|
  let B0 := |(4/3)*(p-1)*(p-2)/p^2|
  let R0 := |(2/3)*(p-1)*(p-2)*(p-3)/p^3|
  let X := max ((1/2:ℝ)^(p-4)) ((3/2:ℝ)^(p-4))
  have hX : 0 ≤ X := (Real.rpow_nonneg (by norm_num : (0:ℝ)≤(1/2)) _).trans (le_max_left _ _)
  refine ⟨H,hH,min_le_left _ _,A0*U^2+B0*U^3+R0*U^4*X,by positivity,?_⟩
  intro h u hh hhH hau hu1
  have hu : |u| ≤ U := abs_le.mpr ⟨by dsimp [U]; linarith [neg_le_abs a],by dsimp [U]; linarith [abs_nonneg a]⟩
  have hh' : h≤p/(4*U) := hhH.trans (min_le_right _ _)
  have hhU : h*(4*U)≤p := (le_div_iff₀ (by positivity)).mp hh'
  have hb : |2*h*u/p|≤1/2 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg hh.le,abs_of_nonneg hp.le]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*h by positivity)]
  have hb' := abs_le.mp hb
  have hb0 : 0 < 1+2*h*u/p := by linarith [hb'.1]
  refine ⟨hb0,?_⟩
  intro ξ hξ
  have hξ1 : 1/2 ≤ ξ := (le_min (by norm_num) (by linarith [hb'.1])).trans hξ.1
  have hξ2 : ξ ≤ 3/2 := hξ.2.trans (max_le (by norm_num) (by linarith [hb'.2]))
  have hpow : ξ^(p-4) ≤ X := by
    by_cases hs : 0≤p-4
    · exact (Real.rpow_le_rpow (by linarith) hξ2 hs).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2) hξ1 (le_of_not_ge hs)).trans (le_max_left _ _)
  have hA : |exponentA p u| ≤ A0*U^2 := by
    unfold exponentA
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
  have hB : |exponentB p u| ≤ B0*U^3 := by
    unfold exponentB
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
  have hR : |exponentR p u ξ| ≤ R0*U^4*X := by
    unfold exponentR
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)) hpow
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  linarith

#print axioms exponent_compact_price

theorem physical_taylor_compact_envelope {p : ℝ} (hp : 0 < p) (a : ℝ) :
    ∃ H > 0, H ≤ 1 ∧ ∃ C : ℝ, 0≤C ∧
      ∀ h u : ℝ, 0<h → h≤H → a≤u → u≤1 →
        |physicalRemainder p h u|≤h^3*C := by
  obtain ⟨H,hH,hH1,S0,hS0,hPrice⟩ := exponent_compact_price hp a
  let U := 1+|a|
  let Q0 := Real.exp (2*U+S0)
  refine ⟨H,hH,hH1,Q0*(S0+S0^2+S0^3/6),by positivity,?_⟩
  intro h u hh hhH hau hu1
  obtain ⟨hb,hPrice'⟩ := hPrice h u hh hhH hau hu1
  have hh1 := hhH.trans hH1
  have hh2 : h^2≤1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have hh3 : h^3≤1 := by nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hh1)]
  have hu : |u|≤U := abs_le.mpr ⟨by dsimp [U]; linarith [neg_le_abs a],by dsimp [U]; linarith [abs_nonneg a]⟩
  obtain ⟨ξ,hξ,he⟩ := exponent_taylor_exact hp hh hb
  have hS := hPrice' ξ hξ
  have hQ : max (universalQ u) (physicalQ p h u) ≤ Q0 := by
    apply max_le
    · unfold universalQ Q0
      exact Real.exp_le_exp.mpr (by linarith [neg_le_abs u])
    · simp only [physicalQ,hh.ne',ite_false,Q0]
      apply Real.exp_le_exp.mpr
      rw [he]
      have ha : -(h*exponentA p u)≤|exponentA p u| := by
        have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (exponentA p u)) hh.le
        have h₂ := mul_le_mul_of_nonneg_right hh1 (abs_nonneg (exponentA p u))
        linarith
      have hb' : -(h^2*exponentB p u)≤|exponentB p u| := by
        have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (exponentB p u)) (sq_nonneg h)
        have h₂ := mul_le_mul_of_nonneg_right hh2 (abs_nonneg (exponentB p u))
        linarith
      have hr : -(h^3*exponentR p u ξ)≤|exponentR p u ξ| := by
        have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (exponentR p u ξ)) (by positivity : 0≤h^3)
        have h₂ := mul_le_mul_of_nonneg_right hh3 (abs_nonneg (exponentR p u ξ))
        linarith
      linarith [neg_le_abs u]
  obtain ⟨ξ',hξ',hpt⟩ := physical_taylor_pointwise hp hh hh1 hb
  let S := |exponentA p u|+|exponentB p u|+|exponentR p u ξ'|
  have hSS : S≤S0 := hPrice' ξ' hξ'
  have hSnonneg : 0≤S := by dsimp [S]; positivity
  have hPoly : S+S^2+S^3/6≤S0+S0^2+S0^3/6 := by
    linarith [pow_le_pow_left₀ hSnonneg hSS 2,pow_le_pow_left₀ hSnonneg hSS 3]
  calc
    _ ≤ h^3*max (universalQ u) (physicalQ p h u)*(S+S^2+S^3/6) := hpt
    _ ≤ h^3*Q0*(S0+S0^2+S0^3/6) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity)) hPoly (by positivity) (by positivity)
    _ = _ := by ring

#print axioms physical_taylor_compact_envelope

/-- Actual weighted Taylor error of the physical potential.
The single majorant is integrable independently of h, including
the whole stretched-exponential tail. -/
theorem physical_taylor_weighted {p : ℝ} (hp : 0<p) (a : ℝ) :
    ∃ H>0, H≤1 ∧ ∃ C≥0,
      ∀ h : ℝ, 0<h → h≤H →
        IntegrableOn (momentDensity (physicalRemainder p h) a) (Ioi a) ∧
        rayTail (momentDensity (physicalRemainder p h) a) a ≤ C*h^3 := by
  obtain ⟨H,hH,hH1,C0,hC0,hcompact⟩ := physical_taylor_compact_envelope hp a
  obtain ⟨C1,hC1,N,htail⟩ := physical_taylor_tail_envelope hp
  let g0 : ℝ → ℝ := (Icc a 1).indicator (fun u => |u-a| * C0)
  let g1 : ℝ → ℝ := fun u => |u-a| * C1*|u|^N*Real.exp (-tailCoef p*|u|^(tailPower p))
  let g : ℝ → ℝ := fun u => g0 u+g1 u
  have hg0 : Integrable g0 := by
    unfold g0
    rw [integrable_indicator_iff measurableSet_Icc]
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  have hg1cont : Continuous g1 := by
    dsimp only [g1]
    have hP := (Real.continuous_rpow_const (tailPower_pos hp).le).comp continuous_abs
    exact (((continuous_id.sub continuous_const).abs.mul continuous_const).mul
      (continuous_abs.pow N)).mul (Real.continuous_exp.comp (continuous_const.mul hP))
  have hGamma : IntegrableOn (fun u : ℝ => u^(N+1)*Real.exp (-tailCoef p*u^(tailPower p))) (Ioi 0) := by
    simpa only [Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p:=tailPower p) (s:=((N+1:Nat):ℝ)) (b:=tailCoef p)
        (by linarith [show 0≤((N+1:Nat):ℝ) by positivity]) (tailPower_pos hp) (tailCoef_pos hp)
  have hg1tail : IntegrableOn g1 (Ioi (max a 1)) := by
    have hdom := (hGamma.mono_set (Ioi_subset_Ioi (zero_le_one.trans (le_max_right a 1)))).const_mul ((1+|a|)*C1)
    apply hdom.mono' hg1cont.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ (fun u hu => by
      have hua := (le_max_left a 1).trans hu.le
      have hu1 := (le_max_right a 1).trans hu.le
      have hu0 := zero_le_one.trans hu1
      have hwt : u-a≤(1+|a|)*u := by
        nlinarith [neg_le_abs a,mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hu1)]
      change ‖g1 u‖≤_
      unfold g1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (sub_nonneg.mpr hua),
        abs_of_nonneg hu0]
      calc
        _ ≤ ((1+|a|)*u)*C1*u^N*Real.exp (-tailCoef p*u^(tailPower p)) := by
          gcongr
        _ = _ := by rw [pow_succ]; ring)
  have hg1 : IntegrableOn g1 (Ioi a) := integrable_ray_all hg1cont hg1tail a
  have hg : IntegrableOn g (Ioi a) := hg0.integrableOn.add hg1
  have hgpos (u : ℝ) : 0≤g u := by
    unfold g g0 g1
    apply add_nonneg
    · exact indicator_nonneg (fun _ _ => by positivity) _
    · positivity
  let C := ∫ u in Ioi a, g u
  have hC : 0≤C := setIntegral_nonneg measurableSet_Ioi (fun u _ => hgpos u)
  refine ⟨H,hH,hH1,C,hC,?_⟩
  intro h hh hhH
  have hdom (u : ℝ) (hu : u∈Ioi a) :
      momentDensity (physicalRemainder p h) a u ≤ h^3*g u := by
    by_cases hu1 : u≤1
    · have hc := hcompact h u hh hhH hu.le hu1
      unfold momentDensity g g0
      rw [indicator_of_mem (show u∈Icc a 1 from ⟨hu.le,hu1⟩),abs_of_nonneg (sub_nonneg.mpr hu.le)]
      calc
        _ ≤ (u-a)*(h^3*C0) := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu.le)
        _ ≤ _ := by
          have hn : 0≤g1 u := by unfold g1; positivity
          nlinarith [mul_nonneg (show 0≤h^3 by positivity) hn]
    · have hu1' : 1≤u := le_of_lt (lt_of_not_ge hu1)
      have hu0 := zero_le_one.trans hu1'
      have ht := htail h u hh (hhH.trans hH1) hu1'
      unfold momentDensity g g0 g1
      rw [indicator_of_notMem (show u∉Icc a 1 from fun hm => hu1 hm.2),zero_add,
        abs_of_nonneg (sub_nonneg.mpr hu.le),abs_of_nonneg hu0]
      calc
        _ ≤ (u-a)*(h^3*C1*u^N*Real.exp (-tailCoef p*u^(tailPower p))) :=
          mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu.le)
        _ = _ := by ring
  have hcont : Continuous (physicalRemainder p h) := by
    unfold physicalRemainder physicalPolynomial firstPotential secondPotential exponentA exponentB universalQ
    exact (physicalQ_continuous p h hp).sub (by fun_prop)
  have hMcont := momentDensity_continuous hcont a
  have hM : IntegrableOn (momentDensity (physicalRemainder p h) a) (Ioi a) := by
    apply (hg.const_mul (h^3)).mono' hMcont.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ (fun u hu => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold momentDensity; exact mul_nonneg (sub_nonneg.mpr hu.le) (abs_nonneg _))]
      exact hdom u hu)
  refine ⟨hM,?_⟩
  unfold rayTail
  calc
    _ ≤ ∫ u in Ioi a, h^3*g u :=
      setIntegral_mono_on hM (hg.const_mul _) measurableSet_Ioi hdom
    _ = C*h^3 := by rw [integral_const_mul]; unfold C; ring

#print axioms physical_taylor_weighted


end Svyable.AgingSpring
