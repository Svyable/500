/-
Copyright 2026 Sven Hardy Benson.
Released under Apache-2.0.
Explicit log-power transfer from the asymmetric dimension bound and
the quantitative weak PFR dimension/size invoice.
-/
import QuantitativeAlgebra
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Erdos539Quantitative
noncomputable section
open Real

lemma log_two_bounds : (1:ℝ)/2≤log 2 ∧ log 2≤1 := by
  constructor
  · have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  · have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h

lemma log_square_bound {K : ℝ} (hK : 1≤K) : (log K)^2≤4*K := by
  have h0 : 0<K := by linarith
  have hsq := Real.sq_sqrt h0.le
  have h := log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
  rw [Real.log_sqrt h0.le] at h
  have hlog := log_nonneg hK
  have h1 : log K≤2*√K := by linarith
  have h2 := mul_le_mul h1 h1 hlog (by positivity : 0≤2*√K)
  nlinarith only [h2,hsq]

lemma delta_from_rank (d : ℕ) {K : ℝ} (hK : 1≤K)
    (hd : (d:ℝ)≤1+40/log 2*log K) :
    1/2≤delta d*K^139 := by
  have hK0 : 0<K := by linarith
  have ht := log_two_bounds.1
  have hlog2 : 0<log 2 := by linarith
  have hlogK := log_nonneg hK
  have hd' : ((d-1:ℕ):ℝ)≤40/log 2*log K := by
    by_cases h : d=0
    · simp [h]; positivity
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
      norm_num; linarith
  have hlog11 : 13*log 11≤45*log 2 := by
    have h := Real.log_le_log (by norm_num : 0<(11:ℝ)^13) (by norm_num : (11:ℝ)^13≤(2:ℝ)^45)
    rw [Real.log_pow,Real.log_pow] at h
    exact_mod_cast h
  have hpow : (11:ℝ)^(d-1)≤K^139 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    have hh := mul_le_mul_of_nonneg_right hd' (show 0≤log 2 by linarith)
    have he : (40/log 2)*log K*log 2=40*log K := by field_simp
    rw [he] at hh
    have hm := mul_le_mul_of_nonneg_left hlog11 (show 0≤((d-1:ℕ):ℝ) by positivity)
    norm_num
    nlinarith only [hh,hm,hlogK]
  unfold delta
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0<(2:ℝ)*11^(d-1) by positivity)).mpr
  nlinarith

/-- Quantitative transfer. The two premises are the actual projected-subset
invoice and the fixed-dimensional growth theorem, not an asymptotic
assumption. The final composition supplies both. -/
theorem logarithmic_transfer {n q m K : ℝ} (hn : 1≤n) (hq : 0<q)
    (hm : 0<m) (hK : 1≤K) (hKdef : K=q^2/n)
    (d : ℕ) (hd : (d:ℝ)≤1+40/log 2*log K)
    (hsub : K^(-17:ℝ)*n≤m)
    (hgeom : alpha d*log m-2*(d:ℝ)^2*log 2≤log q) :
    log n≤210000*K^140 := by
  have hn0 : 0<n := by linarith
  have hK0 : 0<K := by linarith
  have hlogK := log_nonneg hK
  have hlogn := log_nonneg hn
  have htwo := log_two_bounds
  have hlog2 : 0<log 2 := by linarith
  have hqlog : log K=2*log q-log n := by rw [hKdef,Real.log_div (by positivity) hn0.ne',Real.log_pow]; norm_num
  have hmlog := (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hK0 _) hn0) hm).mpr hsub
  rw [Real.log_mul (by positivity) hn0.ne',Real.log_rpow hK0] at hmlog
  have ha := alpha_bounds d
  have hmul := mul_le_mul_of_nonneg_left hmlog (show 0≤alpha d by linarith)
  have h17 : 17*alpha d*log K≤17*log K := by nlinarith [mul_le_mul_of_nonneg_right ha.2 hlogK]
  have hlogdelta : delta d*log n≤(35/2)*log K+2*(d:ℝ)^2*log 2 := by
    unfold alpha at hmul
    unfold alpha at hgeom h17
    nlinarith only [hmul,hgeom,h17,hqlog]
  have h80 : 40/log 2≤80 := by apply (div_le_iff₀ hlog2).mpr; linarith
  have hd80 : (d:ℝ)≤1+80*log K := by nlinarith [mul_le_mul_of_nonneg_right h80 hlogK]
  have hd0 : (0:ℝ)≤d := by positivity
  have hdSq := mul_le_mul hd80 hd80 hd0 (show 0≤1+80*log K by linarith)
  have hdSq2 : (d:ℝ)^2≤2+12800*(log K)^2 := by
    nlinarith only [hdSq,sq_nonneg (80*log K-1)]
  have logKle := (Real.log_le_sub_one_of_pos hK0).trans (show K-1≤K by linarith)
  have hsq := log_square_bound hK
  have hcost : (35/2)*log K+2*(d:ℝ)^2*log 2≤105000*K := by
    have h := mul_le_mul_of_nonneg_left htwo.2 (show 0≤2*(d:ℝ)^2 by positivity)
    nlinarith only [h,hdSq2,logKle,hsq,hK]
  have hδ := delta_from_rank d hK hd
  have h1 := mul_le_mul_of_nonneg_right hδ hlogn
  have h2 := mul_le_mul_of_nonneg_right (hlogdelta.trans hcost) (show 0≤K^139 by positivity)
  rw [pow_succ]
  nlinarith only [h1,h2]

#print axioms logarithmic_transfer
end
end Erdos539Quantitative
