/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Explicit variable-depth optimization of ProofCouncil's Appendix A upper bound.
The fixed-depth construction is from ProofCouncil contributors (MIT),
eth-sri/proof-council@4f05fbd371e53efa4edbfccd40b9b7dcd3ec3755.
-/
import ImprovedSolution
import Erdos539.Main
namespace Erdos539Sharp
noncomputable section
open Erdos539

lemma dyadic_bracket {r : ℝ} (hr : 6≤r) :
    ∃ k : ℕ, r/6 < (iterB k : ℝ) ∧ (iterB k : ℝ)≤r/3 := by
  let x := r/6
  have hx : 1≤x := by dsimp [x]; linarith
  have hx0 : 0≤x := by linarith
  let m := ⌊x⌋₊
  have hm : 1≤m := by
    exact Nat.le_floor (by simpa using hx)
  let k := Nat.log 2 m
  have h₁ : 2^k≤m := Nat.pow_log_le_self 2 (by omega)
  have h₂ : m<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  have h₁R : (2:ℝ)^k≤m := by exact_mod_cast h₁
  have h₂R : (m:ℝ)+1≤(2:ℝ)^(k+1) := by exact_mod_cast (show m+1≤2^(k+1) by omega)
  have hfloor : (m:ℝ)≤x := Nat.floor_le hx0
  have hceil : x<(m:ℝ)+1 := Nat.lt_floor_add_one x
  refine ⟨k,?_,?_⟩
  · rw [iterB_eq_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact hceil.trans_le h₂R
  · rw [iterB_eq_pow, Nat.cast_pow, Nat.cast_ofNat,pow_succ]
    change (2:ℝ)^k*2≤r/3
    dsimp [x] at hfloor
    linarith

lemma log27_le_five : Real.log 27≤5 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<27) (by norm_num : (27:ℝ)≤2^5)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [log2_bounds.2]

theorem positive_log_upper_four (n : ℕ) (hn : 36≤Real.log (n:ℝ)) :
    Real.log (erdosH n:ℝ) ≤ Real.log (n:ℝ)/2+4*Real.sqrt (Real.log (n:ℝ)) := by
  have hn1 : 1≤n := by
    by_contra h
    have he : n=0 := by omega
    norm_num [he] at hn
  let s := Real.log (n:ℝ)
  let r := Real.sqrt s
  have hs : 36≤s := hn
  have hs0 : 0≤s := by linarith
  have hr : 6≤r := by
    have hh := Real.sqrt_le_sqrt (show (6:ℝ)^2≤s by nlinarith)
    simpa [r,Real.sqrt_sq (by norm_num : (0:ℝ)≤6)] using hh
  have hr0 : 0≤r := by linarith
  have hr2 : r^2=s := Real.sq_sqrt hs0
  obtain ⟨k,hlo,hhi⟩ := dyadic_bracket hr
  let b : ℝ := iterB k
  let a : ℝ := iterA k
  have hba : a+1=2*b := by
    change (iterA k:ℝ)+1=2*(iterB k:ℝ)
    exact_mod_cast iterA_add_one_eq_two_iterB k
  have hb : 2≤b := by
    change (2:ℝ)≤ iterB k
    rw [iterB_eq_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    have hh : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    linarith
  have ha : 0<a := by linarith
  have hab : 3*b≤2*a := by linarith
  have herror : s/(2*a)≤2*r := by
    apply (div_le_iff₀ (by positivity : 0<2*a)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hab hr0
    have h₂ := mul_le_mul_of_nonneg_right hlo.le hr0
    change r/6*r≤b*r at h₂
    nlinarith [hr2]
  have hc : Real.log (iterConstBound k : ℝ)≤5*b := by
    rw [log_iterConstBound]
    have h₁ : (((2^(k+1)-1:ℕ):ℝ))≤b := by
      change (((2^(k+1)-1:ℕ):ℝ))≤(iterB k:ℝ)
      rw [iterB_eq_pow]
      exact_mod_cast Nat.sub_le (2^(k+1)) 1
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.log_nonneg (by norm_num : (1:ℝ)≤27))
    have h₃ := mul_le_mul_of_nonneg_left log27_le_five (show 0≤b by linarith)
    linarith
  have hc' : b*Real.log 2≤b := by
    have h := mul_le_mul_of_nonneg_left log2_bounds.2 (show 0≤b by linarith)
    simpa using h
  have hupper := erdosH_log_upper_half_error k n hn1
  change Real.log (erdosH n:ℝ) ≤ 1/2*s+s/(2*a)+Real.log (iterConstBound k:ℝ)+b*Real.log 2 at hupper
  change Real.log (erdosH n:ℝ) ≤ s/2+4*r
  change b≤r/3 at hhi
  linarith

theorem literal_threshold_le_positive (n : ℕ) : cofactorThreshold n≤erdosH n := by
  unfold cofactorThreshold
  apply csSup_le (show {m : ℕ | IsCofactorLowerBound n m}.Nonempty from ⟨0,by intro A hA; omega⟩)
  intro m hm
  obtain ⟨A,_,hA,hQ⟩ := erdosH_spec n
  exact (hm A hA).trans hQ

theorem literal_upper_four (n : ℕ) (hn : 36≤Real.log (n:ℝ)) :
    (cofactorThreshold n:ℝ)≤Real.sqrt (n:ℝ)*Real.exp (4*Real.sqrt (Real.log (n:ℝ))) := by
  have hnp : 0<n := by
    by_contra h; have he : n=0 := by omega
    norm_num [he] at hn
  have hH : 0<(erdosH n:ℝ) := by exact_mod_cast erdosH_pos hnp
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnp
  have h := Real.exp_le_exp.mpr (positive_log_upper_four n hn)
  rw [Real.exp_log hH,Real.exp_add,Real.exp_half,Real.exp_log hnR] at h
  exact (by exact_mod_cast literal_threshold_le_positive n : (cofactorThreshold n:ℝ)≤erdosH n).trans h

/-- Exact two-sided logarithmic scale for the literal cofactor threshold.
The remaining historical question concerns the exact multiplicative order. -/
theorem erdos539_log_scale_two_sided :
    ∃ N : ℕ, ∀ n≥N,
      Real.sqrt (n:ℝ)*Real.exp (Real.sqrt (Real.log (n:ℝ))/64)≤(cofactorThreshold n:ℝ) ∧
      (cofactorThreshold n:ℝ)≤Real.sqrt (n:ℝ)*Real.exp (4*Real.sqrt (Real.log (n:ℝ))) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp (BigS+1))
  refine ⟨N,?_⟩
  intro n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hnlog := Real.log_le_log (Real.exp_pos _) (hN.trans hnR)
  rw [Real.log_exp] at hnlog
  have hBig : (36:ℝ)≤BigS := by norm_num [BigS]
  refine ⟨?_,literal_upper_four n (by linarith)⟩
  let T := Real.sqrt (n:ℝ)*Real.exp (Real.sqrt (Real.log (n:ℝ))/64)
  let m : ℕ := ⌈T⌉₊
  have hm : IsCofactorLowerBound n m := by
    intro A hA
    have hbig : BigS+1≤lnCard A := by unfold lnCard;rw [hA];exact hnlog
    have hb := zero_inclusive_lower_64 A hbig
    rw [hA] at hb
    change m≤(cofactors A).card
    apply Nat.ceil_le.mpr
    exact hb
  have hsup : m≤cofactorThreshold n := le_csSup (lowerBounds_bdd n) hm
  exact (Nat.le_ceil T).trans (by exact_mod_cast hsup)

#print axioms positive_log_upper_four
#print axioms literal_upper_four
#print axioms erdos539_log_scale_two_sided
end
end Erdos539Sharp
