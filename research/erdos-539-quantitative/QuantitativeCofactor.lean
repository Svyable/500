/-
Copyright 2026 Sven Hardy Benson.
Released under Apache-2.0.
The prime-factor/PFR projection interfaces are Kenta Kitamura's.
The explicit log-power bound uses the asymmetric exponent induction.
-/
import KitaBridge
import QuantitativeGeometry
import QuantitativeTransfer

open Finset Erdos539Geometry Erdos539Dimension
namespace Erdos539Quantitative
noncomputable section

lemma card_le_integerDifferences {ι : Type*} (F : Finset (ι→ℤ)) (hF : F.Nonempty) :
    F.card≤(integerDifferences F).card := by
  classical
  obtain ⟨x,hx⟩ := hF
  apply Finset.card_le_card_of_injOn (fun y=>y-x)
  · intro y hy
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  · intro y _ z _ h
    exact sub_left_injective h

/-- A dimension-free, explicit logarithmic lower bound on the number of
distinct reduced cofactors of any nonempty set of positive integers. -/
theorem cofactor_log_bound (A : Finset ℕ) (hA : ∀ a∈A,0<a)
    (hn : A.Nonempty) :
    Real.log (A.card:ℝ)≤210000*(((cofactors A).card:ℝ)^2/(A.card:ℝ))^140 := by
  let F := integerExponentSet A
  have hFcard : F.card=A.card := integerExponentSet_card hA
  have hF : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; exact hn.card_pos)
  let K : ℝ := ((cofactors A).card:ℝ)^2/(A.card:ℝ)
  have hn0 : (0:ℝ)<A.card := by exact_mod_cast hn.card_pos
  have hn1 : (1:ℝ)≤A.card := by exact_mod_cast hn.card_pos
  have hdif : ((integerDifferences F).card:ℝ)≤((cofactors A).card:ℝ)^2 := by
    exact_mod_cast integerDifferences_integerExponentSet_card_le hA
  have hFle : (A.card:ℝ)≤(integerDifferences F).card := by
    exact_mod_cast (hFcard ▸ card_le_integerDifferences F hF)
  have hK : 1≤K := by
    unfold K
    apply (le_div_iff₀ hn0).mpr
    simpa using hFle.trans hdif
  have hq : (0:ℝ)<(cofactors A).card := by
    by_contra! h
    have hn' := hFle.trans hdif
    have h0 : ((cofactors A).card:ℝ)=0 := le_antisymm h (by positivity)
    rw [h0] at hn'
    linarith
  have hDiff : ((integerDifferences F).card:ℝ)≤K*F.card := by
    rw [hFcard]
    unfold K
    rwa [div_mul_cancel₀ _ hn0.ne']
  obtain ⟨m,hm,B,hB,hBcard,hBdiff⟩ := exists_small_dimension_subset F hF K hDiff
  have hB0 : (0:ℝ)<B.card := by exact_mod_cast hB.card_pos
  have hBq0 : (0:ℝ)<(posDiff B).card := by exact_mod_cast (posDiff_nonempty hB).card_pos
  have hBL : K^(-17:ℝ)*A.card≤B.card := by simpa only [hFcard] using hBcard
  have hBQ : ((posDiff B).card:ℝ)≤(cofactors A).card := by
    have he := integerPositiveDifferences_integerExponentSet_card hA
    exact_mod_cast (he ▸ hBdiff)
  have hBG := fixed_dimension_log m (Fin m) (Fintype.card_fin m) B hB
  have hG := hBG.trans ((Real.log_le_log_iff hBq0 hq).mpr hBQ)
  have hdim : (m:ℝ)≤1+40/Real.log 2*Real.log K := by
    have hnon : 0≤40/Real.log 2*Real.log K :=
      mul_nonneg (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.log_nonneg hK)
    have he := Nat.ceil_lt_add_one hnon
    have hm' : (m:ℝ)≤(⌈40/Real.log 2*Real.log K⌉₊:ℕ) := by exact_mod_cast hm
    linarith
  exact logarithmic_transfer hn1 hq hB0 hK rfl m hdim hBL hG

/-- Equivalently every such set satisfies a polynomial-log invoice,
giving the exponent 1/280 in the lower bound for q/sqrt(n). -/
theorem cofactor_power_bound (A : Finset ℕ) (hA : ∀ a∈A,0<a) (hn : A.Nonempty) :
    (A.card:ℝ)^140*Real.log (A.card:ℝ)≤210000*((cofactors A).card:ℝ)^280 := by
  have h := cofactor_log_bound A hA hn
  have hn0 : (0:ℝ)<A.card := by exact_mod_cast hn.card_pos
  rw [div_pow,←pow_mul] at h
  norm_num at h
  have h' := mul_le_mul_of_nonneg_right h (show 0≤(A.card:ℝ)^140 by positivity)
  calc
    _ ≤ (210000*((cofactors A).card:ℝ)^280/(A.card:ℝ)^140)*(A.card:ℝ)^140 := by
      convert h' using 1 <;> ring
    _ = _ := div_mul_cancel₀ _ (by positivity : (A.card:ℝ)^140≠0)

/-- Direct positive-set log-power rate, without an asymptotic filter. -/
theorem cofactor_log_rate (A : Finset ℕ) (hA : ∀ a∈A,0<a) (hn : A.Nonempty) :
    (A.card:ℝ)^(1/2:ℝ)*(Real.log (A.card:ℝ)/210000)^(1/280:ℝ)≤(cofactors A).card := by
  have h := cofactor_power_bound A hA hn
  have hn0 : 0≤(A.card:ℝ) := by positivity
  have hn1 : (1:ℝ)≤A.card := by exact_mod_cast hn.card_pos
  have hl : 0≤Real.log (A.card:ℝ)/210000 := div_nonneg (Real.log_nonneg hn1) (by norm_num)
  have hq : 0≤((cofactors A).card:ℝ) := by positivity
  have h' : (A.card:ℝ)^140*(Real.log (A.card:ℝ)/210000)≤((cofactors A).card:ℝ)^280 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<210000)).mpr
    nlinarith only [h]
  have hpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hn0 _) hl) h' (by norm_num : (0:ℝ)≤1/280)
  rw [Real.mul_rpow (pow_nonneg hn0 _) hl,←Real.rpow_natCast,←Real.rpow_mul hn0,
      ←Real.rpow_natCast,←Real.rpow_mul hq] at hpow
  norm_num at hpow
  simpa using hpow

/-- The exact zero-inclusive model loses at most one element, and no
cofactor from that positive subset. -/
theorem cofactor_zero_inclusive (A : Finset ℕ) (hn : 2≤A.card) :
    ((A.card-1:ℕ):ℝ)^140*Real.log ((A.card-1:ℕ):ℝ)≤210000*((cofactors A).card:ℝ)^280 := by
  classical
  let B := A.erase 0
  have hB : A.card-1≤B.card := by
    unfold B
    by_cases h : 0∈A
    · rw [card_erase_of_mem h]
    · rw [erase_eq_of_notMem h]
      omega
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hBpos : ∀ a∈B,0<a := by
    intro a ha
    exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase ha)
  have h := cofactor_power_bound B hBpos hBne
  have hq : (cofactors B).card≤(cofactors A).card := by
    apply card_le_card
    unfold cofactors
    exact image_subset_image (product_subset_product (erase_subset _ _) (erase_subset _ _))
  have hn1 : (1:ℝ)≤((A.card-1:ℕ):ℝ) := by exact_mod_cast (show 1≤A.card-1 by omega)
  have hbc : ((A.card-1:ℕ):ℝ)≤B.card := by exact_mod_cast hB
  have hp := pow_le_pow_left₀ (show 0≤((A.card-1:ℕ):ℝ) by positivity) hbc 140
  have hl := Real.log_le_log (by linarith : 0<((A.card-1:ℕ):ℝ)) hbc
  have hprod := mul_le_mul hp hl (Real.log_nonneg hn1) (by positivity : 0≤(B.card:ℝ)^140)
  have hq' : ((cofactors B).card:ℝ)≤(cofactors A).card := by exact_mod_cast hq
  exact hprod.trans (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' 280) (by norm_num)))

#print axioms cofactor_log_bound
#print axioms cofactor_power_bound
#print axioms cofactor_log_rate
#print axioms cofactor_zero_inclusive
end
end Erdos539Quantitative
