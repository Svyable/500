/-
Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Sharper explicit optimization of ProofCouncil's separated-suspension upper bound.
-/
import UpperScale
namespace Erdos539Sharp
noncomputable section
open Erdos539

def iterBudget : ℕ → ℕ
  | 0 => 6
  | k+1 => 2*(iterBudget k)^2

lemma iter_budget_bounds (k:ℕ) :
    iterPosConst k≤ iterBudget k ∧ 2*iterDiffConst k≤(iterBudget k)^2 := by
  induction k with
  | zero => norm_num [iterPosConst,iterDiffConst,iterBudget]
  | succ k ih =>
    rw [iterPosConst,iterDiffConst,iterBudget]
    constructor
    · have hp := Nat.pow_le_pow_left ih.1 2
      omega
    · have hh := Nat.pow_le_pow_left ih.2 2
      calc
        2*(2*iterDiffConst k^2) = (2*iterDiffConst k)^2 := by ring
        _ ≤ ((iterBudget k)^2)^2 := hh
        _ ≤ (2*(iterBudget k)^2)^2 := Nat.pow_le_pow_left (by omega) 2

lemma iter_budget_eq (k:ℕ) : 2*iterBudget k=12^(2^k) := by
  induction k with
  | zero => norm_num [iterBudget]
  | succ k ih =>
    rw [iterBudget,pow_succ (a:=2) (n:=k),pow_mul,←ih]
    ring

lemma iter_budget_pos (k:ℕ) : 0< iterBudget k := by
  have h := iter_budget_eq k
  have hp : (0:ℕ)<12^(2^k) := by positivity
  omega

lemma iter_budget_log (k:ℕ) : Real.log (iterBudget k:ℝ)≤2*(iterB k:ℝ) := by
  have hu : iterBudget k≤12^(2^k) := by have h := iter_budget_eq k; omega
  have huR : (iterBudget k:ℝ)≤(12:ℝ)^(2^k:ℕ) := by exact_mod_cast hu
  have hup := Real.log_le_log (by exact_mod_cast iter_budget_pos k) huR
  rw [Real.log_pow] at hup
  have hlog12 : Real.log 12≤4 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ)≤2^4)
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith [log2_bounds.2]
  have h := mul_le_mul_of_nonneg_left hlog12 (show 0≤((2^k:ℕ):ℝ) by positivity)
  rw [iterB_eq_pow,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hup,h]

lemma positive_upper_budget (k n:ℕ) (hn:1≤n) :
    Real.log (erdosH n:ℝ)≤Real.log (iterBudget k:ℝ)+
      (iterB k:ℝ)*Real.log 2+((iterB k:ℝ)/(iterA k:ℝ))*Real.log (n:ℝ) := by
  let W := Nat.nthRoot (iterA k) n+1
  have hW : 0<(W:ℝ) := by exact_mod_cast (show 0<W by dsimp [W];omega)
  have hU : 0<(iterBudget k:ℝ) := by exact_mod_cast iter_budget_pos k
  have hH : 0<(erdosH n:ℝ) := by exact_mod_cast erdosH_pos (by omega : 0<n)
  have hq : erdosH n≤ iterBudget k*W^iterB k :=
    (erdosH_upper_iterated_nthRoot k n).trans (Nat.mul_le_mul_right _ (iter_budget_bounds k).1)
  have hqR : (erdosH n:ℝ)≤(iterBudget k:ℝ)*(W:ℝ)^iterB k := by exact_mod_cast hq
  have hlog := Real.log_le_log hH hqR
  rw [Real.log_mul hU.ne' (by positivity),Real.log_pow] at hlog
  have hpow : W^iterA k≤2^iterA k*n :=
    nthRoot_add_one_pow_le_two_pow_mul (iterA_ne_zero k) hn
  have hpowR : (W:ℝ)^iterA k≤(2:ℝ)^iterA k*(n:ℝ) := by exact_mod_cast hpow
  have hwlog := Real.log_le_log (show 0<(W:ℝ)^iterA k by positivity) hpowR
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.log_pow,Real.log_mul (by positivity) hnR.ne',Real.log_pow] at hwlog
  have ha : 0<(iterA k:ℝ) := by exact_mod_cast iterA_pos k
  have hw : Real.log (W:ℝ)≤Real.log 2+Real.log (n:ℝ)/(iterA k:ℝ) := by
    have hh := div_le_div_of_nonneg_right hwlog ha.le
    have hleft : ((iterA k:ℝ)*Real.log (W:ℝ))/(iterA k:ℝ)=Real.log (W:ℝ) := by field_simp [ha.ne']
    have hright : ((iterA k:ℝ)*Real.log 2+Real.log (n:ℝ))/(iterA k:ℝ)=
        Real.log 2+Real.log (n:ℝ)/(iterA k:ℝ) := by field_simp [ha.ne']
    rwa [hleft,hright] at hh
  have hm := mul_le_mul_of_nonneg_left hw (show 0≤(iterB k:ℝ) by positivity)
  calc
    _ ≤ Real.log (iterBudget k:ℝ)+(iterB k:ℝ)*(Real.log 2+Real.log (n:ℝ)/(iterA k:ℝ)) := by linarith only [hlog,hm]
    _ = _ := by ring

theorem positive_log_upper_two (n : ℕ) (hn : 2500≤Real.log (n:ℝ)) :
    Real.log (erdosH n:ℝ) ≤ Real.log (n:ℝ)/2+2*Real.sqrt (Real.log (n:ℝ)) := by
  have hn1 : 1≤n := by
    by_contra h
    have he : n=0 := by omega
    norm_num [he] at hn
  let s := Real.log (n:ℝ)
  let r := Real.sqrt s
  have hs : 2500≤s := hn
  have hs0 : 0≤s := by linarith
  have hr : 50≤r := by
    have hh := Real.sqrt_le_sqrt (show (50:ℝ)^2≤s by nlinarith)
    simpa [r,Real.sqrt_sq (by norm_num : (0:ℝ)≤50)] using hh
  have hr0 : 0≤r := by linarith
  have hr2 : r^2=s := Real.sq_sqrt hs0
  obtain ⟨k,hlo,hhi⟩ := dyadic_bracket (r:=6*r/5) (by linarith)
  let b : ℝ := iterB k
  let a : ℝ := iterA k
  have hbL : r/5≤b := by change (6*r/5)/6<b at hlo; linarith
  have hbU : b≤2*r/5 := by change b≤(6*r/5)/3 at hhi; linarith
  have hb : 10≤b := by linarith
  have hba : a+1=2*b := by
    change (iterA k:ℝ)+1=2*(iterB k:ℝ)
    exact_mod_cast iterA_add_one_eq_two_iterB k
  have ha : 0<a := by linarith
  have hab : (19/5)*b≤2*a := by linarith
  have hcost : s/(2*a)+3*b≤2*r := by
    have hnpos : 0≤2*r-3*b := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hbL) (sub_nonneg.mpr hbU)
    have hbr := mul_le_mul_of_nonneg_right hbL hr0
    have hmult := mul_le_mul_of_nonneg_left hab hnpos
    have hg : s≤(2*r-3*b)*(2*a) := by
      nlinarith only [hr2,hprod,hbr,hmult,sq_nonneg r]
    have hh := (div_le_iff₀ (by positivity : 0<2*a)).mpr hg
    linarith
  have hlogU := iter_budget_log k
  have hlog2 : b*Real.log 2≤b := by
    have h := mul_le_mul_of_nonneg_left log2_bounds.2 (show 0≤b by linarith)
    simpa using h
  have hupper := positive_upper_budget k n hn1
  rw [iterB_div_iterA_eq_half_add] at hupper
  change Real.log (erdosH n:ℝ)≤Real.log (iterBudget k:ℝ)+b*Real.log 2+(1/2+1/(2*a))*s at hupper
  change Real.log (erdosH n:ℝ)≤s/2+2*r
  change Real.log (iterBudget k:ℝ)≤2*b at hlogU
  have hupper' : Real.log (erdosH n:ℝ)≤s/2+s/(2*a)+Real.log (iterBudget k:ℝ)+b*Real.log 2 := by
    calc
      _ ≤ _ := hupper
      _ = _ := by ring
  linarith only [hcost,hlogU,hlog2,hupper']

theorem literal_upper_two (n : ℕ) (hn : 2500≤Real.log (n:ℝ)) :
    (cofactorThreshold n:ℝ)≤Real.sqrt (n:ℝ)*Real.exp (2*Real.sqrt (Real.log (n:ℝ))) := by
  have hnp : 0<n := by
    by_contra h
    have he : n=0 := by omega
    norm_num [he] at hn
  have hH : 0<(erdosH n:ℝ) := by exact_mod_cast erdosH_pos hnp
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnp
  have h := Real.exp_le_exp.mpr (positive_log_upper_two n hn)
  rw [Real.exp_log hH,Real.exp_add,Real.exp_half,Real.exp_log hnR] at h
  exact (by exact_mod_cast literal_threshold_le_positive n : (cofactorThreshold n:ℝ)≤erdosH n).trans h

/-- Explicit two-sided logarithmic scale, improving the lower coefficient by
1000× over Nistal's Dec 4 statement and extracting an upper coefficient 2
from ProofCouncil's prior construction. Not the exact multiplicative order. -/
theorem erdos539_log_scale_sharp :
    ∃ N : ℕ, ∀ n≥N,
      Real.sqrt (n:ℝ)*Real.exp (Real.sqrt (Real.log (n:ℝ))/64)≤(cofactorThreshold n:ℝ) ∧
      (cofactorThreshold n:ℝ)≤Real.sqrt (n:ℝ)*Real.exp (2*Real.sqrt (Real.log (n:ℝ))) := by
  obtain ⟨N0,hN0⟩ := erdos539_log_scale_two_sided
  obtain ⟨N1,hN1⟩ := exists_nat_ge (Real.exp 2500)
  refine ⟨max N0 N1,?_⟩
  intro n hn
  have hn0 : N0≤n := (le_max_left _ _).trans hn
  have hn1 : N1≤n := (le_max_right _ _).trans hn
  have hnR : (N1:ℝ)≤n := by exact_mod_cast hn1
  have hlog := Real.log_le_log (Real.exp_pos _) (hN1.trans hnR)
  rw [Real.log_exp] at hlog
  exact ⟨(hN0 n hn0).1,literal_upper_two n hlog⟩

#print axioms iter_budget_bounds
#print axioms positive_log_upper_two
#print axioms literal_upper_two
#print axioms erdos539_log_scale_sharp
end
end Erdos539Sharp
