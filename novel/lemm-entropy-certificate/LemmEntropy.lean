/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LogInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Exact rational entropy witness on Lemm's seven-point support

Lemm, arXiv:1404.3745v2, Theorem 2.1, uses the displayed seven-point
support and a numerical optimization. This packet certifies an explicit
rational finite probability distribution and its three projection entropies.
The Ruzsa type-amplification step is separate and is not asserted here.
-/
namespace LemmEntropy
open Finset Real
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def point : Fin 7 → ℤ × ℤ :=
  ![(0,1),(1,1),(1,0),(2,0),(2,-1),(3,-1),(3,-2)]

def mass : Fin 7 → ℕ :=
  ![250,28156,224215,494758,224215,28156,250]

def delta (i : Fin 7) : ℤ := (point i).1 - (point i).2

/-- The three projections in the sums-differences problem: x, y, x+y. -/
def project (j : Fin 3) (i : Fin 7) : ℤ :=
  ![(point i).1,(point i).2,(point i).1+(point i).2] j

def projectionRange (j : Fin 3) : Finset ℤ := univ.image (project j)

def projectionMass (j : Fin 3) (z : ℤ) : ℕ :=
  ∑ i, if project j i=z then mass i else 0

theorem delta_formula : ∀ i : Fin 7, delta i=(i.val:ℤ)-1 := by decide +kernel

theorem delta_injective : Function.Injective delta := by
  intro i j hij
  rw [delta_formula, delta_formula] at hij
  apply Fin.ext
  omega

theorem mass_positive : ∀ i, 0<mass i := by decide +kernel

theorem mass_sum : ∑ i, mass i=1000000 := by decide +kernel

theorem projection_x_range : projectionRange 0={0,1,2,3} := by decide +kernel
theorem projection_y_range : projectionRange 1={-2,-1,0,1} := by decide +kernel
theorem projection_sum_range : projectionRange 2={1,2} := by decide +kernel

theorem projection_x_masses :
    projectionMass 0 0=250 ∧ projectionMass 0 1=252371 ∧
      projectionMass 0 2=718973 ∧ projectionMass 0 3=28406 := by decide +kernel

theorem projection_y_masses :
    projectionMass 1 (-2)=250 ∧ projectionMass 1 (-1)=252371 ∧
      projectionMass 1 0=718973 ∧ projectionMass 1 1=28406 := by decide +kernel

theorem projection_sum_masses :
    projectionMass 2 1=448930 ∧ projectionMass 2 2=551070 := by decide +kernel

/-- The projected mass is normalized, on the actual finite image. -/
theorem projection_mass_sum (j : Fin 3) :
    ∑ z ∈ projectionRange j, projectionMass j z=1000000 := by
  fin_cases j <;> decide +kernel

/-- Entropy numerator for a count, with fixed total mass one million. -/
noncomputable def logCost (k : ℕ) : ℝ :=
  (k:ℝ)*Real.log (1000000/(k:ℝ))

noncomputable def sourceCost : ℝ := ∑ i, logCost (mass i)
noncomputable def projectionCost (j : Fin 3) : ℝ :=
  ∑ z ∈ projectionRange j, logCost (projectionMass j z)

/-- Actual Shannon entropy (natural logarithm) of a rational distribution. -/
noncomputable def entropy {α : Type*} (S : Finset α) (m : α→ℕ) : ℝ :=
  -∑ i ∈ S, ((m i:ℝ)/1000000)*Real.log ((m i:ℝ)/1000000)

theorem entropy_eq_scaled {α : Type*} (S : Finset α) (m : α→ℕ) :
    entropy S m=(∑ i ∈ S, logCost (m i))/1000000 := by
  unfold entropy
  rw [sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : m i=0
  · simp [h,logCost]
  · have hn : (m i:ℝ)≠0 := by exact_mod_cast h
    unfold logCost
    rw [Real.log_div hn (by norm_num), Real.log_div (by norm_num) hn]
    ring

noncomputable def sourceEntropy : ℝ := entropy univ mass
noncomputable def projectionEntropy (j : Fin 3) : ℝ :=
  entropy (projectionRange j) (projectionMass j)

theorem sourceCost_eq :
    sourceCost=logCost 250+logCost 28156+logCost 224215+logCost 494758+
      logCost 224215+logCost 28156+logCost 250 := by
  simp [sourceCost,mass,Fin.sum_univ_succ]
  ring

theorem projectionCost_x_eq :
    projectionCost 0=logCost 250+logCost 252371+logCost 718973+logCost 28406 := by
  obtain ⟨h0,h1,h2,h3⟩ := projection_x_masses
  rw [projectionCost,projection_x_range]
  simp [h0,h1,h2,h3]
  ring

theorem projectionCost_y_eq :
    projectionCost 1=logCost 250+logCost 252371+logCost 718973+logCost 28406 := by
  obtain ⟨h0,h1,h2,h3⟩ := projection_y_masses
  rw [projectionCost,projection_y_range]
  simp [h0,h1,h2,h3]
  ring

theorem projectionCost_sum_eq :
    projectionCost 2=logCost 448930+logCost 551070 := by
  obtain ⟨h0,h1⟩ := projection_sum_masses
  rw [projectionCost,projection_sum_range]
  simp [h0,h1]

/-! The exact rational bounds below use ten terms and the native
geometric tail. Their precision is enough for the strict inequality;
no decimal approximate computation is part of the proof. -/

private theorem log_250 : (8294049639985:ℝ)/1000000000000 ≤ Real.log (1000000/250) ∧
    Real.log (1000000/250) ≤ (8294049642460:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 11 (1000000/250) (61/189)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_250 : (2073512409996250:ℝ)/1000000000000 ≤ logCost 250 ∧
    logCost 250 ≤ (2073512410615000:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_250.1 (by norm_num : 0 ≤ (250:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_250.2 (by norm_num : 0 ≤ (250:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_28156 : (3569994803185:ℝ)/1000000000000 ≤ Real.log (1000000/28156) ∧
    Real.log (1000000/28156) ≤ (3569994804262:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 5 (1000000/28156) (1547/29703)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_28156 : (100516773678476860:ℝ)/1000000000000 ≤ logCost 28156 ∧
    logCost 28156 ≤ (100516773708800872:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_28156.1 (by norm_num : 0 ≤ (28156:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_28156.2 (by norm_num : 0 ≤ (28156:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_28406 : (3561154888472:ℝ)/1000000000000 ≤ Real.log (1000000/28406) ∧
    Real.log (1000000/28406) ≤ (3561154889549:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 5 (1000000/28406) (711/14914)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_28406 : (101158165761935632:ℝ)/1000000000000 ≤ logCost 28406 ∧
    logCost 28406 ≤ (101158165792528894:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_28406.1 (by norm_num : 0 ≤ (28406:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_28406.2 (by norm_num : 0 ≤ (28406:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_224215 : (1495149866012:ℝ)/1000000000000 ≤ Real.log (1000000/224215) ∧
    Real.log (1000000/224215) ≤ (1495149866443:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 2 (1000000/224215) (5157/94843)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_224215 : (335235027207880580:ℝ)/1000000000000 ≤ logCost 224215 ∧
    logCost 224215 ≤ (335235027304517245:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_224215.1 (by norm_num : 0 ≤ (224215:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_224215.2 (by norm_num : 0 ≤ (224215:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_252371 : (1376855051887:ℝ)/1000000000000 ≤ Real.log (1000000/252371) ∧
    Real.log (1000000/252371) ≤ (1376855052267:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 1 (1000000/252371) (247629/752371)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_252371 : (347478286299774077:ℝ)/1000000000000 ≤ logCost 252371 ∧
    logCost 252371 ≤ (347478286395675057:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_252371.1 (by norm_num : 0 ≤ (252371:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_252371.2 (by norm_num : 0 ≤ (252371:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_448930 : (800888305388:ℝ)/1000000000000 ≤ Real.log (1000000/448930) ∧
    Real.log (1000000/448930) ≤ (800888305604:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 1 (1000000/448930) (5107/94893)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_448930 : (359542786937834840:ℝ)/1000000000000 ≤ logCost 448930 ∧
    logCost 448930 ≤ (359542787034803720:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_448930.1 (by norm_num : 0 ≤ (448930:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_448930.2 (by norm_num : 0 ≤ (448930:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_494758 : (703686524837:ℝ)/1000000000000 ≤ Real.log (1000000/494758) ∧
    Real.log (1000000/494758) ≤ (703686525053:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 1 (1000000/494758) (2621/497379)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_494758 : (348154537655304446:ℝ)/1000000000000 ≤ logCost 494758 ∧
    logCost 494758 ≤ (348154537762172174:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_494758.1 (by norm_num : 0 ≤ (494758:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_494758.2 (by norm_num : 0 ≤ (494758:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_551070 : (595893436155:ℝ)/1000000000000 ≤ Real.log (1000000/551070) ∧
    Real.log (1000000/551070) ≤ (595893436167:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 0 (1000000/551070) (44893/155107)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_551070 : (328378995861935850:ℝ)/1000000000000 ≤ logCost 551070 ∧
    logCost 551070 ≤ (328378995868548690:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_551070.1 (by norm_num : 0 ≤ (551070:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_551070.2 (by norm_num : 0 ≤ (551070:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩

private theorem log_718973 : (329931474121:ℝ)/1000000000000 ≤ Real.log (1000000/718973) ∧
    Real.log (1000000/718973) ≤ (329931474122:ℝ)/1000000000000 := by
  have h := log_dyadic_bracket 10 0 (1000000/718973) (281027/1718973)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLower, Finset.sum_range_succ]
  · refine h.2.trans ?_
    norm_num [logUpper, Finset.sum_range_succ]

private theorem cost_718973 : (237211821743197733:ℝ)/1000000000000 ≤ logCost 718973 ∧
    logCost 718973 ≤ (237211821743916706:ℝ)/1000000000000 := by
  have hl := mul_le_mul_of_nonneg_left log_718973.1 (by norm_num : 0 ≤ (718973:ℝ))
  have hu := mul_le_mul_of_nonneg_left log_718973.2 (by norm_num : 0 ≤ (718973:ℝ))
  norm_num [logCost] at hl hu ⊢
  exact ⟨hl, hu⟩


theorem sourceCost_lower :
    (1223805164248011826:ℝ)/1000000000000 ≤ sourceCost := by
  rw [sourceCost_eq]
  linarith only [cost_250.1,cost_28156.1,cost_224215.1,cost_494758.1]

/-- Upper control: this particular rational distribution does not certify 1.779. -/
theorem sourceCost_upper :
    sourceCost ≤ (1223805164610038408:ℝ)/1000000000000 := by
  rw [sourceCost_eq]
  linarith only [cost_250.2,cost_28156.2,cost_224215.2,cost_494758.2]

theorem projectionCost_x_lower :
    (687921786214903692:ℝ)/1000000000000 ≤ projectionCost 0 := by
  rw [projectionCost_x_eq]
  linarith only [cost_250.1,cost_252371.1,cost_718973.1,cost_28406.1]

theorem projectionCost_upper (j : Fin 3) :
    projectionCost j ≤ (687921786342735657:ℝ)/1000000000000 := by
  fin_cases j
  · change projectionCost 0 ≤ _
    rw [projectionCost_x_eq]
    linarith only [cost_250.2,cost_252371.2,cost_718973.2,cost_28406.2]
  · change projectionCost 1 ≤ _
    rw [projectionCost_y_eq]
    linarith only [cost_250.2,cost_252371.2,cost_718973.2,cost_28406.2]
  · change projectionCost 2 ≤ _
    rw [projectionCost_sum_eq]
    linarith only [cost_448930.2,cost_551070.2]

theorem projectionCost_positive (j : Fin 3) : 0<projectionCost j := by
  fin_cases j
  · change 0 < projectionCost 0
    rw [projectionCost_x_eq]
    linarith only [cost_250.1,cost_252371.1,cost_718973.1,cost_28406.1]
  · change 0 < projectionCost 1
    rw [projectionCost_y_eq]
    linarith only [cost_250.1,cost_252371.1,cost_718973.1,cost_28406.1]
  · change 0 < projectionCost 2
    rw [projectionCost_sum_eq]
    linarith only [cost_448930.1,cost_551070.1]

/-- The strict rational coefficient beats the reported five-decimal
threshold simultaneously for all three finite projections. -/
theorem cost_ratio_certificate (j : Fin 3) :
    (1778988:ℝ)/1000000*projectionCost j<sourceCost := by
  have h := mul_le_mul_of_nonneg_left (projectionCost_upper j)
    (by norm_num : 0≤(1778988:ℝ)/1000000)
  linarith only [sourceCost_lower,h]

theorem sourceEntropy_eq : sourceEntropy=sourceCost/1000000 :=
  entropy_eq_scaled univ mass

theorem projectionEntropy_eq (j : Fin 3) :
    projectionEntropy j=projectionCost j/1000000 :=
  entropy_eq_scaled (projectionRange j) (projectionMass j)

theorem projectionEntropy_pos (j : Fin 3) : 0<projectionEntropy j := by
  rw [projectionEntropy_eq]
  exact div_pos (projectionCost_positive j) (by norm_num)

/-- Actual normalized Shannon entropy inequality, for every projection. -/
theorem entropy_ratio_certificate (j : Fin 3) :
    (1778988:ℝ)/1000000<sourceEntropy/projectionEntropy j := by
  apply (lt_div_iff₀ (projectionEntropy_pos j)).mpr
  rw [sourceEntropy_eq, projectionEntropy_eq, ← mul_div_assoc]
  exact div_lt_div_of_pos_right (cost_ratio_certificate j) (by norm_num)

/-- The entropy ratio against the maximum of the three projected entropies. -/
theorem entropy_ratio_max :
    (1778988:ℝ)/1000000 <
      sourceEntropy/max (projectionEntropy 0) (max (projectionEntropy 1) (projectionEntropy 2)) := by
  have hpos : 0<max (projectionEntropy 0) (max (projectionEntropy 1) (projectionEntropy 2)) :=
    (projectionEntropy_pos 0).trans_le (le_max_left _ _)
  apply (lt_div_iff₀ hpos).mpr
  have h0 := (lt_div_iff₀ (projectionEntropy_pos 0)).mp (entropy_ratio_certificate 0)
  have h1 := (lt_div_iff₀ (projectionEntropy_pos 1)).mp (entropy_ratio_certificate 1)
  have h2 := (lt_div_iff₀ (projectionEntropy_pos 2)).mp (entropy_ratio_certificate 2)
  rcases le_total (projectionEntropy 1) (projectionEntropy 2) with hy | hy
  · rw [max_eq_right hy]
    rcases le_total (projectionEntropy 0) (projectionEntropy 2) with hx | hx
    · rwa [max_eq_right hx]
    · rwa [max_eq_left hx]
  · rw [max_eq_left hy]
    rcases le_total (projectionEntropy 0) (projectionEntropy 1) with hx | hx
    · rwa [max_eq_right hx]
    · rwa [max_eq_left hx]

/-- Exact mutation control: the very same distribution falls short of
the higher threshold 1.779 already on its x-projection. -/
theorem entropy_ratio_x_lt_1779 :
    sourceEntropy/projectionEntropy 0 < (1779:ℝ)/1000 := by
  apply (div_lt_iff₀ (projectionEntropy_pos 0)).mpr
  rw [sourceEntropy_eq, projectionEntropy_eq, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by norm_num)
  have h := mul_le_mul_of_nonneg_left projectionCost_x_lower
    (by norm_num : 0≤(1779:ℝ)/1000)
  linarith only [sourceCost_upper,h]

#print axioms sourceCost_upper
#print axioms projectionCost_x_lower
#print axioms entropy_ratio_x_lt_1779
#print axioms delta_formula
#print axioms delta_injective
#print axioms mass_positive
#print axioms mass_sum
#print axioms projection_x_range
#print axioms projection_y_range
#print axioms projection_sum_range
#print axioms projection_x_masses
#print axioms projection_y_masses
#print axioms projection_sum_masses
#print axioms projection_mass_sum
#print axioms entropy_eq_scaled
#print axioms sourceCost_eq
#print axioms projectionCost_x_eq
#print axioms projectionCost_y_eq
#print axioms projectionCost_sum_eq
#print axioms sourceCost_lower
#print axioms projectionCost_upper
#print axioms projectionCost_positive
#print axioms cost_ratio_certificate
#print axioms sourceEntropy_eq
#print axioms projectionEntropy_eq
#print axioms projectionEntropy_pos
#print axioms entropy_ratio_certificate
#print axioms entropy_ratio_max
end LemmEntropy
