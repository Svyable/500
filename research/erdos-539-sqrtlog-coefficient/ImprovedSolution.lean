/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
Modifications Copyright 2026 Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Literal zero-inclusive Formal Conjectures threshold definition is reproduced
from FormalConjectures/ErdosProblems/539.lean (Apache-2.0; the Formal Conjectures Authors).
Modified by Svyable: sharper explicit coefficient 1/64, retaining Nistal's geometry and compression. This is not the unknown exact multiplicative order.
-/
module
public import ImprovedNumber
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539

def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, A.card = n →
  m ≤ ((A ×ˢ A).image fun (a,b) ↦ a / a.gcd b).card

noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

end Erdos539

namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators

lemma zero_inclusive_log_64 (A:Finset ℕ) (hbig:BigS+1≤lnCard A) :
    lnCard A/2+Real.sqrt (lnCard A)/64≤lnCard (cofactors A) := by
  have hcard : 2≤A.card := by
    by_contra h
    have hc : A.card≤1 := by omega
    have hzero : A.card=0∨A.card=1 := by omega
    rcases hzero with hz|ho
    · simp [lnCard,hz] at hbig
      nlinarith [bigS_ge_one]
    · simp [lnCard,ho] at hbig
      nlinarith [bigS_ge_one]
  let B := A.erase 0
  have hBA : B⊆A := Finset.erase_subset _ _
  have hBpos : ∀ b∈B,0<b := by
    intro b hb
    exact Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
  have hBcard : A.card≤2*B.card := by
    by_cases hz:0∈A
    · unfold B
      rw [Finset.card_erase_of_mem hz]
      omega
    · unfold B
      rw [Finset.erase_eq_self.mpr hz]
      omega
  have hBn : B.Nonempty := Finset.card_pos.mp (by
    by_contra h
    omega)
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hlog := log_nat_le hAn.card_pos hBcard
  rw [log_nat_mul 2 _ (by decide) hBn.card_pos] at hlog
  norm_num at hlog
  have hBbig : BigS≤lnCard B := by
    unfold lnCard at hbig ⊢
    linarith [log2_bounds.2]
  have hBbound := positive_cofactor_log_60 B hBpos hBbig
  have hQmono := lnCard_mono (cofactors_nonempty hBn) (cofactors_mono hBA)
  have hs : 0≤lnCard A := lnCard_nonneg hAn
  have hb : 0≤lnCard B := lnCard_nonneg hBn
  have hrootbig : 64000≤Real.sqrt (lnCard A) :=
    bigS_sqrt_large (by linarith)
  have hsl : (99/100:ℝ)^2*lnCard A≤lnCard B := by
    have hBig : (100:ℝ)≤BigS := by norm_num [BigS]
    have h₁ : 100≤lnCard A := by linarith
    unfold lnCard at *
    linarith [log2_bounds.2]
  have hr : (99/100:ℝ)*Real.sqrt (lnCard A)≤Real.sqrt (lnCard B) := by
    by_contra h
    have hlt : Real.sqrt (lnCard B)<(99/100:ℝ)*Real.sqrt (lnCard A) := lt_of_not_ge h
    have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : (2:ℕ)≠0)
    rw [Real.sq_sqrt hb] at hsq
    nlinarith [Real.sq_sqrt hs]
  unfold lnCard at *
  linarith [hBbound,hQmono,hlog,hr,hrootbig,log2_bounds.2]

lemma zero_inclusive_lower_64 (A:Finset ℕ) (hbig:BigS+1≤lnCard A) :
    Real.sqrt (A.card:ℝ)*Real.exp (Real.sqrt (Real.log (A.card:ℝ))/64)≤
      (cofactors A).card := by
  have hAn : A.Nonempty := Finset.card_pos.mp (by
    by_contra h
    have hz : A.card=0 := by omega
    unfold lnCard at hbig
    simp [hz] at hbig
    nlinarith [bigS_ge_one])
  have h := Real.exp_le_exp.mpr (zero_inclusive_log_64 A hbig)
  unfold lnCard at h
  rw [Real.exp_add,Real.exp_half,Real.exp_log (card_pos_real hAn),
      Real.exp_log (card_pos_real (cofactors_nonempty hAn))] at h
  exact h

lemma lowerBounds_bdd (n:ℕ) :
    BddAbove {m:ℕ | Erdos539.IsCofactorLowerBound n m} := by
  refine ⟨n*n,?_⟩
  intro m hm
  have h := hm (Finset.range n) (Finset.card_range n)
  exact h.trans (by
    change (cofactors (Finset.range n)).card≤n*n
    have hc : (cofactors (Finset.range n)).card≤
        ((Finset.range n)×ˢ(Finset.range n)).card := Finset.card_image_le
    simpa using hc)

/-- Matching lower logarithmic correction for the actual zero-inclusive threshold. -/
theorem erdos539_sqrtlog_lower_64 :
    ∃ c:ℝ,0<c ∧ ∃ N:ℕ,∀ n≥N,
      Real.sqrt (n:ℝ)*Real.exp (c*Real.sqrt (Real.log (n:ℝ)))≤
        (Erdos539.cofactorThreshold n:ℝ) := by
  refine ⟨1/64,by norm_num,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge (Real.exp (BigS+1))
  refine ⟨N,?_⟩
  intro n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hnp : (0:ℝ)<n := (Real.exp_pos _).trans_le (hN.trans hnR)
  have hlog := Real.log_le_log (Real.exp_pos _) (hN.trans hnR)
  rw [Real.log_exp] at hlog
  let T := Real.sqrt (n:ℝ)*Real.exp ((1/64:ℝ)*Real.sqrt (Real.log (n:ℝ)))
  let m : ℕ := ⌈T⌉₊
  have hm : Erdos539.IsCofactorLowerBound n m := by
    intro A hA
    have hbig : BigS+1≤lnCard A := by unfold lnCard;rw [hA];exact hlog
    have hb := zero_inclusive_lower_64 A hbig
    rw [hA] at hb
    change m≤(cofactors A).card
    apply Nat.ceil_le.mpr
    unfold T
    simpa [div_eq_mul_inv,mul_comm] using hb
  have hsup : m≤Erdos539.cofactorThreshold n :=
    le_csSup (lowerBounds_bdd n) hm
  calc
    T≤(m:ℝ) := Nat.le_ceil _
    _≤(Erdos539.cofactorThreshold n:ℝ) := by exact_mod_cast hsup

#print axioms finite_log_growth
#print axioms small_projection
#print axioms positive_cofactor_log_60
#print axioms zero_inclusive_log_64
#print axioms zero_inclusive_lower_64
#print axioms erdos539_sqrtlog_lower_64


end
end Erdos539Sharp

