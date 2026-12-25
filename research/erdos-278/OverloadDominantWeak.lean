/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadDominantAnchors
import Mathlib.Data.Nat.GCD.BigOperators

open Filter Topology
open Finset
open scoped BigOperators Classical
open CongruenceCovering Erdos278.CapacityNaturalDensity

namespace Erdos278.Overload
variable {p n : ℕ}

/-- In actual coprime cofactor data, an anchor miss factor cannot equal
the miss product of any disjoint set. Clearing denominators and Euclid's
lemma would force the anchor denominator to divide its predecessor. -/
theorem coproduct_anchor_no_equality (m : Fin n → ℕ)
    (hm : ∀ i, 1 < m i)
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (a : Fin n) (T : Finset (Fin n)) (ha : a ∉ T) :
    1-weights m a ≠ ∏ i ∈ T, (1-weights m i) := by
  intro he
  have hm0 (i : Fin n) : (m i : ℚ) ≠ 0 := by
    have hh : (0 : ℚ) < m i := by exact_mod_cast (lt_trans (by decide : 0 < 1) (hm i))
    exact hh.ne'
  have hfac (i : Fin n) : 1-weights m i = ((m i-1 : ℕ):ℚ)/(m i : ℚ) := by
    unfold weights
    rw [Nat.cast_sub (by have := hm i; omega),Nat.cast_one]
    field_simp [hm0 i]
  have he' : ((m a-1 : ℕ):ℚ)/(m a : ℚ) =
      ((∏ i ∈ T, (m i-1 : ℕ) : ℕ):ℚ)/((∏ i ∈ T, m i : ℕ):ℚ) := by
    simpa only [hfac,Finset.prod_div_distrib,Nat.cast_prod] using he
  have hpos : 0 < ∏ i ∈ T, m i :=
    Finset.prod_pos fun i _ => lt_trans (by decide : 0 < 1) (hm i)
  have hqpos : (0:ℚ) < ((∏ i ∈ T, m i : ℕ):ℚ) := by exact_mod_cast hpos
  have heq := (div_eq_div_iff (hm0 a) hqpos.ne').mp he'
  have hnat : (m a-1) * (∏ i ∈ T,m i) = (∏ i ∈ T,(m i-1)) * m a := by exact_mod_cast heq
  have hdvd : m a ∣ (m a-1)*(∏ i ∈ T,m i) :=
    ⟨∏ i ∈ T,(m i-1), by simpa [mul_comm] using hnat⟩
  have hcop : Nat.Coprime (m a) (∏ i ∈ T,m i) := Nat.coprime_prod_right_iff.mpr
    (fun i hi => hpair a i (fun e => ha (e.symm ▸ hi)))
  have hh : m a ∣ m a-1 := hcop.dvd_mul_right.mp hdvd
  have hmA := hm a
  have hle := Nat.le_of_dvd (show 0 < m a-1 by omega) hh
  omega

/-- Weak dominance is sufficient for actual congruence data, although
the arbitrary rational-weight exchange theorem uses strict dominance.
This arithmetic adapter rules out equality rather than assuming tie
breaking properties of the abstract partition problem. -/
theorem exact_weak_dominant_anchors_density (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 1 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (H : Finset (Fin n)) (hc : H.card+1 = p)
    (hdom : ∀ a ∈ H, 1-weights m a ≤ ∏ i ∈ univ \ H, (1-weights m i)) :
    IsGreatest {δ : ℝ | ∃ b : Fin n → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i => p*m i) b x} δ}
      (anchorsValue p (weights m) H : ℝ) := by
  apply exact_dominant_anchors_density hp m hm hroot hpair H hc
  intro a ha
  exact lt_of_le_of_ne (hdom a ha)
    (coproduct_anchor_no_equality m hm hpair a (univ \ H) (by simp [ha]))

#print axioms coproduct_anchor_no_equality
#print axioms exact_weak_dominant_anchors_density
end Erdos278.Overload
