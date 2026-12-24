/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadCRT
import CapacityNaturalDensity

open Filter Topology
open scoped BigOperators Classical
open CongruenceCovering
open Erdos278.CapacityNaturalDensity
namespace Erdos278.Overload

variable {p n : ℕ}

theorem commonPeriod_positive (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) : 0 < commonPeriod p m := by
  rw [commonPeriod_eq]
  exact Nat.mul_pos hp (Finset.prod_pos (fun i _ => hm i))

theorem commonPeriod_multiple (m : Fin n → ℕ) (i : Fin n) :
    p*m i ∣ commonPeriod p m := by
  rw [commonPeriod_eq]
  exact Nat.mul_dvd_mul_left p (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem integerDensity_count (m : Fin n → ℕ)
    (r : Fin n → Fin (commonPeriod p m)) :
    integerDensity p m r = (coverCount (commonPeriod p m) (fun i => p*m i)
      (fun i => ((r i).val : ℤ)) : ℚ) / commonPeriod p m := by
  classical
  unfold integerDensity
  rw [← covered_eq_coverCount]
  simp only [Erdos278.BareCapacity.covered, Nat.cast_sum, Finset.mem_univ,
    true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem integerDensity_actual (hp : 0 < p) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (r : Fin n → Fin (commonPeriod p m)) :
    HasNatDensity {x : ℕ | Covered (fun i => p*m i) (fun i => ((r i).val : ℤ)) x}
      (integerDensity p m r : ℝ) := by
  have h := hasNatDensity_covered (commonPeriod_positive hp m hm)
    (fun i => p*m i) (commonPeriod_multiple m) (fun i => ((r i).val : ℤ))
  rw [integerDensity_count]
  simpa only [Rat.cast_div,Rat.cast_natCast] using h

/-- Exact natural-density maximum over arbitrary integer residue choices for
p+2 moduli p*m_i. The common factor need not itself be prime; positive
pairwise-coprime cofactors and coprimality to p suffice. -/
theorem exact_natural_two_excess (hp : 2 ≤ p) (m : Labels p → ℕ)
    (hm : ∀ i, 0 < m i) (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hsort : Monotone (weights m)) :
    IsGreatest {δ : ℝ | ∃ a : Labels p → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i => p*m i) a x} δ}
      (((((∑ i, weights m i) -
       min (triple (low (by omega) (weights m) 0) (low (by omega) (weights m) 1)
          (low (by omega) (weights m) 2))
        (low (by omega) (weights m) 0 * low (by omega) (weights m) 3 +
         low (by omega) (weights m) 1 * low (by omega) (weights m) 2)) / p) : ℚ) : ℝ) := by
  classical
  have h := exact_common_prime_two_excess hp m hm hroot hpair hsort
  constructor
  · obtain ⟨r,hr⟩ := h.1
    refine ⟨fun i => ((r i).val : ℤ),?_⟩
    have hg := integerDensity_actual (by omega) m hm r
    rwa [hr] at hg
  · rintro δ ⟨a,ha⟩
    obtain ⟨r,hr⟩ := normalize_to_period (commonPeriod p m)
      (commonPeriod_positive (by omega) m hm) (fun i => p*m i)
      (commonPeriod_multiple m) a
    rw [hr] at ha
    have hreal : δ = (integerDensity p m r : ℝ) :=
      tendsto_nhds_unique ha (integerDensity_actual (by omega) m hm r)
    rw [hreal]
    exact_mod_cast h.2 ⟨r,rfl⟩

#print axioms integerDensity_count
#print axioms integerDensity_actual
#print axioms exact_natural_two_excess
end Erdos278.Overload
