/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadReduction
import OverloadUnordered

open Filter Topology
open scoped BigOperators Classical
open CongruenceCovering Erdos278.CapacityNaturalDensity
namespace Erdos278.Overload

/-- An exact fixed-excess reduction for the real mathematical density.
For p+k moduli with independent coprime cofactors, p≥k, and strictly sorted
reciprocal weights, the search reduces to k fibers and only the 2k lightest
weights, independent of p. Both an original integer residue optimum and a
kernel optimum are constructed, and all original assignments are bounded.
A common factor p need not be prime. -/
theorem exact_general_overload_density {p k : ℕ} (hp : 0 < p) (hkp : k ≤ p)
    (m : Fin (p+k) → ℕ) (hm : ∀ i, 0 < m i)
    (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hsort : StrictMono (weights m)) :
    ∃ g : Fin (2*k) → Fin k,
      (∀ g' : Fin (2*k) → Fin k, totalLoss (weights m ∘ prefixEmbedding hkp) g ≤
        totalLoss (weights m ∘ prefixEmbedding hkp) g') ∧
      IsGreatest {δ : ℝ | ∃ a : Fin (p+k) → ℤ,
        HasNatDensity {x : ℕ | Covered (fun i => p*m i) a x} δ}
        (((((∑ i, weights m i) -
          totalLoss (weights m ∘ prefixEmbedding hkp) g) / p) : ℚ) : ℝ) := by
  classical
  have hw (i : Fin (p+k)) : 0 < weights m i ∧ weights m i ≤ 1 := by
    constructor
    · unfold weights
      have h : (0:ℚ) < m i := by exact_mod_cast hm i
      positivity
    · exact (weight_range m hm i).2
  obtain ⟨f,g,hf,hg,hfg⟩ := exact_collision_reduction hp hkp (weights m) hw hsort
  refine ⟨g,hg,?_⟩
  let C := commonCRT hp m hm hroot hpair
  constructor
  · let r (i : Fin (p+k)) := C.symm (f i,fun j => ⟨0,hm j⟩)
    refine ⟨fun i => ((r i).val : ℤ),?_⟩
    have hfr : (fun i => (C (r i)).1) = f := by funext i; simp [r]
    have hr : integerDensity p m r = ((∑ i,weights m i) -
        totalLoss (weights m ∘ prefixEmbedding hkp) g) / p := by
      rw [integerDensity_eq hp m hm hroot hpair]
      change fiberDensity (weights m) (fun i => (C (r i)).1) = _
      rw [hfr,fiberDensity_eq hp,hfg]
    have hd := integerDensity_actual hp m hm r
    rwa [hr] at hd
  · rintro δ ⟨a,ha⟩
    obtain ⟨r,hr⟩ := normalize_to_period (commonPeriod p m)
      (commonPeriod_positive hp m hm) (fun i => p*m i) (commonPeriod_multiple m) a
    rw [hr] at ha
    have hreal : δ = (integerDensity p m r : ℝ) :=
      tendsto_nhds_unique ha (integerDensity_actual hp m hm r)
    have hrat : integerDensity p m r ≤ ((∑ i,weights m i) -
        totalLoss (weights m ∘ prefixEmbedding hkp) g) / p := by
      rw [integerDensity_eq hp m hm hroot hpair,fiberDensity_eq hp,← hfg]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hf _) _) (by positivity)
    rw [hreal]
    exact_mod_cast hrat

/-- Removing the input ordering entirely: independent cofactors greater
than one must have distinct weights, so a sorting permutation gives the
strictly increasing order required for the exact 2k collision reduction. -/
theorem exact_unordered_general_overload {p k : ℕ} (hp : 0 < p) (hkp : k ≤ p)
    (m : Fin (p+k) → ℕ) (hm : ∀ i, 1 < m i)
    (hroot : ∀ i, p.Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    ∃ e : Equiv.Perm (Fin (p+k)), StrictMono (weights m ∘ e) ∧
      ∃ g : Fin (2*k) → Fin k,
        (∀ g' : Fin (2*k) → Fin k,
          totalLoss (weights m ∘ e ∘ prefixEmbedding hkp) g ≤
            totalLoss (weights m ∘ e ∘ prefixEmbedding hkp) g') ∧
        IsGreatest {δ : ℝ | ∃ a : Fin (p+k) → ℤ,
          HasNatDensity {x : ℕ | Covered (fun i => p*m i) a x} δ}
          (((((∑ i, weights m (e i)) -
            totalLoss (weights m ∘ e ∘ prefixEmbedding hkp) g) / p) : ℚ) : ℝ) := by
  obtain ⟨e,he⟩ := sort_weights (weights m)
  have hinj : Function.Injective (weights m) := by
    intro i j h
    by_contra hij
    have heq : (m i : ℚ) = (m j : ℚ) := inv_inj.mp (by simpa [weights,one_div] using h)
    have heq' : m i = m j := by exact_mod_cast heq
    have hc := hpair i j hij
    rw [heq',Nat.coprime_self] at hc
    have hgt := hm j
    omega
  have hstrict := he.strictMono_of_injective (hinj.comp e.injective)
  obtain ⟨g,hg,hd⟩ := exact_general_overload_density hp hkp (m ∘ e)
    (fun i => lt_trans (by decide : 0 < 1) (hm (e i)))
    (fun i => hroot (e i)) (fun i j hij => hpair _ _ (e.injective.ne hij)) hstrict
  refine ⟨e,hstrict,g,hg,?_⟩
  rw [← reindex_natDensity_values (fun i => p*m i) e]
  exact hd

/-- The search space after sorting is independent of p, including k=0. -/
theorem kernel_search_size (k : ℕ) :
    Fintype.card (Fin (2*k) → Fin k) = k^(2*k) := by
  simp

#print axioms exact_general_overload_density
#print axioms exact_unordered_general_overload
#print axioms kernel_search_size
end Erdos278.Overload
