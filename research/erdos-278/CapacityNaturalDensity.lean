/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BareCapacity
import Spectrum

open Filter Topology
open scoped BigOperators Classical
open CongruenceCovering Erdos278.BareCapacity
namespace Erdos278.CapacityNaturalDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The integer period count from the optimizer is the same as the
original congruence-covering definition. -/
theorem covered_eq_coverCount (L : ℕ) (d : ι → ℕ) (r : ι → Fin L) :
    covered L Finset.univ d r = coverCount L d (fun i => ((r i).val : ℤ)) := by
  classical
  unfold covered coverCount
  rw [Finset.card_filter]
  simp only [Finset.mem_univ,true_and,Covered,Int.natCast_modEq_iff,Nat.ModEq]
  exact Fin.sum_univ_eq_sum_range (fun x =>
    if ∃ i, x % d i = (r i).val % d i then (1:ℕ) else 0) L

omit [Fintype ι] [DecidableEq ι] in
/-- Every integer residue assignment is equivalent to an assignment in any
positive common period. This includes negative residues. -/
theorem normalize_to_period (L : ℕ) (hL : 0 < L) (d : ι → ℕ)
    (hd : ∀ i, d i ∣ L) (a : ι → ℤ) :
    ∃ r : ι → Fin L,
      {x : ℕ | Covered d a x} = {x : ℕ | Covered d (fun i => ((r i).val : ℤ)) x} := by
  classical
  have hL' : (0:ℤ) < L := by exact_mod_cast hL
  let r : ι → Fin L := fun i =>
    ⟨(a i % (L:ℤ)).toNat, by
      have hlt := Int.emod_lt_of_pos (a i) hL'
      omega⟩
  have hmod (i : ι) : a i ≡ (r i).val [ZMOD (d i : ℤ)] := by
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (hd i))
    change a i % (L:ℤ) = ((a i % (L:ℤ)).toNat : ℤ) % (L:ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hL'.ne'),Int.emod_emod]
  refine ⟨r,?_⟩
  ext x
  change Covered d a x ↔ Covered d (fun i => ((r i).val : ℤ)) x
  unfold Covered
  exact exists_congr (fun i => ⟨fun h => h.trans (hmod i),fun h => h.trans (hmod i).symm⟩)

/-- The actual natural-density maximum, over all integer residues, under
the reciprocal prime-power capacity condition. All parts of the count,
optimizer, period limit and formula are proved in the kernel. -/
theorem exact_natural_density_of_capacity
    (L : ℕ) (hL : 0 < L) (d : ι → ℕ) (hd : ∀ i, d i ∣ L)
    (hcap : ∀ p ∈ L.primeFactors,
      (∑ i ∈ (Finset.univ : Finset ι).filter (fun i => p ∣ d i),
        (1 : ℚ) / (p : ℚ) ^ (d i).factorization p) ≤ 1) :
    IsGreatest {δ : ℝ | ∃ a : ι → ℤ, HasNatDensity {x : ℕ | Covered d a x} δ}
      (coprimeProportion Finset.univ d : ℝ) := by
  classical
  obtain ⟨hupper,r,hr⟩ := exact_maximum_of_reciprocal_capacity L hL
    (Finset.univ : Finset ι) d (fun i _ => hd i) hcap
  constructor
  · refine ⟨fun i => ((r i).val : ℤ),?_⟩
    have hh := hasNatDensity_covered hL d hd (fun i => ((r i).val : ℤ))
    rw [← covered_eq_coverCount] at hh
    have hr' : (covered L Finset.univ d r : ℝ) / L =
        (coprimeProportion Finset.univ d : ℝ) := by
        have hc := congrArg (fun q : ℚ => (q : ℝ)) hr
        simpa only [Rat.cast_div,Rat.cast_natCast] using hc
    rwa [hr'] at hh
  · rintro δ ⟨a,ha⟩
    obtain ⟨r,hr⟩ := normalize_to_period L hL d hd a
    rw [hr] at ha
    have hh := hasNatDensity_covered hL d hd (fun i => ((r i).val : ℤ))
    rw [← covered_eq_coverCount] at hh
    have hδ : δ = (covered L Finset.univ d r : ℝ) / L := tendsto_nhds_unique ha hh
    rw [hδ]
    have hc : (((covered L Finset.univ d r : ℚ) / L : ℚ) : ℝ) ≤
        (coprimeProportion Finset.univ d : ℝ) := by exact_mod_cast hupper r
    simpa only [Rat.cast_div,Rat.cast_natCast] using hc

/-- Direct capacity-class variant in the original Erdős #278 language:
a finite set of positive integer moduli, using its product as common
period, and no auxiliary numerical representations or rank hypotheses. -/
theorem erdos_278_capacity_class (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n)
    (hcap : ∀ p : ℕ, p.Prime →
      (∑ i ∈ (Finset.univ : Finset (↥A)).filter (fun i : ↥A => p ∣ (i : ℕ)),
        (1 : ℚ) / (p : ℚ) ^ ((i : ↥A) : ℕ).factorization p) ≤ 1) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i : ↥A => (i : ℕ)) a x} δ}
      (coprimeProportion Finset.univ (fun i : ↥A => (i : ℕ)) : ℝ) := by
  let L := ∏ i : ↥A, (i : ℕ)
  apply exact_natural_density_of_capacity L
  · unfold L
    exact Finset.prod_pos (fun i _ => hA i i.property)
  · intro i
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  · intro p hp
    exact hcap p (Nat.prime_of_mem_primeFactors hp)

#print axioms covered_eq_coverCount
#print axioms normalize_to_period
#print axioms exact_natural_density_of_capacity
#print axioms erdos_278_capacity_class
end Erdos278.CapacityNaturalDensity
