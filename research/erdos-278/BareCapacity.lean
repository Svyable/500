/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UnorderedCapacity
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators Classical
open Erdos278.CapacityCRT Erdos278.UnorderedCapacity
namespace Erdos278.BareCapacity
variable {ι : Type*} [DecidableEq ι]

/-- Count the covered residues of a finite family of actual moduli d,
not a supplied factor or rank representation. -/
noncomputable def covered (L : ℕ) (events : Finset ι) (d : ι → ℕ)
    (r : ι → Fin L) : ℕ := by
  classical
  exact ∑ x : Fin L, if ∃ i ∈ events, x.val % d i = (r i).val % d i then 1 else 0

/-- The weighted independence polynomial of the noncoprime-modulus graph. -/
noncomputable def coprimeProportion (events : Finset ι) (d : ι → ℕ) : ℚ := by
  classical
  exact ∑ t : events.powerset.filter (·.Nonempty),
    if (t.val : Set ι).Pairwise (fun i j => (d i).Coprime (d j))
    then (-1 : ℚ) ^ (t.val.card+1) / ((∏ i ∈ t.val, d i : ℕ) : ℚ)
    else 0

/-- Recover a divisor's factorization by restricting the ambient prime
coordinates to those which divide it. Handles the modulus 1 as well. -/
theorem reconstruct_modulus (L d : ℕ) (hL : 0 < L) (hd : d ∣ L) :
    (∏ k : ↥L.primeFactors, if (k : ℕ) ∣ d then
      (k : ℕ) ^ d.factorization (k : ℕ) else 1) = d := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    have h0 := Nat.zero_dvd.mp hd
    omega
  calc
    _ = ∏ k : ↥L.primeFactors, (k : ℕ) ^ d.factorization (k : ℕ) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : (k : ℕ) ∣ d
      · simp [hk]
      · simp [hk,Nat.factorization_eq_zero_of_not_dvd hk]
    _ = ∏ k ∈ L.primeFactors, k ^ d.factorization k := Finset.prod_coe_sort L.primeFactors (fun k => k ^ d.factorization k)
    _ = ∏ k ∈ d.primeFactors, k ^ d.factorization k := by
      symm
      apply Finset.prod_subset
      · intro k hk
        obtain ⟨hpk,hkd,_⟩ := Nat.mem_primeFactors.mp hk
        exact Nat.mem_primeFactors.mpr ⟨hpk,hkd.trans hd,ne_of_gt hL⟩
      · intro k hkL hk
        have hpk := (Nat.mem_primeFactors.mp hkL).1
        have hn : ¬ k ∣ d := fun h => hk (Nat.mem_primeFactors.mpr ⟨hpk,h,hd0⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hn]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm

/-- The exact capacity-class density on any positive common period,
stated directly in terms of actual moduli and a capacity inequality for
each prime factor of L. All prime coordinates, exponents, rankings,
moduli and the CRT witness are derived inside the proof. -/
theorem exact_maximum_of_prime_capacity
    (L : ℕ) (hL : 0 < L) (events : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ events, d i ∣ L)
    (hcap : ∀ p ∈ L.primeFactors,
      (∑ i ∈ events.filter (fun i => p ∣ d i),
        p ^ L.factorization p / p ^ (d i).factorization p) ≤ p ^ L.factorization p) :
    (∀ old : ι → Fin L, (covered L events d old : ℚ) / L ≤ coprimeProportion events d) ∧
    ∃ r : ι → Fin L, (covered L events d r : ℚ) / L = coprimeProportion events d := by
  classical
  let κ := ↥L.primeFactors
  let p : κ → ℕ := Subtype.val
  let E : κ → ℕ := fun k => L.factorization (p k)
  let active : κ → Finset ι := fun k => events.filter (fun i => p k ∣ d i)
  let a : κ → ι → ℕ := fun k i => (d i).factorization (p k)
  have hd0 (i : ι) (hi : i ∈ events) : d i ≠ 0 := by
    intro hz
    have hh := hd i hi
    rw [hz] at hh
    exact (ne_of_gt hL) (Nat.zero_dvd.mp hh)
  have hprime (k : κ) : (p k).Prime := (Nat.mem_primeFactors.mp k.property).1
  have hp (k : κ) : 1 < p k := (hprime k).one_lt
  have hc (i j : κ) (hij : i ≠ j) : (p i).Coprime (p j) := by
    rw [(hprime i).coprime_iff_not_dvd]
    intro h
    have heq : p j = p i := ((hprime j).dvd_iff_eq (hprime i).ne_one).mp h
    exact hij (Subtype.ext heq.symm)
  have he (k : κ) (i : ι) (hi : i ∈ active k) : a k i ≤ E k :=
    ((Nat.factorization_le_iff_dvd (hd0 i (Finset.mem_filter.mp hi).1) (ne_of_gt hL)).mpr
      (hd i (Finset.mem_filter.mp hi).1)) (p k)
  have hpos (k : κ) (i : ι) (hi : i ∈ active k) : 0 < a k i :=
    (hprime k).factorization_pos_of_dvd (hd0 i (Finset.mem_filter.mp hi).1)
      (Finset.mem_filter.mp hi).2
  have hcap' (k : κ) : (∑ i ∈ active k, p k ^ E k / p k ^ a k i) ≤ p k ^ E k :=
    hcap (p k) k.property
  have hperiod : period p E = L := (Nat.prod_primeFactors_coe_pow_factorization (ne_of_gt hL)).symm
  have hmod (i : ι) (hi : i ∈ events) : directModulus p active a i = d i := by
    unfold directModulus
    rw [Finset.prod_filter]
    change (∏ k : ↥L.primeFactors, if i ∈ events.filter (fun j => (k : ℕ) ∣ d j) then
      (k : ℕ) ^ (d i).factorization (k : ℕ) else 1) = d i
    simp only [Finset.mem_filter,hi,true_and]
    exact reconstruct_modulus L (d i) hL (hd i hi)
  have hscore (r : ι → Fin (period p E)) :
      directScore p E active a events r = covered L events d (fun i => Fin.cast hperiod (r i)) := by
    unfold directScore covered
    apply Fintype.sum_equiv (finCongr hperiod)
    intro x
    have heq : (∃ i ∈ events, x.val % directModulus p active a i =
        (r i).val % directModulus p active a i) ↔
        (∃ i ∈ events, x.val % d i = (r i).val % d i) := by
      constructor <;> rintro ⟨i,hi,h⟩
      · exact ⟨i,hi,by simpa only [hmod i hi] using h⟩
      · exact ⟨i,hi,by rwa [hmod i hi]⟩
    change (if ∃ i ∈ events, x.val % directModulus p active a i =
        (r i).val % directModulus p active a i then (1:ℕ) else 0) = _
    simp [heq]
  have hvalue : directDensity p active a events = coprimeProportion events d := by
    unfold directDensity coprimeProportion
    apply Finset.sum_congr rfl
    intro t _
    have hsub : t.val ⊆ events := Finset.mem_powerset.mp (Finset.mem_filter.mp t.property).1
    have hcop : (t.val : Set ι).Pairwise (fun i j =>
        (directModulus p active a i).Coprime (directModulus p active a j)) ↔
        (t.val : Set ι).Pairwise (fun i j => (d i).Coprime (d j)) := by
      constructor <;> intro h i hi j hj hij
      · simpa only [hmod i (hsub hi),hmod j (hsub hj)] using h hi hj hij
      · rw [hmod i (hsub hi),hmod j (hsub hj)]
        exact h hi hj hij
    have hprod : (∏ i ∈ t.val, directModulus p active a i) = ∏ i ∈ t.val, d i :=
      Finset.prod_congr rfl (fun i hi => hmod i (hsub hi))
    simp only [hcop,hprod]
  have h := unordered_capacity_density_formula p E active a events hp hc he hpos hcap'
  rw [hvalue] at h
  constructor
  · intro old
    have hh := h.1 (fun i => Fin.cast hperiod.symm (old i))
    rw [hscore] at hh
    simpa [hperiod] using hh
  · obtain ⟨r,hr⟩ := h.2
    refine ⟨fun i => Fin.cast hperiod (r i),?_⟩
    rw [hscore] at hr
    simpa [hperiod] using hr

omit [DecidableEq ι] in
/-- The integer capacity budget is exactly the traditional reciprocal
Kraft capacity, not a rounded surrogate. -/
theorem capacity_iff_reciprocal (p E : ℕ) (hp : 0 < p) (s : Finset ι)
    (a : ι → ℕ) (he : ∀ i ∈ s, a i ≤ E) :
    (∑ i ∈ s, p^E / p^(a i)) ≤ p^E ↔
      (∑ i ∈ s, (1 : ℚ) / (p : ℚ)^(a i)) ≤ 1 := by
  have hP : 0 < (p : ℚ)^E := pow_pos (by exact_mod_cast hp) _
  have ht (i : ι) (hi : i ∈ s) :
      ((p^E / p^(a i) : ℕ) : ℚ) = (p : ℚ)^E * (1 / (p : ℚ)^(a i)) := by
    have hdvd : p^(a i) ∣ p^E := pow_dvd_pow _ (he i hi)
    have hmul : ((p^E / p^(a i) : ℕ) : ℚ) * (p : ℚ)^(a i) = (p : ℚ)^E := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hnonzero : (p : ℚ)^(a i) ≠ 0 := ne_of_gt (pow_pos (by exact_mod_cast hp) _)
    have hq := (eq_div_iff hnonzero).mpr hmul
    rw [hq]
    ring
  have heq : ((∑ i ∈ s, p^E / p^(a i) : ℕ) : ℚ) =
      (p : ℚ)^E * (∑ i ∈ s, (1 : ℚ) / (p : ℚ)^(a i)) := by
    rw [Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl ht
  constructor
  · intro h
    have hh : ((∑ i ∈ s, p^E / p^(a i) : ℕ) : ℚ) ≤ (p : ℚ)^E := by exact_mod_cast h
    rw [heq] at hh
    exact le_of_mul_le_mul_left (by simpa using hh) hP
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hP.le
    rw [← heq,mul_one] at hh
    exact_mod_cast hh

/-- Direct formulation using the ordinary reciprocal prime-power capacity
criterion, with neither factor ranks nor a CRT representation as hypotheses. -/
theorem exact_maximum_of_reciprocal_capacity
    (L : ℕ) (hL : 0 < L) (events : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ events, d i ∣ L)
    (hcap : ∀ p ∈ L.primeFactors,
      (∑ i ∈ events.filter (fun i => p ∣ d i),
        (1 : ℚ) / (p : ℚ) ^ (d i).factorization p) ≤ 1) :
    (∀ old : ι → Fin L, (covered L events d old : ℚ) / L ≤ coprimeProportion events d) ∧
    ∃ r : ι → Fin L, (covered L events d r : ℚ) / L = coprimeProportion events d := by
  apply exact_maximum_of_prime_capacity L hL events d hd
  intro p hp
  apply (capacity_iff_reciprocal p (L.factorization p) (Nat.prime_of_mem_primeFactors hp).pos
    (events.filter (fun i => p ∣ d i)) (fun i => (d i).factorization p) ?_).mpr (hcap p hp)
  intro i hi
  have hh := hd i (Finset.mem_filter.mp hi).1
  have hdi : d i ≠ 0 := by
    intro hz
    rw [hz] at hh
    exact (ne_of_gt hL) (Nat.zero_dvd.mp hh)
  exact ((Nat.factorization_le_iff_dvd hdi (ne_of_gt hL)).mpr hh) p

/-- No supplied period either: choose the product of the moduli, which
is a common period and is positive for a positive-modulus family. -/
theorem exact_maximum_for_positive_moduli
    (events : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ events, 0 < d i)
    (hcap : ∀ p : ℕ, p.Prime →
      (∑ i ∈ events.filter (fun i => p ∣ d i),
        (1 : ℚ) / (p : ℚ) ^ (d i).factorization p) ≤ 1) :
    (∀ old : ι → Fin (∏ i ∈ events, d i),
      (covered (∏ i ∈ events, d i) events d old : ℚ) / (∏ i ∈ events, (d i : ℕ)) ≤
        coprimeProportion events d) ∧
    ∃ r : ι → Fin (∏ i ∈ events, d i),
      (covered (∏ i ∈ events, d i) events d r : ℚ) / (∏ i ∈ events, (d i : ℕ)) =
        coprimeProportion events d := by
  apply exact_maximum_of_reciprocal_capacity
  · exact Finset.prod_pos hd
  · intro i hi
    exact Finset.dvd_prod_of_mem _ hi
  · intro p hp
    exact hcap p (Nat.prime_of_mem_primeFactors hp)

#print axioms exact_maximum_for_positive_moduli
#print axioms capacity_iff_reciprocal
#print axioms exact_maximum_of_reciprocal_capacity
#print axioms reconstruct_modulus
#print axioms exact_maximum_of_prime_capacity
end Erdos278.BareCapacity
