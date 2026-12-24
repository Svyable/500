/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CapacityFormula
import Mathlib.Data.List.Sort
import Mathlib.Data.List.NodupEquivFin

open scoped BigOperators Classical
open Erdos278.KraftPacking Erdos278.ProductOptimizer Erdos278.CapacityCRT
open Erdos278.CapacityFormula
namespace Erdos278.UnorderedCapacity

variable {ι : Type*} [DecidableEq ι]

/-- Every finite family of labelled exponents has a monotone local list
with faithful, injective ranks, and exactly the same capacity budget.
The extension after the final index is E; the empty family is allowed. -/
theorem rank_exponents (s : Finset ι) (a : ι → ℕ) (p E : ℕ)
    (hb : ∀ i ∈ s, a i ≤ E) :
    ∃ n : ℕ, ∃ e : ℕ → ℕ, ∃ rank : ι → ℕ,
      (∀ j, e j ≤ E) ∧ Monotone e ∧
      (∀ i ∈ s, rank i < n) ∧ (s : Set ι).InjOn rank ∧
      (∀ i ∈ s, e (rank i) = a i) ∧
      (∑ j ∈ Finset.range n, p^E / p^(e j)) =
        ∑ i ∈ s, p^E / p^(a i) := by
  classical
  let cmp : ι → ι → Bool := fun i j => decide (a i ≤ a j)
  let xs := s.toList.mergeSort cmp
  have hperm : xs.Perm s.toList := List.mergeSort_perm _ _
  have hmem (i : ι) : i ∈ xs ↔ i ∈ s := hperm.mem_iff.trans Finset.mem_toList
  have hsort : xs.Pairwise (fun i j => a i ≤ a j) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (fun i j k hij hjk => by simp [cmp] at hij hjk ⊢; exact hij.trans hjk)
      (fun i j => by simp [cmp]; exact le_total _ _)
      s.toList
    simpa [cmp,xs] using h
  let e (j : ℕ) : ℕ := if h : j < xs.length then a xs[j] else E
  let rank : ι → ℕ := fun i => xs.idxOf i
  have hbound : ∀ j, e j ≤ E := by
    intro j
    unfold e
    split_ifs with h
    · exact hb _ ((hmem _).mp (List.getElem_mem h))
    · exact le_rfl
  have hrank (i : ι) (hi : i ∈ s) : rank i < xs.length :=
    List.idxOf_lt_length_iff.mpr ((hmem i).mpr hi)
  have hfaithful (i : ι) (hi : i ∈ s) : e (rank i) = a i := by
    simp only [e,dite_eq_left (hrank i hi),rank]
    rw [List.getElem_idxOf]
  refine ⟨xs.length,e,rank,hbound,?_,hrank,?_,hfaithful,?_⟩
  · intro i j hij
    by_cases hj : j < xs.length
    · have hi : i < xs.length := hij.trans_lt hj
      by_cases he : i=j
      · subst j; exact le_rfl
      · simp only [e,dite_eq_left hi,dite_eq_left hj]
        exact hsort.rel_getElem_of_lt hi hj (by omega)
    · rw [show e j = E by simp [e,hj]]
      exact hbound i
  · intro i hi j _ hij
    exact (List.idxOf_inj ((hmem i).mpr hi)).mp hij
  · calc
      _ = ∑ j : Fin xs.length, p^E / p^(e j.val) := (Fin.sum_univ_eq_sum_range _ _).symm
      _ = ∑ j : Fin xs.length, p^E / p^(a xs[j.val]) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [e,j.isLt]
      _ = (xs.map (fun i => p^E / p^(a i))).sum := Fin.sum_univ_fun_getElem xs (fun i => p^E / p^(a i))
      _ = (s.toList.map (fun i => p^E / p^(a i))).sum := (hperm.map _).sum_eq
      _ = _ := Finset.sum_map_toList _ _

section Direct
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (p E : κ → ℕ) (active : κ → Finset ι) (a : κ → ι → ℕ)

/-- Actual modulus directly from the exponent table, with no ranking data. -/
def directModulus (i : ι) : ℕ :=
  ∏ k ∈ Finset.univ.filter (fun k => i ∈ active k), p k ^ a k i

/-- Covered integer-period count for moduli specified directly. -/
noncomputable def directScore (events : Finset ι) (r : ι → Fin (period p E)) : ℕ := by
  classical
  exact ∑ x : Fin (period p E), if ∃ i ∈ events,
    x.val % directModulus p active a i = (r i).val % directModulus p active a i then 1 else 0

/-- The signed reciprocal products over actual pairwise-coprime subfamilies. -/
noncomputable def directDensity (events : Finset ι) : ℚ := by
  classical
  exact ∑ t : events.powerset.filter (·.Nonempty),
    if (t.val : Set ι).Pairwise (fun i j =>
      (directModulus p active a i).Coprime (directModulus p active a j))
    then (-1 : ℚ) ^ (t.val.card+1) /
      ((∏ i ∈ t.val, directModulus p active a i : ℕ) : ℚ) else 0

/-- Exact capacity-class density without any ordering or rank hypotheses.
All local ranks are constructed from the unordered finite active sets.
Positive pairwise coprime bases greater than one suffice. -/
theorem unordered_capacity_density_formula (events : Finset ι)
    (hp : ∀ k, 1 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k i, i ∈ active k → a k i ≤ E k)
    (hpos : ∀ k i, i ∈ active k → 0 < a k i)
    (hcap : ∀ k, (∑ i ∈ active k, p k ^ E k / p k ^ a k i) ≤ p k ^ E k) :
    (∀ old : ι → Fin (period p E),
      (directScore p E active a events old : ℚ) / period p E ≤
        directDensity p active a events) ∧
    ∃ r : ι → Fin (period p E),
      (directScore p E active a events r : ℚ) / period p E =
        directDensity p active a events := by
  classical
  choose n e rank hbound hmono hrank hinj hfaith hsum using
    fun k => rank_exponents (active k) (a k) (p k) (E k) (he k)
  have hpos' : ∀ k i, i ∈ active k → 0 < e k (rank k i) := by
    intro k i hi
    rw [hfaith k i hi]
    exact hpos k i hi
  have hcap' : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k := by
    intro k
    rw [hsum k]
    exact hcap k
  have hmod (i : ι) : modulus p active e rank i = directModulus p active a i := by
    unfold modulus directModulus
    apply Finset.prod_congr rfl
    intro k hk
    rw [hfaith k i (Finset.mem_filter.mp hk).2]
  have hscore (r : ι → Fin (period p E)) : periodScore p E active e rank events r =
      directScore p E active a events r := by
    unfold periodScore directScore
    simp only [hmod]
  have hvalue : coprimeDensity p active e rank events = directDensity p active a events := by
    unfold coprimeDensity directDensity
    simp only [hmod]
  simpa only [hscore,hvalue] using
    integer_capacity_density_formula p E active e rank events n hp hc hbound hmono
      hpos' hrank hinj hcap'

end Direct

#print axioms rank_exponents
#print axioms unordered_capacity_density_formula
end Erdos278.UnorderedCapacity
