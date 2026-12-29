/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A capacity cut for finite domain choices. It uses only selected
degrees and admissible neighbor unions; it does not depend on the
order of graph construction or any additional edge constraints.
-/
import EdgeDiameter

namespace Erdos934Subcubic
open Finset

/-- Capacity-aware Hall necessity for finite choices. Explicit
finite carriers allow use of Nat coordinates without an artificial
Fintype instance on the index universe. -/
theorem finite_domain_capacity_cut_on {A B : Type*} [DecidableEq A] [DecidableEq B]
    (AA : Finset A) (BB U : Finset B) (hU : U⊆BB)
    (S D : B → Finset A) (rem : A → ℕ)
    (hA : ∀ b∈BB,S b⊆AA) (hD : ∀ b∈BB,S b⊆D b)
    (hcap : ∀ a∈AA,(BB.filter fun b=>a∈S b).card≤rem a) :
    (∑ b∈U,(S b).card)≤
      ∑ a∈AA,min (rem a) ((U.filter fun b=>a∈D b).card) := by
  classical
  have hrow : ∀ b∈U, (S b).card =
      ∑ a∈AA, if a∈S b then 1 else 0 := by
    intro b hb
    rw [←sum_filter]
    have he : AA.filter (fun a=>a∈S b)=S b := by
      ext a
      constructor
      · exact fun ha=>(mem_filter.mp ha).2
      · exact fun ha=>mem_filter.mpr ⟨hA b (hU hb) ha,ha⟩
    rw [he]
    simp
  have hcol : ∀ a : A, (∑ b∈U,if a∈S b then 1 else 0)=
      (U.filter fun b=>a∈S b).card := by
    intro a
    rw [←sum_filter]
    simp
  calc
    (∑ b∈U,(S b).card)=∑ b∈U,∑ a∈AA, if a∈S b then 1 else 0 :=
      sum_congr rfl hrow
    _ =∑ a∈AA,∑ b∈U,if a∈S b then 1 else 0 := sum_comm
    _ =∑ a∈AA,(U.filter fun b=>a∈S b).card := by
      apply sum_congr rfl
      intro a _
      exact hcol a
    _ ≤∑ a∈AA,min (rem a) ((U.filter fun b=>a∈D b).card) := by
      apply sum_le_sum
      intro a ha
      apply le_min
      · exact (card_le_card (by
          intro b hb
          exact mem_filter.mpr ⟨hU (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)).trans (hcap a ha)
      · exact card_le_card (by
          intro b hb
          exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hD b (hU (mem_filter.mp hb).1) (mem_filter.mp hb).2⟩)

/-- The same cut on finite types. -/
theorem finite_domain_capacity_cut {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (U : Finset B) (S D : B → Finset A) (rem : A → ℕ)
    (hD : ∀ b,S b⊆D b)
    (hcap : ∀ a,((univ : Finset B).filter fun b=>a∈S b).card≤rem a) :
    (∑ b∈U,(S b).card)≤
      ∑ a : A,min (rem a) ((U.filter fun b=>a∈D b).card) :=
  finite_domain_capacity_cut_on univ univ U (subset_univ _) S D rem
    (fun _ _=>subset_univ _) (fun b _=>hD b) (fun a _=>hcap a)

/-- A single violating subset excludes every simultaneous selection
from the original domains, without any further graph enumeration. -/
theorem no_selection_of_capacity_cut {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (U : Finset B) (D : B → Finset A) (need : B → ℕ) (rem : A → ℕ)
    (hfail : (∑ a : A,min (rem a) ((U.filter fun b=>a∈D b).card))<
      ∑ b∈U,need b) :
    ¬ ∃ S : B → Finset A, (∀ b,S b⊆D b) ∧
      (∀ b,(S b).card=need b) ∧
      (∀ a,((univ : Finset B).filter fun b=>a∈S b).card≤rem a) := by
  rintro ⟨S,hD,hNeed,hcap⟩
  have h := finite_domain_capacity_cut U S D rem hD hcap
  simp_rw [hNeed] at h
  omega

#print axioms finite_domain_capacity_cut_on
#print axioms finite_domain_capacity_cut
#print axioms no_selection_of_capacity_cut
end Erdos934Subcubic
