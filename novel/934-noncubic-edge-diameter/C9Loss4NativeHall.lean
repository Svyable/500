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

/-- Capacity-aware Hall necessity for finite choices with no repeated
neighbor within a row. Even if row domains are not independent,
every feasible simultaneous selection satisfies this cut. -/
theorem finite_domain_capacity_cut {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (U : Finset B) (S D : B → Finset A) (rem : A → ℕ)
    (hD : ∀ b,S b⊆D b)
    (hcap : ∀ a,((univ : Finset B).filter fun b=>a∈S b).card≤rem a) :
    (∑ b∈U,(S b).card)≤
      ∑ a : A,min (rem a) ((U.filter fun b=>a∈D b).card) := by
  classical
  have hrow : ∀ b : B, (S b).card =
      ∑ a : A, if a∈S b then 1 else 0 := by
    intro b
    rw [←sum_filter]
    have he : (univ : Finset A).filter (fun a=>a∈S b)=S b := by ext a; simp
    rw [he]
    simp
  have hcol : ∀ a : A, (∑ b∈U,if a∈S b then 1 else 0)=
      (U.filter fun b=>a∈S b).card := by
    intro a
    rw [←sum_filter]
    simp
  calc
    (∑ b∈U,(S b).card)=∑ b∈U,∑ a : A, if a∈S b then 1 else 0 := by
      apply sum_congr rfl
      intro b _
      exact hrow b
    _ =∑ a : A,∑ b∈U,if a∈S b then 1 else 0 := sum_comm
    _ =∑ a : A,(U.filter fun b=>a∈S b).card := by
      apply sum_congr rfl
      intro a _
      exact hcol a
    _ ≤∑ a : A,min (rem a) ((U.filter fun b=>a∈D b).card) := by
      apply sum_le_sum
      intro a _
      apply le_min
      · exact (card_le_card (by
          intro b hb
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩)).trans (hcap a)
      · exact card_le_card (by
          intro b hb
          exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hD b (mem_filter.mp hb).2⟩)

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

#print axioms finite_domain_capacity_cut
#print axioms no_selection_of_capacity_cut
end Erdos934Subcubic
