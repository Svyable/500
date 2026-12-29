/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Extracted exact generic theorem body from CycleNineR2Coordinates.lean
at eb0de194; isolated for shared m8/m9 reuse without importing R2 closure.
-/
import CycleNineLabelHistogram
namespace Erdos934Subcubic.C9NativeOrderedCensus
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V A : Type*} [DecidableEq V] [DecidableEq A]
/-- A finite label census gives an actual ordered enumeration, even
when many distinct vertices carry identical labels. No arbitrary ordering
of the repeated labels changes their required multiplicities. -/
theorem ordered_labels_of_census (S : Finset V) (label : V→A)
    (ls : List A)
    (hcount : ∀ a : A,ls.count a=(S.filter fun x=>label x=a).card) :
    ∃ xs : List V,xs.Nodup ∧ xs.toFinset=S ∧ xs.map label=ls := by
  classical
  induction ls generalizing S with
  | nil =>
    have hS : S=∅ := by
      ext x
      simp only [notMem_empty,iff_false]
      intro hx
      have hcard : 0<(S.filter fun y=>label y=label x).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      have h := hcount (label x)
      change 0=(S.filter fun y=>label y=label x).card at h
      omega
    exact ⟨[],by simp,by simpa using hS.symm,rfl⟩
  | cons a as ih =>
    have h := hcount a
    have hpos : 0<(S.filter fun x=>label x=a).card := by
      simp at h
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hxS,hxa⟩ := mem_filter.mp hx
    have htail : ∀ b : A,as.count b=((S.erase x).filter fun y=>label y=b).card := by
      intro b
      have hset : (S.erase x).filter (fun y=>label y=b)=(S.filter (fun y=>label y=b)).erase x := by
        ext y
        simp only [mem_filter,mem_erase]
        tauto
      rw [hset]
      by_cases hab : a=b
      · subst b
        rw [card_erase_of_mem (mem_filter.mpr ⟨hxS,hxa⟩)]
        have hh := hcount a
        simp at hh
        omega
      · have hn : x∉S.filter (fun y=>label y=b) := by
          intro hx
          exact hab (hxa.symm.trans (mem_filter.mp hx).2)
        rw [erase_eq_of_notMem hn]
        have hh := hcount b
        simpa [List.count_cons,hab,Ne.symm hab] using hh
    obtain ⟨xs,hxs,hset,hlabels⟩ := ih (S.erase x) htail
    have hxno : x∉xs := by
      intro hm
      have hh : x∈xs.toFinset := List.mem_toFinset.mpr hm
      rw [hset] at hh
      exact (mem_erase.mp hh).1 rfl
    refine ⟨x::xs,List.nodup_cons.mpr ⟨hxno,hxs⟩,?_,?_⟩
    · rw [List.toFinset_cons,hset,insert_erase hxS]
    · simp [hxa,hlabels]

end Erdos934Subcubic.C9NativeOrderedCensus
#print axioms Erdos934Subcubic.C9NativeOrderedCensus.ordered_labels_of_census
