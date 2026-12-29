/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Numeric parent list guard, proved directly from the filtered finite pairs.
Held uncompiled candidate.
-/
import CycleNineM8T2NativeRows
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem reps_nat_bound8 (v : Nat) (hv : v∈C9EightTwo.reps) :
    v<9 ∧ C9EightTwo.spoke v<17 := by
  simp [C9EightTwo.reps] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem parent_entries_bound8 {u : Nat} {M : List Nat}
    (hM : M∈C9EightTwo.parents T.numericFrame8) {r : Nat} (hr : r∈M) :
    r∈C9EightTwo.reps := by
  change M∈(T.numericShared8.map fun e=>[e.1,e.2]) ++
    C9EightTwo.reps.flatMap (fun v=>List.replicate (singleSlot8 T.numericFrame8 v) [v]) at hM
  rcases List.mem_append.mp hM with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have hg := allPairs8_guard e (T.numericShared8_sublist.mem he)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · let r : Fin 9 := ⟨e.1,hg.1⟩
      have heq : pairLabel8 e.1=r := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hg.1
      exact (rep_list8 r).mpr (heq ▸ hg.2.2.2.1)
    · let r : Fin 9 := ⟨e.2,hg.2.1⟩
      have heq : pairLabel8 e.2=r := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hg.2.1
      exact (rep_list8 r).mpr (heq ▸ hg.2.2.2.2)
  · obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp h
    have he : M=[v] := (List.mem_replicate.mp hh).2
    subst M
    have heq : r=v := by simpa using hr
    rwa [heq]

theorem parent_getD_bound8 (u : Fin (C9EightTwo.P T.numericFrame8)) :
    ∀ r∈(C9EightTwo.parents T.numericFrame8).getD u.val [],r<9 := by
  intro r hr
  have hlt : u.val<(C9EightTwo.parents T.numericFrame8).length := u.isLt
  have hm : (C9EightTwo.parents T.numericFrame8).getD u.val []∈C9EightTwo.parents T.numericFrame8 := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
    exact List.getElem_mem
  exact (reps_nat_bound8 r (T.parent_entries_bound8 hm hr)).1

#print axioms reps_nat_bound8
#print axioms parent_entries_bound8
#print axioms parent_getD_bound8
end Cycle9Frame
end Erdos934Subcubic
