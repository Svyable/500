/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual PP arc coverage, no weighted cost assumption. -/
import CycleNineM9T3LocalCross
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
namespace Cycle9Frame
namespace NineSpokeThreeContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
variable (K : NativeCoreContext F)
include K

theorem actual_ppCover (e : C9Loss4.Edge) (he : e∈K.ppList) :
    C9Loss4.ppCover K.d K.ppList e=true := by
  have hb := K.ppList_bounds e he
  have hu := T.L_outer_R1 (K.positive_vertex_mem hb.1)
  have hv := T.L_outer_R1 (K.positive_vertex_mem hb.2.1)
  have hadj := ((K.ppList_mem e).mp he).2.2
  apply (C9Loss4.ppCover_iff _ _ _ K.local_a2_bounded K.local_a4_bounded).mpr
  intro k hk
  let i : Fin 9 := ⟨k,hk⟩
  have hthird : ∀ a b : Nat, a<K.xs.length→b<K.xs.length→∀ y,
      y∈T.thirdNeighbors9 (K.lab (18+a)) (K.lab (18+b))→T.thirdCover9 i y=true→
      ∃ j∈C9Loss4.removeLabel (C9Loss4.neighbours K.ppList a) b,
        (K.d.a2.getD j 0).testBit k=true := by
    intro a b ha hb y hy hf
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨had,hO⟩ := mem_inter.mp hy
    have hL := third_flag_positive (T:=T) i hO hf
    obtain ⟨w,hw,rfl⟩ := K.positive_index_exists hL
    have hne' : w≠b := fun h=>hne (congrArg (fun u=>K.lab (18+u)) h)
    have hm := (K.ppNbr_mem a w).mpr ⟨ha,hw,(G.mem_neighborFinset _ _).mp had⟩
    have hbit := K.thirdCover_arc2 hw i hf
    rw [←K.data_a2_at hw] at hbit
    exact ⟨w,List.mem_filter.mpr ⟨hm,by simpa using hne'⟩,hbit⟩
  rcases T.outer9_edge_flags F.noFar hu hv hadj i with h|h|⟨y,hy,h⟩|⟨y,hy,h⟩
  · exact Or.inl (by rw [K.data_a4_at hb.1]; exact K.directCover_raw4 hb.1 i h)
  · exact Or.inr (Or.inl (by rw [K.data_a4_at hb.2.1]; exact K.directCover_raw4 hb.2.1 i h))
  · obtain ⟨w,hw,hr⟩ := hthird e.1 e.2 hb.1 hb.2.1 y hy h
    exact Or.inr (Or.inr ⟨w,List.mem_append.mpr (Or.inl hw),hr⟩)
  · obtain ⟨w,hw,hr⟩ := hthird e.2 e.1 hb.2.1 hb.1 y hy h
    exact Or.inr (Or.inr ⟨w,List.mem_append.mpr (Or.inr hw),hr⟩)

theorem all_ppCover : K.ppList.all (C9Loss4.ppCover K.d K.ppList)=true := by
  apply List.all_eq_true.mpr
  intro e he
  exact K.actual_ppCover e he

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.actual_ppCover
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.all_ppCover
