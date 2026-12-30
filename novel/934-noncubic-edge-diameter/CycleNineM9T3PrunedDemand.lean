/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native necessary missing-demand clauses: a three-step cycle-to-core walk
can leave the direct core only via C_i-X_i-P-X_j.
-/
import CycleNineM9T3FrameFacts
import C9NineThreePrunedCensus
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeThreeContext
open NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeThreeContext T}
namespace NativeCoreContext
open C9Loss4
variable (K : NativeCoreContext F)
include K

noncomputable abbrev dg (_K : NativeCoreContext F) := C9NineThree.directGraph (sortedNumericList T)

theorem base_row_of_core {a b : Nat} (ha : a<18) (hb : b<18)
    (h : (K.g.getD a 0).testBit b=true) : (K.dg.getD a 0).testBit b=true := by
  obtain ⟨e,he,heq⟩ := (K.row_iff a b).mp h
  rcases List.mem_append.mp he with he|he
  · have hv : ∀ e∈baseEdges++sortedCoords T,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
      intro p hp
      have h0 := F.native_core_bounds p (List.mem_append.mpr (Or.inl hp))
      have h1 := F.directContext.coreEdges_bounds p
        ((F.directContext.sortedCoords_perm.append_left baseEdges).mem_iff.mp hp)
      omega
    change ((addEdges (List.replicate 32 0) (baseEdges++sortedCoords T)).getD a 0).testBit b=true
    exact (C9NineFourKey.addEdges_zero_row_iff _ hv a b).mpr ⟨e,he,heq⟩
  · have hs := C9NineThreeNativeKey.positiveEdges_shape _ _ F.native_shared_guard e he
    rcases heq with heq|heq
    · have h1 := congrArg Prod.fst heq
      change a=e.1 at h1
      omega
    · have h1 := congrArg Prod.snd heq
      change b=e.1 at h1
      omega

theorem cycle_row_core {i b : Nat} (hi : i<9)
    (h : (K.g.getD i 0).testBit b=true) : b<18 := by
  obtain ⟨e,he,heq⟩ := (K.row_iff i b).mp h
  rcases List.mem_append.mp he with he|he
  · have hh := F.directContext.coreEdges_bounds e
      ((F.directContext.sortedCoords_perm.append_left baseEdges).mem_iff.mp he)
    rcases heq with h|h
    · have heq := congrArg Prod.snd h
      change b=e.2 at heq
      omega
    · have heq := congrArg Prod.snd h
      change b=e.1 at heq
      omega
  · have hs := C9NineThreeNativeKey.positiveEdges_shape _ _ F.native_shared_guard e he
    rcases heq with h|h
    · have hh := congrArg Prod.fst h
      change i=e.1 at hh
      omega
    · have hh := congrArg Prod.fst h
      change i=e.2 at hh
      omega

theorem cycle_row_spoke {i b : Nat} (hi : i<9) (hb : 9≤b)
    (h : (K.g.getD i 0).testBit b=true) : b=9+i := by
  obtain ⟨e,he,heq⟩ := (K.row_iff i b).mp h
  rcases List.mem_append.mp he with he|he
  · rcases List.mem_append.mp he with he|he
    · rcases List.mem_append.mp he with he|he
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
        have hu' := List.mem_range.mp hu
        have hm := Nat.mod_lt (u+1) (by decide : 0<9)
        rcases heq with h|h
        · have h2 := congrArg Prod.snd h
          change b=(u+1)%9 at h2
          omega
        · have h2 := congrArg Prod.snd h
          change b=u at h2
          omega
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
        rcases heq with h|h
        · have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          change i=u at h1
          change b=9+u at h2
          omega
        · have h1 := congrArg Prod.fst h
          change i=9+u at h1
          omega
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      rcases heq with h|h
      · have h1 := congrArg Prod.fst h
        change i=9+p.1 at h1
        omega
      · have h1 := congrArg Prod.fst h
        change i=9+p.2 at h1
        omega
  · have hs := C9NineThreeNativeKey.positiveEdges_shape _ _ F.native_shared_guard e he
    rcases heq with h|h
    · have h1 := congrArg Prod.fst h
      change i=e.1 at h1
      omega
    · have h1 := congrArg Prod.fst h
      change i=e.2 at h1
      omega

theorem positive_row_parent {a b : Nat} (ha : a<18) (hb : 18≤b)
    (h : (K.g.getD a 0).testBit b=true) :
    9≤a ∧ b-18<F.nativeParents.length ∧
      a-9∈F.nativeParents.getD (b-18) [] := by
  obtain ⟨e,he,heq⟩ := (K.row_iff a b).mp h
  rcases List.mem_append.mp he with he|he
  · have hh := F.directContext.coreEdges_bounds e
      ((F.directContext.sortedCoords_perm.append_left baseEdges).mem_iff.mp he)
    rcases heq with hh'|hh'
    · have heq := congrArg Prod.snd hh'
      change b=e.2 at heq
      omega
    · have heq := congrArg Prod.snd hh'
      change b=e.1 at heq
      omega
  · have hs := C9NineThreeNativeKey.positiveEdges_shape _ _ F.native_shared_guard e he
    rcases heq with heq|heq
    · have ha' := congrArg Prod.fst heq
      change a=e.1 at ha'
      omega
    · have ha' := congrArg Prod.fst heq
      have hb' := congrArg Prod.snd heq
      change a=e.2 at ha'
      change b=e.1 at hb'
      have h9 : 9≤a := by omega
      have hp : (18+(b-18),9+(a-9))=e := by
        apply Prod.ext <;> simp <;> omega
      have hm := (C9NineThreeNativeKey.positiveEdges_mem
        (sortedNumericList T) (sortedShared T) (b-18) (a-9)).mp (hp.symm ▸ he)
      exact ⟨h9,hm.1,hm.2⟩

theorem row_one_from_cycle {i b : Nat} (hi : i<9) (p : RowWithin K.g i 1 b) :
    b<18 ∧ RowWithin K.dg i 1 b := by
  cases p with
  | stay p =>
    cases p
    exact ⟨by omega,RowWithin.stay RowWithin.zero⟩
  | edge p h =>
    cases p
    have hb := K.cycle_row_core hi h
    exact ⟨hb,RowWithin.edge RowWithin.zero (K.base_row_of_core (by omega) hb h)⟩

theorem row_two_to_core {i b : Nat} (hi : i<9) (hb : b<18)
    (p : RowWithin K.g i 2 b) : RowWithin K.dg i 2 b := by
  cases p with
  | stay p => exact RowWithin.stay (K.row_one_from_cycle hi p).2
  | edge p h =>
    obtain ⟨hc,hp⟩ := K.row_one_from_cycle hi p
    exact RowWithin.edge hp (K.base_row_of_core hc hb h)

theorem row_two_to_positive {i b : Nat} (hi : i<9) (hb : 18≤b)
    (p : RowWithin K.g i 2 b) :
    b-18<F.nativeParents.length ∧ i∈F.nativeParents.getD (b-18) [] := by
  cases p with
  | stay p => have hc := (K.row_one_from_cycle hi p).1; omega
  | edge p h =>
    obtain ⟨hc,hp⟩ := K.row_one_from_cycle hi p
    obtain ⟨h9,hu,hm⟩ := K.positive_row_parent hc hb h
    cases p with
    | stay p => cases p; omega
    | edge p h' =>
      cases p
      have he := K.cycle_row_spoke hi h9 h'
      have hval : (9+i)-9=i := by omega
      rw [he,hval] at hm
      exact ⟨hu,hm⟩

theorem row_three_to_core_clause {i b : Nat} (hi : i<9) (hb : b<18)
    (p : RowWithin K.g i 3 b) :
    RowWithin K.dg i 3 b ∨
      ∃ s∈sortedShared T, i∈s ∧ b-9∈s ∧ 9≤b := by
  cases p with
  | stay p => exact Or.inl (RowWithin.stay (K.row_two_to_core hi hb p))
  | @edge _ c _ p h =>
    by_cases hc : c<18
    · exact Or.inl (RowWithin.edge (K.row_two_to_core hi hc p) (K.base_row_of_core hc hb h))
    · have hc' : 18≤c := by omega
      obtain ⟨hu,hm⟩ := K.row_two_to_positive hi hc' p
      obtain ⟨h9,_,hm'⟩ := K.positive_row_parent hb hc' (K.row_symm h)
      by_cases he : i=b-9
      · have hb' : b=9+i := by omega
        have hr := K.row_spoke_step ⟨i,hi⟩
        change (K.g.getD i 0).testBit (9+i)=true at hr
        rw [hb']
        exact Or.inl ((RowWithin.edge RowWithin.zero
          (K.base_row_of_core (by omega) (by omega) hr)).pad (by decide : 1≤3))
      · let s := F.nativeParents.getD (c-18) []
        have hs : s∈F.nativeParents := by
          dsimp [s]
          rw [C9NineFourKey.getD_at _ _ _ hu]
          exact List.get_mem _ _
        change s∈C9NineThree.parents ⟨sortedNumericList T,sortedShared T⟩ at hs
        rcases List.mem_append.mp hs with hs|hs
        · exact Or.inr ⟨s,hs,hm,hm',h9⟩
        · obtain ⟨u,hu,hrep⟩ := List.mem_flatMap.mp hs
          have heq := List.eq_of_mem_replicate hrep
          change i∈s at hm
          change b-9∈s at hm'
          rw [heq] at hm hm'
          simp at hm hm'
          omega

theorem native_missing_clauses :
    C9NineThree.coversDemands (C9NineThree.missingDemands (sortedNumericList T)) (sortedShared T)=true := by
  apply List.all_eq_true.mpr
  intro e he
  rcases e with ⟨a,b⟩
  obtain ⟨he,hm⟩ := List.mem_filter.mp he
  obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp he
  obtain ⟨v,hv,he⟩ := List.mem_map.mp he
  have ha : u=a := congrArg Prod.fst he
  have hb : v=b := congrArg Prod.snd he
  subst u; subst v
  let i : Fin 9 := ⟨a,List.mem_range.mp hu⟩
  let j : Fin 9 := ⟨b,List.mem_range.mp hv⟩
  have hw := K.native_demand_witness i j
  have hn : (i+1).val=(a+1)%9 := rfl
  change !(near K.dg a b 3 || near K.dg ((a+1)%9) b 3 ||
      near K.dg a (9+b) 3 || near K.dg ((a+1)%9) (9+b) 3)=true at hm
  rcases hw with h|h|h|h
  · rcases K.row_three_to_core_clause i.isLt (by omega : j.val<18) (near_sound _ _ _ _ h) with p|⟨s,hs,hi,hj,h9⟩
    · have hh := near_complete _ _ _ _ p
      change near K.dg a b 3=true at hh
      simp [hh] at hm
    · omega
  · rcases K.row_three_to_core_clause (i+1).isLt (by omega : j.val<18) (near_sound _ _ _ _ h) with p|⟨s,hs,hi,hj,h9⟩
    · have hh := near_complete _ _ _ _ p
      change near K.dg (i+1).val b 3=true at hh
      rw [hn] at hh
      simp [hh] at hm
    · omega
  · rcases K.row_three_to_core_clause i.isLt (by omega : 9+j.val<18) (near_sound _ _ _ _ h) with p|⟨s,hs,hi,hj,h9⟩
    · have hh := near_complete _ _ _ _ p
      change near K.dg a (9+b) 3=true at hh
      simp [hh] at hm
    · apply List.any_eq_true.mpr
      have hj' : b∈s := by simpa using hj
      change a∈s at hi
      exact ⟨s,hs,by simp [C9NineThree.maskMeets,hi,hj']⟩
  · rcases K.row_three_to_core_clause (i+1).isLt (by omega : 9+j.val<18) (near_sound _ _ _ _ h) with p|⟨s,hs,hi,hj,h9⟩
    · have hh := near_complete _ _ _ _ p
      change near K.dg (i+1).val (9+b) 3=true at hh
      rw [hn] at hh
      simp [hh] at hm
    · apply List.any_eq_true.mpr
      have hj' : b∈s := by simpa using hj
      rw [hn] at hi
      exact ⟨s,hs,by simp [C9NineThree.maskMeets,hi,hj']⟩

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.base_row_of_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.cycle_row_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.cycle_row_spoke
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.positive_row_parent
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.row_one_from_cycle
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.row_two_to_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.row_two_to_positive
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.row_three_to_core_clause
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.native_missing_clauses
