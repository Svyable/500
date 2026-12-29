/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact canonical census wrapper and the 27 residual actual-frame alternatives.
-/
import CycleNineM9T4Zero46
import C9NineFourCensus
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
namespace NativeCoreContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
variable (K : NativeCoreContext F)
include K

omit K in
theorem numeric_insert_eq (a : Nat) (xs : List Nat) :
    C9NineFour.insertCode a xs=C9NineFourKey.insertCode a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [C9NineFour.insertCode,C9NineFourKey.insertCode,ih]

omit K in
theorem numeric_key_eq (es : List C9Loss4.Edge) :
    C9NineFour.directKey es=C9NineFourKey.directKey es := by
  have h : C9NineFour.edgeCode=C9NineFourKey.edgeCode := by funext e; rfl
  unfold C9NineFour.directKey C9NineFourKey.directKey
  simp only [h,numeric_insert_eq]

omit K in
theorem numeric_canonical_eq (es : List C9Loss4.Edge) :
    C9NineFour.canonicalDirect es=C9NineFourKey.canonicalDirect es := by
  have h : C9NineFour.dihedral=C9NineFourKey.dihedral := by funext i j; rfl
  unfold C9NineFour.canonicalDirect C9NineFourKey.canonicalDirect
  simp only [numeric_key_eq,h]

theorem native_direct_good
    (hcanon : C9NineFourKey.canonicalDirect (numericList T)=true) :
    C9NineFour.directGood K.zeroBudgetFrame.direct=true := by
  have h := F.sorted_direct_contract hcanon
  have hdeg : (List.range 9).all (fun u=>decide ((C9Loss4.neighbours K.zeroBudgetFrame.direct u).length≤2))=true := h.2.2.1
  have hc : C9NineFour.canonicalDirect K.zeroBudgetFrame.direct=true := by
    rw [numeric_canonical_eq]
    exact h.2.2.2.1
  have hs : (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) C9NineFour.cycleSpokes)
      (K.zeroBudgetFrame.direct.map fun e=>(9+e.1,9+e.2))).isSome=true := h.2.2.2.2
  simp only [C9NineFour.directGood,Bool.and_eq_true]
  exact ⟨⟨hdeg,hc⟩,hs⟩

theorem native_frame_good : C9NineFour.frameGood K.zeroBudgetFrame=true := by
  have hc : (List.range 9).all (fun u=>decide ((C9Loss4.neighbours K.zeroBudgetFrame.direct u).length+
      (C9Loss4.neighbours K.zeroBudgetFrame.shared u).length≤2))=true := F.shared_mask_contract.2.2.2
  have hs : (C9Loss4.safeEdges (C9NineFour.directGraph K.zeroBudgetFrame.direct)
      (C9NineFour.positiveEdges K.zeroBudgetFrame)).isSome=true := K.positive_safe
  have hd : C9NineFour.demandOK (C9NineFour.core K.zeroBudgetFrame)=true := K.native_demandOK
  have ht : (List.range 9).all (fun i=>decide (16≤C9NineFour.tariff K.zeroBudgetFrame
      (C9NineFour.data K.zeroBudgetFrame) i))=true := K.all_tariffs_ge
  simp [C9NineFour.frameGood,hc,hs,hd,ht]

theorem native_frame_mem
    (hcanon : C9NineFourKey.canonicalDirect (numericList T)=true) :
    K.zeroBudgetFrame∈C9NineFour.frames := by
  have hdir := F.sorted_direct_contract hcanon
  have hshared := F.shared_mask_contract
  exact C9NineFour.explicit_frame_of_facts K.zeroBudgetFrame hdir.1 hdir.2.1
    (K.native_direct_good hcanon) hshared.1 hshared.2.2.1 K.native_frame_good

def residual27 : List C9NineFour.Frame := [C9NineFour.f1,C9NineFour.f2,C9NineFour.f4,C9NineFour.f5,C9NineFour.f6,C9NineFour.f8,C9NineFour.f11,C9NineFour.f13,C9NineFour.f14,C9NineFour.f15,C9NineFour.f17,C9NineFour.f21,C9NineFour.f23,C9NineFour.f30,C9NineFour.f33,C9NineFour.f36,C9NineFour.f38,C9NineFour.f41,C9NineFour.f42,C9NineFour.f43,C9NineFour.f46,C9NineFour.f53,C9NineFour.f56,C9NineFour.f59,C9NineFour.f62,C9NineFour.f69,C9NineFour.f71]

omit K in
theorem frame_partition27 :
    C9NineFour.frames.all (fun f => (zeroDemandExcludedFrames ++ residual27).any (C9NineFour.sameFrame f))=true := by
  decide +kernel

theorem native_remaining27
    (hcanon : C9NineFourKey.canonicalDirect (numericList T)=true) :
    K.zeroBudgetFrame∈residual27 := by
  obtain ⟨f,hf,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp frame_partition27 _ (K.native_frame_mem hcanon))
  rw [←C9NineFour.sameFrame_eq he] at hf
  exact (List.mem_append.mp hf).elim (fun he => (K.actual_zero_demand_excluded46 he).elim) id

end NativeCoreContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G}

theorem actual_canonical_remaining27 (F : NineSpokeFourContext T) :
    ∃ (A : Cycle9Frame G) (FA : NineSpokeFourContext A) (K : NativeCoreContext FA),
      A.X9s=T.X9s ∧ A.C9s=T.C9s ∧ K.zeroBudgetFrame∈NativeCoreContext.residual27 := by
  obtain ⟨A,⟨FA⟩,hX,hC,hc⟩ := F.exists_canonical
  obtain ⟨K⟩ := FA.exists_NativeCoreContext
  exact ⟨A,FA,K,hX,hC,K.native_remaining27 hc⟩

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_direct_good
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_frame_good
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_frame_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.frame_partition27
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_remaining27
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.actual_canonical_remaining27

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.numeric_insert_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.numeric_key_eq
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.numeric_canonical_eq
