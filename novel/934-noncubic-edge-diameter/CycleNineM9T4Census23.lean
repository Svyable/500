/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual canonical reduction to 23 remaining m9/t4 frames for cubic Fin32.
-/
import CycleNineM9T4CoreCollision
import CycleNineM9T4Census27
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
namespace NativeCoreContext

def residual23 : List C9NineFour.Frame := [C9NineFour.f1,C9NineFour.f2,C9NineFour.f6,C9NineFour.f11,C9NineFour.f13,C9NineFour.f14,C9NineFour.f15,C9NineFour.f21,C9NineFour.f23,C9NineFour.f30,C9NineFour.f33,C9NineFour.f36,C9NineFour.f38,C9NineFour.f41,C9NineFour.f42,C9NineFour.f43,C9NineFour.f46,C9NineFour.f53,C9NineFour.f56,C9NineFour.f59,C9NineFour.f62,C9NineFour.f69,C9NineFour.f71]

theorem frame_partition23 :
    residual27.all (fun f=>(C9NineFour.coreCollisionFour++residual23).any (C9NineFour.sameFrame f))=true := by
  decide +kernel

variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
variable (K : NativeCoreContext F)
include K

theorem native_remaining23 (hd : ∀ v,(G.neighborFinset v).card=3)
    (hcanon : C9NineFourKey.canonicalDirect (numericList T)=true) :
    K.zeroBudgetFrame∈residual23 := by
  obtain ⟨f,hf,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp frame_partition23 _ (K.native_remaining27 hcanon))
  rw [←C9NineFour.sameFrame_eq he] at hf
  exact (List.mem_append.mp hf).elim (fun he=>(K.native_core_collision_excluded4 hd he).elim) id

end NativeCoreContext
variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G}
theorem actual_canonical_remaining23 (F : NineSpokeFourContext T) (hd : ∀ v,(G.neighborFinset v).card=3) :
    ∃ (A : Cycle9Frame G) (FA : NineSpokeFourContext A) (K : NativeCoreContext FA),
      A.X9s=T.X9s ∧ A.C9s=T.C9s ∧ K.zeroBudgetFrame∈NativeCoreContext.residual23 := by
  obtain ⟨A,⟨FA⟩,hX,hC,hc⟩ := F.exists_canonical
  obtain ⟨K⟩ := FA.exists_NativeCoreContext
  exact ⟨A,FA,K,hX,hC,K.native_remaining23 hd hc⟩
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.frame_partition23
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_remaining23
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.actual_canonical_remaining23
