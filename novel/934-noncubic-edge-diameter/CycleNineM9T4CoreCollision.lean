/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Four actual m9/t4 frames excluded by a single mandatory spoke root.
-/
import CycleNineM9T4Zero46
import C9CollisionNative
namespace C9NineFour
open C9Collision
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem spoke0_collision_4 : edgeCollision (data f4).g (0,9)=true := by decide +kernel

theorem spoke0_collision_5 : edgeCollision (data f5).g (0,9)=true := by decide +kernel

theorem spoke0_collision_8 : edgeCollision (data f8).g (0,9)=true := by decide +kernel

theorem spoke0_collision_17 : edgeCollision (data f17).g (0,9)=true := by decide +kernel
def coreCollisionFour : List Frame := [f4,f5,f8,f17]
theorem coreCollisionFour_bad (f : Frame) (hf : f∈coreCollisionFour) :
    edgeCollision (data f).g (0,9)=true := by
  simp only [coreCollisionFour,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h
  · rw [h]; exact spoke0_collision_4
  · rw [h]; exact spoke0_collision_5
  · rw [h]; exact spoke0_collision_8
  · rw [h]; exact spoke0_collision_17
end C9NineFour

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
namespace NativeCoreContext
variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
variable (K : NativeCoreContext F)
include K

theorem native_core_row_bounds (a b : Nat) (h : C9Collision.adjacency K.g a b=true) :
    a<K.n ∧ b<K.n ∧ G.Adj (K.lab a) (K.lab b) := by
  obtain ⟨e,he,hh⟩ := (K.row_iff a b).mp h
  have hb := F.native_core_bounds e he
  rw [←K.len_parents] at hb
  have ha := F.native_core_actual K.xs K.masks e he
  rcases hh with h|h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a=e.1 at h1
    change b=e.2 at h2
    rw [h1,h2]
    exact ⟨hb.1,hb.2.1,ha⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a=e.2 at h1
    change b=e.1 at h2
    rw [h1,h2]
    exact ⟨hb.2.1,hb.1,ha.symm⟩

theorem native_spoke0_collision_false (hd : ∀ v,(G.neighborFinset v).card=3) :
    C9Collision.edgeCollision K.g (0,9)=false := by
  have hn : K.n≤32 := by
    change 18+K.xs.length≤32
    have h := K.lengthEq
    omega
  have hr : C9Collision.adjacency K.g 0 9=true := K.row_spoke_step (0:Fin 9)
  exact native_collision_of_partial G hd F.noFar K.g K.n hn K.lab
    (fun a ha b hb h=>K.lab_inj ha hb h)
    (fun a b h=>K.native_core_row_bounds a b h) hr

theorem native_core_collision_excluded4 (hd : ∀ v,(G.neighborFinset v).card=3)
    (hf : K.zeroBudgetFrame∈C9NineFour.coreCollisionFour) : False := by
  have ht := C9NineFour.coreCollisionFour_bad K.zeroBudgetFrame hf
  have hg : (C9NineFour.data K.zeroBudgetFrame).g=K.g := rfl
  rw [hg,K.native_spoke0_collision_false hd] at ht
  contradiction

end NativeCoreContext
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms C9NineFour.spoke0_collision_4
#print axioms C9NineFour.spoke0_collision_5
#print axioms C9NineFour.spoke0_collision_8
#print axioms C9NineFour.spoke0_collision_17
#print axioms C9NineFour.coreCollisionFour_bad
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_core_row_bounds
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_spoke0_collision_false
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_core_collision_excluded4
