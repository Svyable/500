/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual three-direct numeric frame facts, independent of the expensive table.
All rows use the real graph's native finite labels and exact parent count. -/
import CycleNineM9T3Tariff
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
variable (K : NativeCoreContext F)
include K

noncomputable def frame (_K : NativeCoreContext F) : C9NineThree.Frame :=
  ⟨sortedNumericList T,sortedShared T⟩

theorem frame_parents : C9NineThree.parents K.frame=F.nativeParents := rfl
theorem frame_data : C9NineThree.data K.frame=K.d := rfl
theorem frame_core : C9NineThree.core K.frame=K.g := rfl
theorem frame_P : C9NineThree.P K.frame=K.xs.length := K.len_parents.symm

theorem frameGood_native : C9NineThree.frameGood K.frame=true := by
  unfold C9NineThree.frameGood
  have hs : decide (C9NineThree.loss K.frame.shared≤8)=true :=
    decide_eq_true F.shared_loss_le
  have hdegree : (List.range 9).all (fun u=>decide
      ((C9Loss4.neighbours K.frame.direct u).length+C9NineThree.sharedDegree K.frame.shared u≤2))=true := by
    apply List.all_eq_true.mpr
    intro u hu
    exact decide_eq_true (F.combined_parent_degree ⟨u,List.mem_range.mp hu⟩)
  have hP : decide (C9NineThree.P K.frame≤14)=true := by
    rw [K.frame_P]
    have h := K.lengthEq
    exact decide_eq_true (by omega)
  have hsafe : (C9Loss4.safeEdges (C9NineThree.directGraph K.frame.direct)
        (C9NineThree.positiveEdges K.frame)).isSome=true := K.positive_safe
  have hdemand : C9NineThree.demandOK (C9NineThree.core K.frame)=true := by
    rw [K.frame_core]
    exact K.native_demandOK
  have htariff : (List.range 9).all (fun i=>decide
        (15≤C9NineThree.tariff K.frame (C9NineThree.data K.frame) i))=true := K.all_tariffs_ge
  simp [hs,hdegree,hP,hsafe,hdemand,htariff]

theorem frame_directGood (hc : C9NineFourKey.canonicalDirect (numericList T)=true) :
    C9NineThree.directGood K.frame.direct=true := by
  obtain ⟨_,_,hd,hkey,hsafe⟩ := F.directContext.sorted_direct_contract hc
  unfold C9NineThree.directGood
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact hd
  · have hins (a : Nat) (xs : List Nat) :
        C9NineThree.insertCode a xs=C9NineFourKey.insertCode a xs := by
      induction xs with
      | nil => rfl
      | cons b bs ih => simp only [C9NineThree.insertCode,C9NineFourKey.insertCode,ih]
    have hkeyEq (es : List C9Loss4.Edge) : C9NineThree.directKey es=C9NineFourKey.directKey es := by
      unfold C9NineThree.directKey C9NineFourKey.directKey
      have hfun : (fun a e=>C9NineThree.insertCode (C9NineThree.edgeCode e) a) =
          (fun a e=>C9NineFourKey.insertCode (C9NineFourKey.edgeCode e) a) := by
        funext a e
        exact hins (C9NineThree.edgeCode e) a
      rw [hfun]
    change C9NineThree.canonicalDirect (sortedNumericList T)=true
    unfold C9NineThree.canonicalDirect
    apply List.all_eq_true.mpr
    intro i hi
    have hv := (List.all_eq_true.mp hkey) i hi
    apply decide_eq_true
    have hv' := of_decide_eq_true hv
    simpa only [hkeyEq,C9NineThree.dihedral,C9NineFourKey.dihedral] using hv'
  · exact hsafe

end NativeCoreContext
end NineSpokeThreeContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.frame_parents
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.frame_data
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.frame_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.frame_P
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.frameGood_native
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeThreeContext.NativeCoreContext.frame_directGood
