/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual Fin32 graph closure for nine spokes/four direct edges using the
canonical 27-frame reduction and budget-free collision/local-cross scan.
-/
import CycleNineM9T4DemandNative
import CycleNineM9T4Census23
import C9CollisionDemandAll23
namespace Erdos934Subcubic
open SimpleGraph Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {G : SimpleGraph (Fin 32)} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
namespace NativeCoreContext
variable (K : NativeCoreContext F)
include K

theorem native_base_row_partial (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList)
    (e : C9Loss4.Edge) (he : e∈C9NineFour.baseEdges K.localFrame) :
    C9Collision.adjacency (C9Collision.placed 18 K.d pp).g e.1 e.2=true := by
  let es := F.nativeFullCoreEdges++pp.map (fun e=>(18+e.1,18+e.2))
  have hb : ∀ e∈es,e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
    intro e he
    have hh := K.ppFull_bounds e (List.mem_append.mpr (by
      rcases List.mem_append.mp he with h|h
      · exact Or.inl h
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
        exact Or.inr (List.mem_map.mpr ⟨f,hs.subset hf,rfl⟩)))
    have hl := K.lengthEq
    change e.1<18+K.xs.length ∧ e.2<18+K.xs.length ∧ _ at hh
    omega
  have hm : e∈es :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he)))
  have ht := (C9NineFourKey.addEdges_zero_row_iff es hb e.1 e.2).mpr
    ⟨_,hm,Or.inl rfl⟩
  change ((C9Loss4.addEdges K.g (pp.map (fun e=>(18+e.1,18+e.2)))).getD e.1 0).testBit e.2=true
  simpa [es,C9Loss4.addEdges,List.foldl_append] using ht

theorem native_partial_collision_cap (hd : ∀ v,(G.neighborFinset v).card=3)
    (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList)
    (e : C9Loss4.Edge) (he : e∈C9NineFour.baseEdges K.localFrame) :
    C9Collision.edgeCollision (C9Collision.placed 18 K.d pp).g e=false := by
  have hcap : K.n≤32 := by change 18+K.xs.length≤32; have h := K.lengthEq; omega
  exact native_collision_of_partial G hd F.noFar _ K.n hcap K.lab
    (fun a ha b hb h=>K.lab_inj ha hb h)
    (fun a b h=>K.placed_partial_row pp hs a b h) (K.native_base_row_partial pp hs e he)

theorem native_clean_partial (hd : ∀ v,(G.neighborFinset v).card=3)
    (pp : List C9Loss4.Edge) (hs : pp.Sublist K.ppList) :
    C9Collision.flagged (C9Collision.placed 18 K.d pp)=false := by
  apply C9Collision.bad_false_of_caps
  intro e he
  exact K.native_partial_collision_cap hd pp hs e
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))))

theorem native_collision_trace (hd : ∀ v,(G.neighborFinset v).card=3) :
    C9Collision.CleanTrace (C9Collision.grow 18 K.d) C9Collision.flagged
      (C9Collision.start K.d) K.ppList (C9Collision.placed 18 K.d K.ppList) := by
  have h := C9Collision.cleanTrace_of_safe 18 K.d [] K.ppList K.ppGraph
    (by simpa using K.actual_pp_degree)
    (fun e he=>(K.ppList_bounds e he).2.2.ne)
    (fun pp hp=>K.native_clean_partial hd pp (by simpa using hp))
    (by
      change C9Loss4.safeEdges K.g K.ppPlaced=some K.ppGraph
      exact K.ppPlaced_safe)
  simpa only [List.nil_append] using h

theorem native_tree_false (hd : ∀ v,(G.neighborFinset v).card=3)
    (reqs : List C9Collision.Req) (c : C9Collision.RejectTree)
    (hv : reqs.all (C9Collision.reqValid K.localFrame)=true)
    (hc : C9Collision.checkTree K.localFrame (C9NineFour.data K.localFrame) reqs c
      (C9Loss4.unorderedPairs (List.range (C9NineFour.P K.localFrame)))
       (C9Collision.start (C9NineFour.data K.localFrame))=true) : False := by
  have hdata : C9NineFour.data K.localFrame=K.d := rfl
  rw [hdata] at hc
  have hs : K.ppList.Sublist (C9Loss4.unorderedPairs (List.range (C9NineFour.P K.localFrame))) :=
    K.pp_unweighted_sublist
  have hloc : C9Collision.asPPData (C9NineFour.P K.localFrame) 18 K.d
      (C9Collision.placed 18 K.d K.ppList)=K.localPPData := rfl
  have hf : C9NineFour.localCrossOK K.localFrame K.d
      (C9Collision.asPPData (C9NineFour.P K.localFrame) 18 K.d
        (C9Collision.placed 18 K.d K.ppList))=true := by rw [hloc]; exact K.localCross_native
  have hm : ∀ r∈reqs,C9Collision.reqMet K.localFrame K.ppList r=true :=
    fun r hr=>K.valid_demand_clause_met r (List.all_eq_true.mp hv r hr)
  have ht := K.native_collision_trace hd
  exact C9Collision.rejectTree_sound K.localFrame K.d reqs K.ppList
    (fun pp hp e he=>K.native_partial_collision_cap hd pp hp e he) hm hf c
    (pre:=[]) hs (by simp) ht hc

end NativeCoreContext

theorem no_nine_spoke_four_direct_fin32 (hd : ∀ v,(G.neighborFinset v).card=3)
    (F : NineSpokeFourContext T) : False := by
  obtain ⟨A,FA,K,_,_,hm⟩ := F.actual_canonical_remaining23 hd
  have hf : K.localFrame=K.zeroBudgetFrame := rfl
  have hr : C9Collision.residualNine23=NativeCoreContext.residual23 := rfl
  have hm' : K.localFrame∈C9Collision.residualNine23 := by rw [hf,hr]; exact hm
  obtain ⟨reqs,c,hv,hc⟩ := C9Collision.certificates23 K.localFrame hm'
  exact K.native_tree_false hd reqs c hv hc

end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_base_row_partial
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_clean_partial
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_collision_trace
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_tree_false
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.no_nine_spoke_four_direct_fin32

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_partial_collision_cap
