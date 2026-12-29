/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Seven-spoke case reduction: combines the genuine no-r1 and no-t1
closures with the no-double-child demand obstruction.
-/
import CycleNineR1Closure
import CycleNineT1Closure
import CycleNineLabelHistogram
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

/-- Zero direct-spoke incidence excludes every direct spoke edge. -/
theorem zero_direct_no_adj9
    (hz : (∑ x∈T.X9s,degIn G T.X9s x)=0) :
    ∀ i j : Fin 9, ¬G.Adj (T.X i) (T.X j) := by
  intro i j he
  have hp : 0<degIn G T.X9s (T.X i) := card_pos.mpr
    ⟨T.X j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,T.X9s_mem j⟩⟩
  have hle := single_le_sum (f:=degIn G T.X9s) (fun _ _=>Nat.zero_le _) (T.X9s_mem i)
  omega

/-- The zero-multi-child alternative has no pair capable of paying
a far core demand. Use the established R1 demand transport with the
vacuous two-identical-label contract, not a new computation of paths. -/
theorem no_r0_48_9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7)
    (hzero : (∑ x∈T.X9s,degIn G T.X9s x)=0)
    (hq0 : (T.O9s.filter fun z=>degIn G T.X9s z=2).card=0) : False := by
  obtain ⟨T',hcanon,hC,hX⟩ := T.canonical_sets_R1 hc hg
  have hCX : T'.CX9=T.CX9 := by
    change T'.C9s∪T'.X9s=T.C9s∪T.X9s
    rw [hC,hX]
  have hO : T'.O9s=T.O9s := by unfold O9s; rw [hCX]
  have hs' : T'.X9s.card=7 := by rw [hX]; exact hs
  have hzero' : (∑ x∈T'.X9s,degIn G T'.X9s x)=0 := by rw [hX]; exact hzero
  have hq0' : (T'.O9s.filter fun z=>degIn G T'.X9s z=2).card=0 := by
    rw [hO,hX]
    exact hq0
  have hcap := (T'.seven_spoke_multiplicity9 hc hg hm hf hs').2.1
  have hone : T'.OnlyPair9 0 0 := by
    intro y a b hy hab ha hb
    have hyO : y∈T'.O9s := mem_sdiff.mpr ⟨adj_active G (mem_filter.mp ha).2,hy⟩
    have hsub : ({a,b}:Finset (Fin 9))⊆T'.childLabels9 y := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    have hle := card_le_card hsub
    rw [card_pair hab,T'.childLabels9_card_eq_q9 hc hg y] at hle
    have h2 : degIn G T'.X9s y=2 := by have h := hcap y hyO; omega
    have hyM : y∈T'.O9s.filter fun w=>degIn G T'.X9s w=2 := mem_filter.mpr ⟨hyO,h2⟩
    have hp := card_pos.mpr ⟨y,hyM⟩
    omega
  have hcount := T'.actual_spoke_count hc hg
  change T'.X9s.card+T'.DoubleSet.card=9 at hcount
  have hD : T'.DoubleSet.card=2 := by omega
  have hprofile := T'.actual_three_r1_profiles9 hc hg hf (T'.zero_direct_no_adj9 hzero')
    hone hD hcanon
  rcases hprofile with ⟨_,hp|hp⟩|⟨_,hp⟩
  · exact (by decide +kernel : ({0,0}:Finset (Fin 9)) ≠ {3,7}) hp
  · exact (by decide +kernel : ({0,0}:Finset (Fin 9)) ≠ {3,8}) hp
  · exact (by decide +kernel : ({0,0}:Finset (Fin 9)) ≠ {1,6}) hp

/-- The previously verified single-direct and single-shared-child
contradictions plus no-r0 force exactly two shared children and
zero direct-spoke edges in every remaining seven-spoke obstruction. -/
theorem seven_spoke_only_r2_48 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    (∑ x∈T.X9s,degIn G T.X9s x)=0 ∧
    (T.O9s.filter fun z=>degIn G T.X9s z=2).card=2 := by
  have H := T.seven_spoke_multiplicity9 hc hg hm hf hs
  have ht : (∑ x∈T.X9s,degIn G T.X9s x)=0 := by
    rcases H.1 with h|h
    · exact h
    · exact (T.no_t1_48_9 ⟨hc,hg,hm,hf,hs,h⟩).elim
  have hcap := H.2.2
  rw [ht] at hcap
  by_cases h0 : (T.O9s.filter fun z=>degIn G T.X9s z=2).card=0
  · exact (T.no_r0_48_9 hc hg hm hf hs ht h0).elim
  by_cases h1 : (T.O9s.filter fun z=>degIn G T.X9s z=2).card=1
  · exact (T.no_r1_48_9 hc hg hm hf hs ht h1).elim
  exact ⟨ht,by omega⟩

/-- The remaining two double-child configurations have only six
units of weighted positive-positive adjacency slack, and at most
five units of raw multi-parent loss. -/
theorem seven_spoke_r2_weighted_slack (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    (∑ z∈T.O9s,degIn G T.X9s z*
        (∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card)) ≤ 6 ∧
    (∑ z∈T.O9s,(degIn G T.X9s z-1)*(T.directLabels9 z).card) ≤ 5 := by
  classical
  obtain ⟨ht,hr⟩ := T.seven_spoke_only_r2_48 hc hg hm hf hs
  let A := T.O9s.filter fun z=>degIn G T.X9s z=2
  have h1 : ∀ z∈A,2≤(degIn G T.X9s z-1)*(T.directLabels9 z).card := by
    intro z hz
    exact T.multi_parent_loss9 z (by rw [(mem_filter.mp hz).2])
  have hS := sum_le_sum h1
  have hS' : 2*A.card≤∑ z∈A,(degIn G T.X9s z-1)*(T.directLabels9 z).card := by
    simpa [Nat.mul_comm] using hS
  have hle : (∑ z∈A,(degIn G T.X9s z-1)*(T.directLabels9 z).card)≤
      ∑ z∈T.O9s,(degIn G T.X9s z-1)*(T.directLabels9 z).card :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have hA : A.card=2 := hr
  have h := T.outer9_full_slack hc hg hm hf
  rw [ht,hs] at h
  omega

/-- All actual multi-child masks have exactly two labels, and the
two distinct masks follow by the existing label-injective theorem.
This is not a complete search of outer completions. -/
theorem seven_spoke_r2_masks (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    T.multiMasks9.card=2 ∧
    ∀ M∈T.multiMasks9,M.card=2 := by
  obtain ⟨_,hr⟩ := T.seven_spoke_only_r2_48 hc hg hm hf hs
  have hcap := (T.seven_spoke_multiplicity9 hc hg hm hf hs).2.1
  have hmulti : T.multiChildren9 = T.O9s.filter fun z=>degIn G T.X9s z=2 := by
    ext z
    simp only [multiChildren9,Outside9,O9s,mem_filter,T.childLabels9_card_eq_q9 hc hg]
    constructor
    · rintro ⟨hz,hd⟩
      have hzO : z∈T.O9s := hz
      exact ⟨hz,by have h := hcap z hzO; omega⟩
    · rintro ⟨hz,he⟩
      exact ⟨hz,by omega⟩
  refine ⟨?_,?_⟩
  · rw [T.multi_mask_card9 hc hg,hmulti]
    exact hr
  · intro M hM
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
    rw [hmulti] at hz
    exact (T.childLabels9_card_eq_q9 hc hg z).trans (mem_filter.mp hz).2

/-- Every far core demand with zero direct-spoke edges is paid by an
actual multi-child mask. With the two-parent cap, this mask is exactly
the two labels of its witnessed short route. -/
theorem actual_mask_pays9 (hc : CubicOnSupport G) (hg : GirthSix G)
    (hf : ¬HasFarEdges G 4) (hn : ∀ i j : Fin 9,¬G.Adj (T.X i) (T.X j))
    (hcap : ∀ y∈T.O9s,degIn G T.X9s y≤2) {i j : Fin 9}
    (hd : FarDemand9 T.DoubleSet i j) :
    ∃ r s : Fin 9, r≠s ∧ ({r,s}:Finset (Fin 9))∈T.multiMasks9 ∧
      PairPays9 T.DoubleSet r s i j := by
  have hfar := T.actual_farDemand9 hc hg hn hd
  obtain ⟨a,ha,k,hk,y,l,hy,hax,h1,h2⟩ := T.core_edge_demand9 hf
    (T.C_mem_CX9 j) (T.X_mem_CX9 j) (T.CX j) i hfar
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with ha|ha
  · exact (T.spoke9_off_cycle hc hg l j (hax.symm.trans ha)).elim
  · have hX : T.X l=T.X j := hax.symm.trans ha
    have hne : spokeRep9 T.DoubleSet k≠spokeRep9 T.DoubleSet j := by
      intro he
      have hK : T.X k=T.X j := (T.actual_spoke_rep hc hg k).symm.trans
        ((congrArg T.X he).trans (T.actual_spoke_rep hc hg j))
      have hn' : G.Adj (T.C k) (T.X j) := hK ▸ T.CX k
      apply hfar (T.X j) (by simp) k hk
      refine ⟨Walk.cons hn' Walk.nil,by simp,?_⟩
      intro w hw
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact T.C_mem_CX9 k
      · exact T.X_mem_CX9 j
    let r := spokeRep9 T.DoubleSet k
    let s := spokeRep9 T.DoubleSet j
    have hka : r∈T.childLabels9 y :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet
        (T.doubleSet_sparse hc hg) k⟩,(T.actual_spoke_rep hc hg k).symm ▸ h1⟩
    have hjb : s∈T.childLabels9 y :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,spokeRep9_idem T.DoubleSet
        (T.doubleSet_sparse hc hg) j⟩,(T.actual_spoke_rep hc hg j).symm ▸ (hX ▸ h2.symm)⟩
    have hyO : y∈T.O9s := mem_sdiff.mpr ⟨adj_active G h1,hy⟩
    have hsub : ({r,s}:Finset (Fin 9))⊆T.childLabels9 y := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> assumption
    have hcard : (T.childLabels9 y).card≤({r,s}:Finset (Fin 9)).card := by
      rw [card_pair hne,T.childLabels9_card_eq_q9 hc hg y]
      exact hcap y hyO
    have hpair : T.childLabels9 y={r,s} := (eq_of_subset_of_card_le hsub hcard).symm
    have hyM : y∈T.multiChildren9 := mem_filter.mpr ⟨hyO,by rw [hpair,card_pair hne]⟩
    have hmask : ({r,s}:Finset (Fin 9))∈T.multiMasks9 := mem_image.mpr ⟨y,hyM,hpair⟩
    have hk' : k=i ∨ k=i+1 := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hk
    exact ⟨r,s,hne,hmask,k,hk',Or.inl ⟨rfl,rfl⟩⟩

/-- Canonical native two-mask contract for the residual seven-spoke case.
It consumes the proved C9 isometry and all actual core-demand paths;
the finite completion of these two masks is still open. -/
theorem canonical_m7_r2_contract (hc : CubicOnSupport G) (hg : GirthSix G)
    (hm : G.edgeFinset.card=48) (hf : ¬HasFarEdges G 4) (hs : T.X9s.card=7) :
    ∃ T' : Cycle9Frame G, T'.C9s=T.C9s ∧ T'.X9s=T.X9s ∧
      (T'.DoubleSet={0,1} ∨ T'.DoubleSet={0,2} ∨ T'.DoubleSet={0,3}) ∧
      T'.multiMasks9.card=2 ∧
      (∀ M∈T'.multiMasks9,M.card=2) ∧
      ∀ i j : Fin 9, FarDemand9 T'.DoubleSet i j →
        ∃ r s : Fin 9, r≠s ∧ ({r,s}:Finset (Fin 9))∈T'.multiMasks9 ∧
          PairPays9 T'.DoubleSet r s i j := by
  obtain ⟨T',hcanon,hC,hX⟩ := T.canonical_sets_R1 hc hg
  have hs' : T'.X9s.card=7 := by rw [hX]; exact hs
  have hcount := T'.actual_spoke_count hc hg
  change T'.X9s.card+T'.DoubleSet.card=9 at hcount
  have hD : T'.DoubleSet.card=2 := by omega
  have hDcases := two_double_canonical9 _ hD hcanon
  obtain ⟨ht,_⟩ := T'.seven_spoke_only_r2_48 hc hg hm hf hs'
  obtain ⟨hmasks,hshape⟩ := T'.seven_spoke_r2_masks hc hg hm hf hs'
  have hcap := (T'.seven_spoke_multiplicity9 hc hg hm hf hs').2.1
  refine ⟨T',hC,hX,hDcases,hmasks,hshape,?_⟩
  intro i j h
  exact T'.actual_mask_pays9 hc hg hf (T'.zero_direct_no_adj9 ht) hcap h

#print axioms zero_direct_no_adj9
#print axioms no_r0_48_9
#print axioms seven_spoke_only_r2_48
#print axioms seven_spoke_r2_weighted_slack
#print axioms seven_spoke_r2_masks
#print axioms actual_mask_pays9
#print axioms canonical_m7_r2_contract
end Cycle9Frame
end Erdos934Subcubic
