/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held eight-spoke/two-direct-edge coordinate and census candidate.
The two generic imported coordinate APIs have independently verified
source; no eight-spoke exclusion is asserted here.
-/
import CycleNineM8T2
import CycleNineR1Closure
import CycleNineR2Coordinates
import CycleNineR2MaskTransport
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem one_double_canonical9 :
    ∀ D : Finset (Fin 9),D.card=1→mask9 D∈reps9→D={0} := by decide +kernel

namespace EightSpokeTwoContext
variable {T} (F : EightSpokeTwoContext T)
include F

/-- Rotate/reflect only the cycle index; the actual graph and vertex
sets are unchanged. Eight spokes mean exactly one double-spoke pair. -/
theorem canonical8 :
    ∃ T' : Cycle9Frame G, T'.C9s=T.C9s ∧ T'.X9s=T.X9s ∧ T'.DoubleSet={0} ∧
      Nonempty (EightSpokeTwoContext T') := by
  obtain ⟨T',hcanon,hC,hX⟩ := T.canonical_sets_R1 F.cubic F.girth
  have hs : T'.X9s.card=8 := by rw [hX,F.spokes]
  have hcount := T'.actual_spoke_count F.cubic F.girth
  change T'.X9s.card+T'.DoubleSet.card=9 at hcount
  have hD : T'.DoubleSet.card=1 := by omega
  have hD0 := one_double_canonical9 T'.DoubleSet hD hcanon
  have hdir : (∑ x∈T'.X9s,degIn G T'.X9s x)=4 := by rw [hX,F.direct]
  exact ⟨T',hC,hX,hD0,⟨⟨F.cubic,F.girth,F.edges,F.noFar,hs,hdir⟩⟩⟩

/-- Every actual two-direct-edge core has two distinct unordered
edges on the representative spoke labels. No labeling guesses are
used, and equality of spokes is reflected by canonical reps. -/
theorem direct_masks8 :
    ∃ a∈spokeReps9 T.DoubleSet,∃ b∈spokeReps9 T.DoubleSet,
    ∃ c∈spokeReps9 T.DoubleSet,∃ d∈spokeReps9 T.DoubleSet,
      a≠b ∧ c≠d ∧ ¬(a=c∧b=d ∨ a=d∧b=c) ∧
      ∀ r∈spokeReps9 T.DoubleSet,∀ s∈spokeReps9 T.DoubleSet,
      G.Adj (T.X r) (T.X s) ↔
      (r=a∧s=b) ∨ (r=b∧s=a) ∨ (r=c∧s=d) ∨ (r=d∧s=c) := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hxy,hzw,hne,hshape⟩ :=
    induced_two_edges (G:=G) T.X9s F.direct
  have hrep := T.actual_spoke_reps_image F.cubic F.girth
  change (spokeReps9 T.DoubleSet).image T.X=T.X9s at hrep
  rw [←hrep] at hx hy hz hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
  have hi := T.actual_spoke_reps_inj F.cubic F.girth
  refine ⟨a,ha,b,hb,c,hc,d,hd,
    (fun he=>hxy.ne (congrArg T.X he)),(fun he=>hzw.ne (congrArg T.X he)),?_,?_⟩
  · intro h
    apply hne
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨congrArg T.X h1,congrArg T.X h2⟩
    · exact Or.inr ⟨congrArg T.X h1,congrArg T.X h2⟩
  · intro r hr s hs
    have h := hshape (T.X r) (T.X9s_mem r) (T.X s) (T.X9s_mem s)
    constructor
    · intro hadj
      rcases h.mp hadj with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inl ⟨hi hr ha h1,hi hs hb h2⟩
      · exact Or.inr (Or.inl ⟨hi hr hb h1,hi hs ha h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hi hr hc h1,hi hs hd h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hi hr hd h1,hi hs hc h2⟩))
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hxy
      · exact hxy.symm
      · exact hzw
      · exact hzw.symm

/-- The shared-child masks are precisely the q=2 vertices and
each actual mask has two distinct parents. -/
theorem shared_masks8 :
    T.multiMasks9.card=T.twoParent8.card ∧
      ∀ M∈T.multiMasks9,M.card=2 := by
  have hset : T.multiChildren9=T.twoParent8 := by
    ext z
    simp only [multiChildren9,twoParent8,Outside9,O9s,mem_filter,T.childLabels9_card_eq_q9 F.cubic F.girth]
    constructor
    · rintro ⟨hz,hq⟩
      have hcap := F.qcap hz
      change 2≤T.qR1 z at hq
      exact ⟨hz,by omega⟩
    · rintro ⟨hz,hq⟩
      exact ⟨hz,by change 2≤T.qR1 z; omega⟩
  refine ⟨by rw [T.multi_mask_card9 F.cubic F.girth,hset],?_⟩
  intro M hM
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
  rw [hset] at hz
  exact (T.childLabels9_card_eq_q9 F.cubic F.girth z).trans (mem_filter.mp hz).2

/-- Exact remaining singleton slots, including the occupied core
direct-spoke degree. This is the m8/t2 change to the m7 census. -/
theorem native_single_slot8 {r : Fin 9} (hr : r∈spokeReps9 T.DoubleSet) :
    (T.singletonChildren9 r).card=
      3-(maskFiber9 T.DoubleSet r).card-degIn G T.X9s (T.X r)-
        (T.multiMasks9.filter fun L=>r∈L).card := by
  have hslot := T.singleton_label_slot9 F.cubic F.girth hr
  have hp := T.spoke_degree_partition9 F.cubic F.girth (T.X9s_mem r)
  have hfiber := T.rawFiber9_card F.cubic F.girth (T.X9s_mem r)
  rw [T.maskFiber_actual9 F.cubic F.girth hr] at hfiber
  change (T.singletonChildren9 r).card+_ = degIn G T.O9s (T.X r) at hslot
  omega

/-- Direct-spoke path flags are determined by the same representative
label mask and the exact actual direct-spoke adjacency. -/
theorem path_mask8 (y : V) :
    T.spokePathLabels9 y=univ.filter (fun i=>
      ∃ r∈T.childLabels9 y,G.Adj (T.X (spokeRep9 T.DoubleSet i)) (T.X r)) := by
  ext i
  rw [T.mem_spokePathLabels9]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨r,h1,h2⟩
    let q := spokeRep9 T.DoubleSet r
    have hq : q∈spokeReps9 T.DoubleSet := mem_filter.mpr ⟨mem_univ _,
      spokeRep9_idem _ (T.doubleSet_sparse F.cubic F.girth) r⟩
    refine ⟨q,mem_filter.mpr ⟨hq,(T.actual_spoke_rep F.cubic F.girth r).symm ▸ h2⟩,?_⟩
    rw [T.actual_spoke_rep F.cubic F.girth i,T.actual_spoke_rep F.cubic F.girth r]
    exact h1
  · rintro ⟨r,hr,h1⟩
    refine ⟨r,?_,(mem_filter.mp hr).2⟩
    rw [T.actual_spoke_rep F.cubic F.girth i] at h1
    exact h1

end EightSpokeTwoContext
#print axioms one_double_canonical9
#print axioms EightSpokeTwoContext.canonical8
#print axioms EightSpokeTwoContext.direct_masks8
#print axioms EightSpokeTwoContext.shared_masks8
#print axioms EightSpokeTwoContext.native_single_slot8
#print axioms EightSpokeTwoContext.path_mask8
end Cycle9Frame
end Erdos934Subcubic
