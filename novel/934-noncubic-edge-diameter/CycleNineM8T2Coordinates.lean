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

/-- Exact q1/q2 mask multiplicities, independent of the chosen
numeric order of the positive vertices. -/
theorem native_multi_census8 {M : Finset (Fin 9)} (hM : M∈T.multiMasks9) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card=1 := by
  obtain ⟨z,hz,he⟩ := mem_image.mp hM
  have hzO : z∈T.O9s := (mem_filter.mp hz).1
  have hMcard : 2≤M.card := by rw [←he]; exact (mem_filter.mp hz).2
  have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
  change (T.childLabels9 z).card=T.qR1 z at hq
  rw [he] at hq
  have hzL : z∈T.L9s := mem_filter.mpr ⟨hzO,by change 0<T.qR1 z; omega⟩
  have hset : (T.L9s.filter fun y=>T.childLabels9 y=M)={z} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyL,hyM⟩ := mem_filter.mp hy
      have hyO := T.L_outer_R1 hyL
      have hyC : y∈T.multiChildren9 := mem_filter.mpr ⟨hyO,by rw [hyM]; exact hMcard⟩
      exact mem_singleton.mpr
        (T.multi_label_injective9 F.cubic F.girth hyC hz (hyM.trans he.symm))
    · intro hy
      rw [mem_singleton] at hy
      subst y
      exact mem_filter.mpr ⟨hzL,he⟩
  rw [hset,card_singleton]

theorem native_single_census8 (r : Fin 9) :
    (T.L9s.filter fun z=>T.childLabels9 z={r})=T.singletonChildren9 r := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzL,hzM⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨T.L_outer_R1 hzL,hzM⟩
  · intro hz
    obtain ⟨hzO,hzM⟩ := mem_filter.mp hz
    have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
    rw [hzM,card_singleton] at hq
    change 1=T.qR1 z at hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzO,by change 0<T.qR1 z; omega⟩,hzM⟩

/-- Direct-spoke degree is an occupied slot, unlike m7 where every
spoke neighbor outside the cycle was an outer child. -/
theorem native_mask_census8 (M : Finset (Fin 9)) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card =
      (if M∈T.multiMasks9 then 1 else 0)+
      ∑ r∈spokeReps9 T.DoubleSet,if M={r} then
        3-(maskFiber9 T.DoubleSet r).card-degIn G T.X9s (T.X r)-
          (T.multiMasks9.filter fun L=>r∈L).card else 0 := by
  classical
  by_cases hM : M∈T.multiMasks9
  · have hMcard : 2≤M.card := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
      exact (mem_filter.mp hz).2
    have hsum : (∑ r∈spokeReps9 T.DoubleSet,if M={r} then
      3-(maskFiber9 T.DoubleSet r).card-degIn G T.X9s (T.X r)-
        (T.multiMasks9.filter fun L=>r∈L).card else 0)=0 := by
      apply sum_eq_zero
      intro r hr
      have hn : M≠{r} := by intro hh; rw [hh,card_singleton] at hMcard; omega
      simp [hn]
    rw [F.native_multi_census8 hM,ite_eq_left hM,hsum,add_zero]
  · by_cases hsingle : ∃ r∈spokeReps9 T.DoubleSet,M={r}
    · obtain ⟨r,hr,rfl⟩ := hsingle
      rw [F.native_single_census8 r,F.native_single_slot8 hr,ite_eq_right hM,zero_add]
      rw [sum_eq_single r]
      · simp
      · intro s hs hne
        have hneq : ({r}:Finset (Fin 9))≠{s} := by
          intro h
          exact hne (singleton_inj.mp h).symm
        simp [hneq]
      · exact fun hn=>(hn hr).elim
    · have hset : (T.L9s.filter fun z=>T.childLabels9 z=M)=∅ := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzL,hzM⟩ := mem_filter.mp hz
          have hzO := T.L_outer_R1 hzL
          have hq := T.childLabels9_card_eq_q9 F.cubic F.girth z
          change (T.childLabels9 z).card=T.qR1 z at hq
          have hpos := T.L_qpos_R1 hzL
          have hcap := F.qcap hzO
          have hcase : M.card=1 ∨ M.card=2 := by rw [hzM] at hq; omega
          rcases hcase with h1|h2
          · obtain ⟨r,hr⟩ := card_eq_one.mp h1
            have hmem : r∈T.childLabels9 z := by rw [hzM,hr]; simp
            exact (hsingle ⟨r,T.child_label_subset9 z hmem,hr⟩).elim
          · have hzC : z∈T.multiChildren9 := mem_filter.mpr ⟨hzO,by rw [hzM,h2]⟩
            exact (hM (mem_image.mpr ⟨z,hzC,hzM⟩)).elim
        · intro hz
          simp at hz
      have hsum : (∑ r∈spokeReps9 T.DoubleSet,if M={r} then
        3-(maskFiber9 T.DoubleSet r).card-degIn G T.X9s (T.X r)-
          (T.multiMasks9.filter fun L=>r∈L).card else 0)=0 := by
        apply sum_eq_zero
        intro r hr
        have hn : M≠{r} := fun h=>hsingle ⟨r,hr,h⟩
        simp [hn]
      rw [hset,card_empty,ite_eq_right hM,hsum,add_zero]

/-- Any finite frame mask list with this census can be represented
by distinct native positive vertices in exactly the prescribed order.
The number of positive children is 11 minus the shared-parent count. -/
theorem native_positive_order8 (labels : List (Finset (Fin 9)))
    (hcount : ∀ M : Finset (Fin 9),labels.count M =
      (if M∈T.multiMasks9 then 1 else 0)+
      ∑ r∈spokeReps9 T.DoubleSet,if M={r} then
        3-(maskFiber9 T.DoubleSet r).card-degIn G T.X9s (T.X r)-
          (T.multiMasks9.filter fun L=>r∈L).card else 0) :
    ∃ xs : List V,xs.length+T.twoParent8.card=11 ∧ xs.Nodup ∧
      xs.toFinset=T.L9s ∧ xs.map T.childLabels9=labels := by
  have h : ∀ M : Finset (Fin 9),labels.count M=(T.L9s.filter fun y=>T.childLabels9 y=M).card := by
    intro M
    rw [hcount M,F.native_mask_census8 M]
  obtain ⟨xs,hn,he,hm⟩ := ordered_labels_of_census T.L9s T.childLabels9 labels h
  have hlen : xs.length=T.L9s.card := by rw [←List.toFinset_card_of_nodup hn,he]
  exact ⟨xs,by rw [hlen]; exact F.cards.2.1,hn,he,hm⟩

/-- Actual direct-spoke degree is the count of adjacent representative
labels, so the native census can consume the two explicit edge masks. -/
theorem direct_degree8 {r : Fin 9} (_hr : r∈spokeReps9 T.DoubleSet) :
    degIn G T.X9s (T.X r)=
      ((spokeReps9 T.DoubleSet).filter fun s=>G.Adj (T.X r) (T.X s)).card := by
  classical
  let A := (spokeReps9 T.DoubleSet).filter fun s=>G.Adj (T.X r) (T.X s)
  have hrep := T.actual_spoke_reps_image F.cubic F.girth
  change (spokeReps9 T.DoubleSet).image T.X=T.X9s at hrep
  have hset : A.image T.X=G.neighborFinset (T.X r)∩T.X9s := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hs).2,T.X9s_mem s⟩
    · intro hx
      obtain ⟨hadj,hxX⟩ := mem_inter.mp hx
      rw [←hrep] at hxX
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hxX
      exact mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,(G.mem_neighborFinset _ _).mp hadj⟩,rfl⟩
  have hcard : (A.image T.X).card=A.card := by
    apply card_image_iff.mpr
    intro u hu v hv he
    exact T.actual_spoke_reps_inj F.cubic F.girth (mem_filter.mp hu).1 (mem_filter.mp hv).1 he
  rw [hset] at hcard
  exact hcard


/-- Direct-mask relation used by a two-edge finite m8 frame. -/
def directMaskAdj8 (a b c d r s : Fin 9) : Prop :=
  (r=a∧s=b) ∨ (r=b∧s=a) ∨ (r=c∧s=d) ∨ (r=d∧s=c)

instance (a b c d r s : Fin 9) : Decidable (directMaskAdj8 a b c d r s) := by
  unfold directMaskAdj8
  infer_instance

/-- The direct-degree correction in the positive child census can
be computed entirely from the two actual unordered spoke edges. -/
theorem direct_degree8_masks (a b c d : Fin 9)
    (hdir : ∀ r∈spokeReps9 T.DoubleSet,∀ s∈spokeReps9 T.DoubleSet,
      G.Adj (T.X r) (T.X s)↔directMaskAdj8 a b c d r s)
    {r : Fin 9} (hr : r∈spokeReps9 T.DoubleSet) :
    degIn G T.X9s (T.X r)=
      ((spokeReps9 T.DoubleSet).filter fun s=>directMaskAdj8 a b c d r s).card := by
  rw [F.direct_degree8 hr]
  congr 1
  ext s
  simp only [mem_filter]
  constructor
  · intro hs
    exact ⟨hs.1,(hdir r hr s hs.1).mp hs.2⟩
  · intro hs
    exact ⟨hs.1,(hdir r hr s hs.1).mpr hs.2⟩

/-- Actual direct-spoke path labels agree with a purely finite mask
given the selected two direct edges and native parent-label mask. -/
theorem path_mask8_direct (a b c d : Fin 9)
    (hdir : ∀ r∈spokeReps9 T.DoubleSet,∀ s∈spokeReps9 T.DoubleSet,
      G.Adj (T.X r) (T.X s)↔directMaskAdj8 a b c d r s) (y : V) :
    T.spokePathLabels9 y=univ.filter (fun i=>
      ∃ r∈T.childLabels9 y,directMaskAdj8 a b c d (spokeRep9 T.DoubleSet i) r) := by
  rw [F.path_mask8 y]
  ext i
  simp only [mem_filter,mem_univ,true_and]
  have hi : spokeRep9 T.DoubleSet i∈spokeReps9 T.DoubleSet :=
    mem_filter.mpr ⟨mem_univ _,spokeRep9_idem _ (T.doubleSet_sparse F.cubic F.girth) i⟩
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,(hdir _ hi r (T.child_label_subset9 y hr)).mp h⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,(hdir _ hi r (T.child_label_subset9 y hr)).mpr h⟩

/-- The exact child census expressed as representative masks, without
any graph degree left on the finite side. -/
theorem native_mask_census8_direct (a b c d : Fin 9)
    (hdir : ∀ r∈spokeReps9 T.DoubleSet,∀ s∈spokeReps9 T.DoubleSet,
      G.Adj (T.X r) (T.X s)↔directMaskAdj8 a b c d r s)
    (M : Finset (Fin 9)) :
    (T.L9s.filter fun z=>T.childLabels9 z=M).card =
      (if M∈T.multiMasks9 then 1 else 0)+
      ∑ r∈spokeReps9 T.DoubleSet,if M={r} then
        3-(maskFiber9 T.DoubleSet r).card-
          ((spokeReps9 T.DoubleSet).filter fun s=>directMaskAdj8 a b c d r s).card-
          (T.multiMasks9.filter fun L=>r∈L).card else 0 := by
  rw [F.native_mask_census8 M]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [F.direct_degree8_masks a b c d hdir hr]

end EightSpokeTwoContext
#print axioms EightSpokeTwoContext.direct_degree8_masks
#print axioms EightSpokeTwoContext.path_mask8_direct
#print axioms EightSpokeTwoContext.native_mask_census8_direct
#print axioms EightSpokeTwoContext.native_mask_census8
#print axioms EightSpokeTwoContext.native_positive_order8
#print axioms EightSpokeTwoContext.direct_degree8
#print axioms one_double_canonical9
#print axioms EightSpokeTwoContext.canonical8
#print axioms EightSpokeTwoContext.direct_masks8
#print axioms EightSpokeTwoContext.shared_masks8
#print axioms EightSpokeTwoContext.native_single_slot8
#print axioms EightSpokeTwoContext.path_mask8
end Cycle9Frame
end Erdos934Subcubic
