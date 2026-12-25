/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual C9 outer-label histogram reconstruction. Multi-label
sets occur once; singleton and empty multiplicities are forced
by the actual slot ledger. This is the reverse lift used by
the canonical finite child-frame search.
-/
import CycleNineCore
import CycleNineChildLabels
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem coreSet9_eq_CX9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    T.coreSet9 hc hg=T.CX9 := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rcases a with i|j
    · exact T.C_mem_CX9 i
    · exact T.X_mem_CX9 j.val
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨Sum.inl i,mem_univ _,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have hr : spokeRep9 T.DoubleSet i∈spokeReps9 T.DoubleSet :=
        mem_filter.mpr ⟨mem_univ _,spokeRep9_idem _ (T.doubleSet_sparse hc hg) i⟩
      exact mem_image.mpr ⟨Sum.inr ⟨spokeRep9 T.DoubleSet i,hr⟩,mem_univ _,T.actual_spoke_rep hc hg i⟩

def Outside9 : Finset V := active G \ T.CX9
def multiChildren9 : Finset V := T.Outside9.filter fun y=>2≤(T.childLabels9 y).card
def multiMasks9 : Finset (Finset (Fin 9)) := T.multiChildren9.image T.childLabels9
def singletonChildren9 (r : Fin 9) : Finset V :=
  T.Outside9.filter fun y=>T.childLabels9 y={r}
def emptyChildren9 : Finset V :=
  T.Outside9.filter fun y=>T.childLabels9 y=∅

theorem multi_label_injective9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {y z : V} (hy : y∈T.multiChildren9) (_hz : z∈T.multiChildren9)
    (he : T.childLabels9 y=T.childLabels9 z) : y=z := by
  have hh := (mem_filter.mp hy).2
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0<(T.childLabels9 y).card)
  obtain ⟨s,hs⟩ := card_pos.mp (by rw [card_erase_of_mem hr]; omega :
    0<((T.childLabels9 y).erase r).card)
  obtain ⟨hne,hs0⟩ := mem_erase.mp hs
  exact T.childLabels9_pair_unique hc hg hne.symm hr hs0 (he ▸ hr) (he ▸ hs0)

theorem multi_mask_card9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    T.multiMasks9.card=T.multiChildren9.card := by
  apply card_image_iff.mpr
  intro y hy z hz he
  exact T.multi_label_injective9 hc hg hy hz he

theorem child_label_subset9 (y : V) : T.childLabels9 y⊆spokeReps9 T.DoubleSet :=
  filter_subset _ _

theorem actual_multi_mask_shape9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {L : Finset (Fin 9)} (h : L∈T.multiMasks9) :
    L⊆spokeReps9 T.DoubleSet ∧ 2≤L.card ∧ L.card≤3 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact ⟨T.child_label_subset9 y,(mem_filter.mp hy).2,T.childLabels9_card hc hg y⟩

theorem actual_multi_pair_disjoint9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {L M : Finset (Fin 9)} (hL : L∈T.multiMasks9) (hM : M∈T.multiMasks9)
    {r s : Fin 9} (hne : r≠s) (hr : r∈L) (hs : s∈L) (hr' : r∈M) (hs' : s∈M) :
    L=M := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hL
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hM
  rw [T.childLabels9_pair_unique hc hg hne hr hs hr' hs']

theorem singleton_label_slot9 (hc : CubicOnSupport G) (hg : GirthSix G)
    {r : Fin 9} (hr : r∈spokeReps9 T.DoubleSet) :
    (T.singletonChildren9 r).card+(T.multiMasks9.filter fun L=>r∈L).card=
      (G.neighborFinset (T.X r)∩T.Outside9).card := by
  classical
  let F := T.Outside9.filter fun y=>r∈T.childLabels9 y
  let A := T.singletonChildren9 r
  let B := T.multiChildren9.filter fun y=>r∈T.childLabels9 y
  have hF : F=G.neighborFinset (T.X r)∩T.Outside9 := by
    ext y
    simp only [F,mem_filter,childLabels9,mem_inter,G.mem_neighborFinset,hr,true_and,and_comm]
  have hpart : F=A∪B := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy0,hr0⟩ := mem_filter.mp hy
      by_cases h : 2≤(T.childLabels9 y).card
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hy0,h⟩,hr0⟩))
      · have hs : ({r}:Finset (Fin 9))⊆T.childLabels9 y := singleton_subset_iff.mpr hr0
        have hc0 := card_le_card hs
        rw [card_singleton] at hc0
        have he : T.childLabels9 y={r} := (eq_of_subset_of_card_le hs (by simp; omega)).symm
        exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy0,he⟩))
    · intro hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨hy0,hy1⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hy0,by rw [hy1]; exact mem_singleton_self r⟩
      · obtain ⟨hy0,hy1⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp hy0).1,hy1⟩
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have h1 := (mem_filter.mp hy).2
    have h2 := (mem_filter.mp (mem_filter.mp hz).1).2
    rw [h1,card_singleton] at h2
    omega
  have him : B.image T.childLabels9=T.multiMasks9.filter fun L=>r∈L := by
    ext L
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨y,(mem_filter.mp hy).1,rfl⟩,(mem_filter.mp hy).2⟩
    · intro h
      obtain ⟨hL,hrL⟩ := mem_filter.mp h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hL
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hrL⟩,rfl⟩
  have hcard : (B.image T.childLabels9).card=B.card := by
    apply card_image_iff.mpr
    intro y hy z hz he
    exact T.multi_label_injective9 hc hg (mem_filter.mp hy).1 (mem_filter.mp hz).1 he
  rw [him] at hcard
  change A.card+_ = _
  rw [hcard,←card_union_of_disjoint hdis,←hpart,hF]

/-- Singleton children are pairwise disjoint across distinct
spokes, and every outside child is empty, singleton, or a
member of the uniquely reconstructible multi-label set. -/
theorem outer_histogram9 (hc : CubicOnSupport G) (hg : GirthSix G) :
    T.emptyChildren9.card+
      (∑ r∈spokeReps9 T.DoubleSet,(T.singletonChildren9 r).card)+
      T.multiMasks9.card=T.Outside9.card := by
  classical
  let A := T.emptyChildren9
  let B := (spokeReps9 T.DoubleSet).biUnion T.singletonChildren9
  let C := T.multiChildren9
  have hB : ((spokeReps9 T.DoubleSet : Finset (Fin 9)):Set (Fin 9)).PairwiseDisjoint T.singletonChildren9 := by
    intro r hr s hs hne
    change Disjoint (T.singletonChildren9 r) (T.singletonChildren9 s)
    rw [Finset.disjoint_left]
    intro y hy hz
    have he := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
    exact hne (singleton_inj.mp he)
  have hBcard : B.card=∑ r∈spokeReps9 T.DoubleSet,(T.singletonChildren9 r).card :=
    card_biUnion hB
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hy hz
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hz
    have he := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hr).2
    have hh := congrArg Finset.card he
    simp at hh
  have hABC : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have hC := (mem_filter.mp hz).2
    rcases mem_union.mp hy with h|h
    · rw [(mem_filter.mp h).2,card_empty] at hC
      omega
    · obtain ⟨r,_,hr⟩ := mem_biUnion.mp h
      rw [(mem_filter.mp hr).2,card_singleton] at hC
      omega
  have hu : A∪B∪C=T.Outside9 := by
    ext y
    constructor
    · intro hy
      rcases mem_union.mp hy with h|h
      · rcases mem_union.mp h with ha|hb
        · exact (mem_filter.mp ha).1
        · obtain ⟨r,_,hr⟩ := mem_biUnion.mp hb
          exact (mem_filter.mp hr).1
      · exact (mem_filter.mp h).1
    · intro hy
      by_cases h0 : T.childLabels9 y=∅
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy,h0⟩))))
      · by_cases h2 : 2≤(T.childLabels9 y).card
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,h2⟩))
        · obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr h0
          have hsub : ({r}:Finset (Fin 9))⊆T.childLabels9 y := singleton_subset_iff.mpr hr
          have he : T.childLabels9 y={r} := (eq_of_subset_of_card_le hsub (by simp; omega)).symm
          exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr
            ⟨r,T.child_label_subset9 y hr,mem_filter.mpr ⟨hy,he⟩⟩))))
  rw [T.multi_mask_card9 hc hg,←hBcard]
  change A.card+B.card+C.card=T.Outside9.card
  rw [←card_union_of_disjoint hAB,←card_union_of_disjoint hABC,hu]

#print axioms coreSet9_eq_CX9
#print axioms multi_label_injective9
#print axioms multi_mask_card9
#print axioms actual_multi_mask_shape9
#print axioms actual_multi_pair_disjoint9
#print axioms singleton_label_slot9
#print axioms outer_histogram9
end Cycle9Frame
end Erdos934Subcubic
