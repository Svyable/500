/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TubeCounts

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TubeFrame
variable (T : TubeFrame G)

def Branch (i : Fin 6) : Finset V := univ.image (T.Y i)
def AM (i : Fin 6) : Finset V := (T.Branch i).filter fun y=>0<degIn G T.Ys y
def OppSet (i : Fin 6) : Finset V := T.Twos.filter fun z=>i∈T.labels z ∧ i+3∈T.labels z
noncomputable def SameSet (i : Fin 6) : Finset V := T.SameTwos.filter fun z=>i∈T.labels z
noncomputable def ParitySet (p : Fin 2) : Finset V := by
  classical
  exact T.Threes.filter fun z=>∀ i∈T.labels z,branchParity i=p

def HasLabel (i : Fin 6) : Finset V := T.Zs.filter fun z=>i∈T.labels z

theorem mem_Branch {i : Fin 6} {y : V} : y∈T.Branch i ↔ ∃ a,y=T.Y i a := by
  simp [Branch,eq_comm]

theorem Branch_subset (i : Fin 6) : T.Branch i⊆T.Ys := by
  intro y hy
  obtain ⟨a,rfl⟩ := T.mem_Branch.mp hy
  exact T.mem_Ys.mpr ⟨i,a,rfl⟩

theorem Branch_card (i : Fin 6) : (T.Branch i).card=2 := by
  have h : Function.Injective (T.Y i) := by
    intro a b he
    have he' : (i,a)=(i,b) := T.Yinj he
    exact congrArg Prod.snd he'
  rw [Branch,card_image_of_injective _ h]
  decide

theorem AM_card_sum (hg : GirthSix G) (i : Fin 6) :
    (T.AM i).card=∑ y∈T.Branch i,degIn G T.Ys y := by
  have he : ∀ y∈T.Branch i,degIn G T.Ys y=(if 0<degIn G T.Ys y then 1 else 0) := by
    intro y hy
    obtain ⟨a,rfl⟩ := T.mem_Branch.mp hy
    have h := T.child_degree_le_one hg (i:=i) (a:=a)
    split <;> omega
  rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem AM_opposite (hg : GirthSix G) (i : Fin 6) :
    (T.AM i).card=(T.AM (i+3)).card := by
  have he : ∀ y∈T.Branch i,degIn G T.Ys y=degIn G (T.Branch (i+3)) y := by
    intro y hy
    obtain ⟨a,rfl⟩ := T.mem_Branch.mp hy
    have hh : G.neighborFinset (T.Y i a)∩T.Ys=G.neighborFinset (T.Y i a)∩T.Branch (i+3) := by
      ext z
      simp only [mem_inter,G.mem_neighborFinset]
      constructor
      · intro h
        obtain ⟨j,b,rfl⟩ := T.mem_Ys.mp h.2
        have he := T.Opp i a j b h.1
        subst j
        exact ⟨h.1,T.mem_Branch.mpr ⟨b,rfl⟩⟩
      · exact fun h=>⟨h.1,T.Branch_subset _ h.2⟩
    exact congrArg Finset.card hh
  have he' : ∀ y∈T.Branch (i+3),degIn G T.Ys y=degIn G (T.Branch i) y := by
    intro y hy
    obtain ⟨a,rfl⟩ := T.mem_Branch.mp hy
    have hh : G.neighborFinset (T.Y (i+3) a)∩T.Ys=G.neighborFinset (T.Y (i+3) a)∩T.Branch i := by
      ext z
      simp only [mem_inter,G.mem_neighborFinset]
      constructor
      · intro h
        obtain ⟨j,b,rfl⟩ := T.mem_Ys.mp h.2
        have he := (T.Opp (i+3) a j b h.1).trans ((by decide : ∀ i : Fin 6,(i+3)+3=i) i)
        subst j
        exact ⟨h.1,T.mem_Branch.mpr ⟨b,rfl⟩⟩
      · exact fun h=>⟨h.1,T.Branch_subset _ h.2⟩
    exact congrArg Finset.card hh
  rw [T.AM_card_sum hg,T.AM_card_sum hg,sum_congr rfl he,sum_congr rfl he']
  exact degIn_symm G _ _

/-- Every matched child is counted in exactly one branch. -/
theorem AM_total : (∑ i : Fin 6,(T.AM i).card)=T.Ms.card := by
  classical
  have he : ∀ i : Fin 6,T.AM i=T.Ms.filter fun y=>y∈T.Branch i := by
    intro i
    ext y
    simp only [AM,Ms,mem_filter]
    constructor
    · intro h
      exact ⟨⟨T.Branch_subset i h.1,h.2⟩,h.1⟩
    · exact fun h=>⟨h.2,h.1.2⟩
  have he' : ∀ i : Fin 6,(T.AM i).card=∑ y∈T.Ms,if y∈T.Branch i then (1:ℕ) else 0 := by
    intro i
    rw [he,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hh : ∀ y∈T.Ms,(∑ i : Fin 6,if y∈T.Branch i then (1:ℕ) else 0)=1 := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp (mem_filter.mp hy).1
    have hS : (univ.filter fun j : Fin 6=>T.Y i a∈T.Branch j)={i} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,T.mem_Branch]
      constructor
      · rintro ⟨b,hb⟩
        have hh : (i,a)=(j,b) := T.Yinj hb
        exact (congrArg Prod.fst hh).symm
      · rintro rfl
        exact ⟨a,rfl⟩
    rw [←sum_filter,hS,sum_singleton]
  calc
    (∑ i : Fin 6,(T.AM i).card) = ∑ i : Fin 6,∑ y∈T.Ms,if y∈T.Branch i then (1:ℕ) else 0 :=
      sum_congr rfl (fun i _=>he' i)
    _ = ∑ y∈T.Ms,∑ i : Fin 6,if y∈T.Branch i then (1:ℕ) else 0 := sum_comm
    _ = T.Ms.card := by
      rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one]
      rfl

theorem label_branch_degree (hg : GirthSix G) {i : Fin 6} {z : V} (hz : z∈T.Zs) :
    degIn G (T.Branch i) z=(if i∈T.labels z then 1 else 0) := by
  classical
  have hle : degIn G (T.Branch i) z≤1 := by
    unfold degIn
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨a,rfl⟩ := T.mem_Branch.mp (mem_inter.mp hx).2
    obtain ⟨b,rfl⟩ := T.mem_Branch.mp (mem_inter.mp hy).2
    have hzX : ∀ j,z≠T.X j := fun _ h=>(T.mem_Zs.mp hz).2.1 (Or.inr ⟨_,h⟩)
    have he := Cycle6.outside_single_child (G:=G) hg T.X T.Y T.XY T.YXne T.children_two_distinct hzX
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1)
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    rw [he]
  by_cases hi : i∈T.labels z
  · obtain ⟨a,ha⟩ := T.mem_labels.mp hi
    have hpos : 0<degIn G (T.Branch i) z := card_pos.mpr
      ⟨T.Y i a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.symm,T.mem_Branch.mpr ⟨a,rfl⟩⟩⟩
    simp [hi]
    omega
  · have hn : degIn G (T.Branch i) z=0 := by
      by_contra! h
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<degIn G (T.Branch i) z)
      obtain ⟨a,ha⟩ := T.mem_Branch.mp (mem_inter.mp hx).2
      have hh := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
      rw [ha] at hh
      exact hi (T.mem_labels.mpr ⟨a,hh.symm⟩)
    simp [hi,hn]

theorem label_branch_count (hc : CubicOnSupport G) (hg : GirthSix G) (i : Fin 6) :
    (T.AM i).card+(T.HasLabel i).card=4 := by
  rw [T.AM_card_sum hg]
  have hd : ∀ y∈T.Branch i,degIn G T.Ys y+degIn G T.Zs y=2 := by
    intro y hy
    obtain ⟨a,rfl⟩ := T.mem_Branch.mp hy
    exact T.child_degree_budget hc
  have hh := sum_congr rfl hd
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,T.Branch_card,degIn_symm G (T.Branch i) T.Zs] at hh
  have he : ∀ z∈T.Zs,degIn G (T.Branch i) z=(if i∈T.labels z then 1 else 0) :=
    fun z hz=>T.label_branch_degree hg hz
  rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

/-- Finite label classifications unique to the six-cycle. -/
theorem qtwo_split : ∀ s : Finset (Fin 6),IndependentLabels s → s.card=2 →
    ∀ i∈s,(i+3∈s ∨ SameParity s) ∧ ¬(i+3∈s ∧ SameParity s) := by decide +kernel
theorem qthree_label : ∀ s : Finset (Fin 6),IndependentLabels s → s.card=3 →
    ∀ i : Fin 6,i∈s ↔ (∀ j∈s,branchParity j=branchParity i) := by decide +kernel
theorem qthree_split : ∀ s : Finset (Fin 6),IndependentLabels s → s.card=3 →
    ((∀ j∈s,branchParity j=0) ∨ (∀ j∈s,branchParity j=1)) ∧
      ¬((∀ j∈s,branchParity j=0) ∧ (∀ j∈s,branchParity j=1)) := by decide +kernel
theorem same_two_other : ∀ s : Finset (Fin 6),s.card=2 → SameParity s →
    ∀ i∈s,i+2∈s ∨ i+4∈s := by decide +kernel

theorem label_count_split (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) (i : Fin 6) :
    (T.HasLabel i).card=(T.OppSet i).card+(T.SameSet i).card+
      (T.ParitySet (branchParity i)).card := by
  classical
  have hprofile := T.actual_outer_profile hc hfar hg hm
  have hval : ∀ z∈T.Zs,(T.labels z).card=2 ∨ (T.labels z).card=3 := by
    intro z hz
    have hp := T.outside_labels_nonempty hc hfar hg hz
    have hle := independent_card _ (T.outside_labels_independent hc hfar hg hm hz)
    have hn : (T.labels z).card≠1 := by
      intro he
      have hh : z∈T.Ones := mem_filter.mpr ⟨hz,he⟩
      rw [hprofile.2.1] at hh
      simp at hh
    omega
  have hu : T.OppSet i∪T.SameSet i∪T.ParitySet (branchParity i)=T.HasLabel i := by
    ext z
    simp only [OppSet,SameSet,SameTwos,ParitySet,HasLabel,Twos,Threes,mem_union,mem_filter]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨h.1.1,h.2.1⟩
      · exact ⟨h.1.1.1,h.2⟩
      · exact ⟨h.1.1,(qthree_label _ (T.outside_labels_independent hc hfar hg hm h.1.1) h.1.2 i).mpr h.2⟩
    · rintro ⟨hz,hi⟩
      rcases hval z hz with h2|h3
      · have hh := (qtwo_split _ (T.outside_labels_independent hc hfar hg hm hz) h2 i hi).1
        rcases hh with h|h
        · exact Or.inl (Or.inl ⟨⟨hz,h2⟩,hi,h⟩)
        · exact Or.inl (Or.inr ⟨⟨⟨hz,h2⟩,h⟩,hi⟩)
      · exact Or.inr ⟨⟨hz,h3⟩,(qthree_label _ (T.outside_labels_independent hc hfar hg hm hz) h3 i).mp hi⟩
  have hdis1 : Disjoint (T.OppSet i) (T.SameSet i) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := mem_filter.mp hz
    have h2 := mem_filter.mp (mem_filter.mp hz').1
    have hh := qtwo_split _ (T.outside_labels_independent hc hfar hg hm (mem_filter.mp h1.1).1)
      (mem_filter.mp h1.1).2 i h1.2.1
    exact hh.2 ⟨h1.2.2,h2.2⟩
  have hdis2 : Disjoint (T.OppSet i∪T.SameSet i) (T.ParitySet (branchParity i)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h3 := (mem_filter.mp (mem_filter.mp hz').1).2
    rcases mem_union.mp hz with h|h
    · have h2 := (mem_filter.mp (mem_filter.mp h).1).2
      omega
    · have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      omega
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hdis2,card_union_of_disjoint hdis1] at hh
  exact hh.symm

theorem parity_count_total (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    (T.ParitySet 0).card+(T.ParitySet 1).card=T.Threes.card := by
  classical
  have hu : T.ParitySet 0∪T.ParitySet 1=T.Threes := by
    ext z
    simp only [ParitySet,Threes,mem_union,mem_filter]
    constructor
    · tauto
    · rintro ⟨hz,h3⟩
      have hh := (qthree_split _ (T.outside_labels_independent hc hfar hg hm hz) h3).1
      tauto
  have hdis : Disjoint (T.ParitySet 0) (T.ParitySet 1) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨hz3,ha⟩ := mem_filter.mp hz
    obtain ⟨hz0,h3⟩ := mem_filter.mp hz3
    have hb := (mem_filter.mp hz').2
    exact (qthree_split _ (T.outside_labels_independent hc hfar hg hm hz0) h3).2 ⟨ha,hb⟩
  have hh := congrArg Finset.card hu
  rwa [card_union_of_disjoint hdis] at hh

theorem opp_count_opposite (i : Fin 6) : (T.OppSet i).card=(T.OppSet (i+3)).card := by
  have h := (by decide : ∀ i : Fin 6,i+3+3=i) i
  have he : T.OppSet i=T.OppSet (i+3) := by
    ext z
    simp only [OppSet,mem_filter,h]
    tauto
  exact congrArg Finset.card he

theorem same_count_other (i : Fin 6) :
    (T.SameSet i).card≤(T.SameSet (i+2)).card+(T.SameSet (i+4)).card := by
  classical
  have hs : T.SameSet i⊆T.SameSet (i+2)∪T.SameSet (i+4) := by
    intro z hz
    obtain ⟨hS,hi⟩ := mem_filter.mp hz
    have h2 := (mem_filter.mp (mem_filter.mp hS).1).2
    have hP := (mem_filter.mp hS).2
    rcases same_two_other _ h2 hP i hi with h|h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hS,h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hS,h⟩))
  exact (card_le_card hs).trans (card_union_le _ _)

theorem same_count_matched (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (i : Fin 6) : (T.SameSet i).card≤(T.AM i).card := by
  classical
  have hSsub : T.SameSet i⊆T.Zs := fun z hz=>(mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  have h1 : ∀ z∈T.SameSet i,degIn G (T.Branch i) z=1 := by
    intro z hz
    rw [T.label_branch_degree hg (hSsub hz)]
    simp [(mem_filter.mp hz).2]
  have h2 : ∀ y∈T.Branch i,degIn G (T.SameSet i) y ≤ (if 0<degIn G T.Ys y then 1 else 0) := by
    intro y hy
    obtain ⟨a,rfl⟩ := T.mem_Branch.mp hy
    have hd := T.child_degree_budget hc (i:=i) (a:=a)
    by_cases hM : 0<degIn G T.Ys (T.Y i a)
    · have h := degIn_le G (T.SameSet i) T.Zs (T.Y i a) hSsub
      simp [hM]
      omega
    · have he : degIn G (T.SameSet i) (T.Y i a)=0 := by
        by_contra! h
        obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<degIn G (T.SameSet i) (T.Y i a))
        obtain ⟨hyz,hz⟩ := mem_inter.mp hz
        have hyz' := (G.mem_neighborFinset _ _).mp hyz
        have hu : T.unmatched i a := by
          intro j b h
          have hy' : T.Y j b∈T.Ys := T.mem_Ys.mpr ⟨j,b,rfl⟩
          have hm : T.Y j b∈G.neighborFinset (T.Y i a)∩T.Ys :=
            mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hy'⟩
          exact hM (card_pos.mpr ⟨_,hm⟩)
        have hdem := T.unmatched_neighbor_demand hfar (T.mem_Zs.mp (hSsub hz)) hu hyz'
        have hi := (mem_filter.mp hz).2
        have h2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
        have hpar := (mem_filter.mp (mem_filter.mp hz).1).2
        exact small_parity_no_demand _ _ hi (Or.inr ⟨h2,hpar⟩) hdem
      simp [hM,he]
  have h := sum_le_sum h2
  rw [degIn_symm G (T.Branch i) (T.SameSet i),sum_congr rfl h1,←sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at h
  exact h

end TubeFrame

#print axioms TubeFrame.AM_opposite
#print axioms TubeFrame.AM_total
#print axioms TubeFrame.label_count_split
end Erdos934Subcubic
