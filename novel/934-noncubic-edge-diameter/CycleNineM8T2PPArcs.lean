/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual PP arc necessity for m8/t2, including direct spoke paths.
-/
import CycleNineM8T2OuterPP
import C9Loss4ArcSemantics
namespace C9EightTwo
open C9Loss4

theorem raw4_fold_bounded8 (r : Nat) (xs : List Nat) (a : Nat)
    (hx : ∀ i∈xs,i<9) (ha : Bounded9 a) :
    Bounded9 (xs.foldl (fun a i=>if r.testBit i || r.testBit ((i+1)%9) then a|||bit i else a) a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons i xs ih =>
    simp only [List.foldl_cons]
    apply ih (hx:=fun j hj=>hx j (by simp [hj]))
    by_cases h : (r.testBit i || r.testBit ((i+1)%9))=true
    · rw [if_pos h]
      apply bounded9_or _ _ ha
      intro j hj
      cases hb : (bit i).testBit j with
      | false => rfl
      | true =>
        have he := (bit_testBit_iff i j).mp hb
        have hi := hx i (by simp)
        omega
    · rw [if_neg h]
      exact ha

theorem raw4_bounded8 (g : Graph) (u : Nat) : Bounded9 (raw4 g u) := by
  unfold raw4
  exact raw4_fold_bounded8 _ _ _ (fun _ hi=>List.mem_range.mp hi) (by intro i hi; simp)

end C9EightTwo

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem actual_a4_bounded8 : ∀ u,C9Loss4.Bounded9 ((C9EightTwo.data T.numericFrame8).a4.getD u 0) := by
  intro u
  rw [numeric_data_a4_proj8]
  by_cases h : u<C9EightTwo.P T.numericFrame8
  · simpa [List.getD_eq_getElem?_getD,h] using C9EightTwo.raw4_bounded8 (C9EightTwo.core T.numericFrame8) u
  · simp [List.getD_eq_getElem?_getD,h,C9Loss4.Bounded9]

theorem actual_a2_bounded8 : ∀ u,C9Loss4.Bounded9 ((C9EightTwo.data T.numericFrame8).a2.getD u 0) := by
  intro u
  rw [numeric_data_a2_proj8]
  by_cases h : u<C9EightTwo.P T.numericFrame8
  · have hl : u<(C9EightTwo.parents T.numericFrame8).length := h
    have hb := C9Loss4.arc2_bounded (C9EightTwo.raw ((C9EightTwo.parents T.numericFrame8).getD u []))
      (fun _ hk=>List.mem_range.mp (List.mem_filter.mp hk).1)
    simpa [List.getD_eq_getElem?_getD,hl] using hb
  · have hn : ¬u<(C9EightTwo.parents T.numericFrame8).length := h
    simp [List.getD_eq_getElem?_getD,hn,C9Loss4.Bounded9]

theorem actual_third_positive8 (i : Fin 9) {z : V} (hz : z∈T.O9s)
    (h : T.thirdCover9 i z=true) : z∈T.L9s := by
  obtain ⟨k,hk,_⟩ := (T.thirdCover9_spec i z).mp h
  have hl : 0<T.lR1 z := by
    change 0<(T.directLabels9 z).card
    exact card_pos.mpr ⟨k,hk⟩
  by_contra hn
  have hz' : z∈T.Z9s := mem_sdiff.mpr ⟨hz,hn⟩
  have hzero := T.Z_l0_R1 hz'
  omega

theorem actual_ppCover8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (e : C9Loss4.Edge) (he : e∈T.numericOuterPP8 P) :
    C9Loss4.ppCover (C9EightTwo.data T.numericFrame8) (T.numericOuterPP8 P) e=true := by
  let pp := T.numericOuterPP8 P
  obtain ⟨h1,h2,_⟩ := T.numericOuterPP8_guard F hD P he
  let u : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.1,h1⟩
  let v : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.2,h2⟩
  have hu : P u∈T.O9s := by
    apply T.L_outer_R1
    rw [←hP]
    exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have hv : P v∈T.O9s := by
    apply T.L_outer_R1
    rw [←hP]
    exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  have hadj := ((T.numericOuterPP8_mem F hD P u v).mp he).2
  apply (C9Loss4.ppCover_iff _ _ _ T.actual_a2_bounded8 T.actual_a4_bounded8).mpr
  intro k hk
  let i : Fin 9 := ⟨k,hk⟩
  have hthird : ∀ (a b : Fin (C9EightTwo.P T.numericFrame8)) y,
      y∈T.thirdNeighbors9 (P a) (P b) → T.thirdCover9 i y=true →
      ∃ j∈C9Loss4.removeLabel (C9Loss4.neighbours pp a.val) b.val,
        ((C9EightTwo.data T.numericFrame8).a2.getD j 0).testBit k=true := by
    intro a b y hy hf
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨ha,hO⟩ := mem_inter.mp hy
    have hL := T.actual_third_positive8 i hO hf
    rw [←hP] at hL
    obtain ⟨w,_,rfl⟩ := mem_image.mp hL
    have hne' : w.val≠b.val := fun hh=>hne (congrArg P (Fin.ext hh))
    have hp := (T.numericOuterPP8_adj F hD P a w).mp ((G.mem_neighborFinset _ _).mp ha)
    have hn := (C9Loss4.mem_neighbours_iff _ _ _).mpr hp
    exact ⟨w.val,List.mem_filter.mpr ⟨hn,by simpa using hne'⟩,
      T.actual_numeric_a2_8 F hD P hlabels w i hf⟩
  rcases T.outer9_edge_flags F.noFar hu hv hadj i with h|h|⟨y,hy,h⟩|⟨y,hy,h⟩
  · exact Or.inl (T.actual_numeric_a4_8 F hD P hP hlabels u i h)
  · exact Or.inr (Or.inl (T.actual_numeric_a4_8 F hD P hP hlabels v i h))
  · obtain ⟨w,hw,hbit⟩ := hthird u v y hy h
    exact Or.inr (Or.inr ⟨w,List.mem_append.mpr (Or.inl hw),hbit⟩)
  · obtain ⟨w,hw,hbit⟩ := hthird v u y hy h
    exact Or.inr (Or.inr ⟨w,List.mem_append.mpr (Or.inr hw),hbit⟩)

#print axioms actual_a4_bounded8
#print axioms actual_a2_bounded8
#print axioms actual_third_positive8
#print axioms actual_ppCover8
end Cycle9Frame
end Erdos934Subcubic
