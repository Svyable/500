/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native numeric data labels: parent count, raw cycle labels, arc2 and
core reach arc4 for the actual m8/t2 positive vertices.
Held uncompiled candidate; no full frameGood claim.
-/
import CycleNineM8T2Tariff
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 15000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem parent_entries_nodup8 {M : List Nat} (hM : M∈C9EightTwo.parents T.numericFrame8) :
    M.Nodup := by
  change M∈(T.numericShared8.map fun e=>[e.1,e.2]) ++
    C9EightTwo.reps.flatMap (fun v=>List.replicate (singleSlot8 T.numericFrame8 v) [v]) at hM
  rcases List.mem_append.mp hM with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have hg := (allPairs8_guard e (T.numericShared8_sublist.mem he)).2.2.1
    simp [ne_of_lt hg]
  · obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp h
    have he : M=[v] := (List.mem_replicate.mp hh).2
    subst M
    simp

theorem toMask9_card_of_bounded8 (xs : List Nat) (hn : xs.Nodup)
    (hb : ∀ v∈xs,v<9) : (toMask9 xs).card=xs.length := by
  unfold toMask9
  rw [List.toFinset_card_of_nodup]
  · simp
  · induction xs with
    | nil => simp
    | cons a xs ih =>
      have h := List.nodup_cons.mp hn
      have ht : ∀ v∈xs,v<9 := fun v hv=>hb v (by simp [hv])
      apply List.nodup_cons.mpr
      refine ⟨?_,ih h.2 ht⟩
      intro he
      obtain ⟨v,hv,hval⟩ := List.mem_map.mp he
      have ha := hb a (by simp)
      have hv' := ht v hv
      have heq := congrArg Fin.val hval
      change v%9=a%9 at heq
      rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hv'] at heq
      exact h.1 (heq ▸ hv)

theorem parent_getD_mem8 (u : Fin (C9EightTwo.P T.numericFrame8)) :
    (C9EightTwo.parents T.numericFrame8).getD u.val []∈C9EightTwo.parents T.numericFrame8 := by
  have hlt : u.val<(C9EightTwo.parents T.numericFrame8).length := u.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

theorem numeric_data_q_proj8 (f : C9EightTwo.Frame) :
    (C9EightTwo.data f).q=(C9EightTwo.parents f).map List.length := by
  simp only [C9EightTwo.data]

theorem numeric_data_a2_proj8 (f : C9EightTwo.Frame) :
    (C9EightTwo.data f).a2=((C9EightTwo.parents f).map C9EightTwo.raw).map C9Loss4.arc2 := by
  simp only [C9EightTwo.data]

theorem numeric_data_a4_proj8 (f : C9EightTwo.Frame) :
    (C9EightTwo.data f).a4=(List.range (C9EightTwo.P f)).map
      (C9EightTwo.raw4 (C9EightTwo.core f)) := by
  simp only [C9EightTwo.data]

theorem actual_numeric_q8 (F : EightSpokeTwoContext T)
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (u : Fin (C9EightTwo.P T.numericFrame8)) :
    (C9EightTwo.data T.numericFrame8).q.getD u.val 0=T.qR1 (P u) := by
  have hlt : u.val<(C9EightTwo.parents T.numericFrame8).length := u.isLt
  rw [numeric_data_q_proj8]
  have hq := T.childLabels9_card_eq_q9 F.cubic F.girth (P u)
  rw [hlabels u,toMask9_card_of_bounded8 _ (T.parent_entries_nodup8 (T.parent_getD_mem8 u))
    (T.parent_getD_bound8 u)] at hq
  simpa [List.getD_eq_getElem?_getD,hlt] using hq

theorem actual_numeric_raw_mem8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (u : Fin (C9EightTwo.P T.numericFrame8)) (i : Fin 9) :
    i.val∈C9EightTwo.raw ((C9EightTwo.parents T.numericFrame8).getD u.val []) ↔
      i∈T.directLabels9 (P u) := by
  let ps := (C9EightTwo.parents T.numericFrame8).getD u.val []
  rw [T.maskRaw_mem9 F.cubic F.girth (P u) i,hlabels u]
  change i.val∈C9EightTwo.raw ps ↔ spokeRep9 T.DoubleSet i∈toMask9 ps
  rw [hD]
  have hv := rep_value8 i
  constructor
  · intro h
    have hm : C9EightTwo.rep i.val∈ps := by
      simpa [C9EightTwo.raw,i.isLt] using h
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨_,hm,?_⟩
    apply Fin.ext
    change C9EightTwo.rep i.val%9=(spokeRep9 {0} i).val
    rw [←hv,Nat.mod_eq_of_lt (spokeRep9 {0} i).isLt]
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have hl := T.parent_getD_bound8 u r hr
    have hval := congrArg Fin.val he
    change r%9=(spokeRep9 {0} i).val at hval
    rw [Nat.mod_eq_of_lt hl,hv] at hval
    have hmem : C9EightTwo.rep i.val∈ps := hval ▸ hr
    simp [C9EightTwo.raw,i.isLt,hmem]

theorem actual_numeric_a2_8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (u : Fin (C9EightTwo.P T.numericFrame8)) (i : Fin 9)
    (h : T.thirdCover9 i (P u)=true) :
    ((C9EightTwo.data T.numericFrame8).a2.getD u.val 0).testBit i.val=true := by
  have hlt : u.val<(C9EightTwo.parents T.numericFrame8).length := u.isLt
  have he : (C9EightTwo.data T.numericFrame8).a2.getD u.val 0=
      C9Loss4.arc2 (C9EightTwo.raw ((C9EightTwo.parents T.numericFrame8).getD u.val [])) := by
    rw [numeric_data_a2_proj8]
    simp [List.getD_eq_getElem?_getD,hlt]
  rw [he,C9Loss4.arc2_bit]
  obtain ⟨k,hk,hk'⟩ := (T.thirdCover9_spec i (P u)).mp h
  refine ⟨k.val,(T.actual_numeric_raw_mem8 F hD P hlabels u k).mpr hk,?_⟩
  rcases hk' with rfl|rfl
  · exact Or.inr rfl
  · left
    have hfin : ∀ i : Fin 9,i.val=((i+1).val+8)%9 := by decide +kernel
    exact hfin i


theorem actual_numeric_a4_8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []))
    (u : Fin (C9EightTwo.P T.numericFrame8)) (i : Fin 9)
    (h : T.directCover9 i (P u)=true) :
    ((C9EightTwo.data T.numericFrame8).a4.getD u.val 0).testBit i.val=true := by
  let f := T.numericFrame8
  let idx := T.nativeIndex8 P
  have hvalid := T.numericFrame_edges_guard8 F hD
  have hcore : ∀ a∈T.CX9,∀ b∈T.CX9,G.Adj a b→
      ((C9EightTwo.core f).getD (idx a) 0).testBit (idx b)=true := by
    intro a ha b hb hadj
    apply native_core_edge_bit8 f idx hvalid
    rcases T.nativeBases_complete8 F hD idx (T.nativeIndex8_cycle P)
      (T.nativeIndex8_spoke F hD P) ha hb hadj with h|h
    · exact Or.inl (List.mem_append.mpr (Or.inl h))
    · exact Or.inr (List.mem_append.mpr (Or.inl h))
  have hchild : ∀ j : Fin 9,∀ z∈T.L9s,G.Adj (T.X j) z→
      ((C9EightTwo.core f).getD (idx (T.X j)) 0).testBit (idx z)=true ∧
      ((C9EightTwo.core f).getD (idx z) 0).testBit (idx (T.X j))=true := by
    intro j z hz hadj
    have he := T.nativePositive_complete8 F hD idx P (T.nativeIndex8_spoke F hD P)
      (T.nativeIndex8_positive P hP) hP hlabels (T.parent_getD_bound8) j z hz hadj
    have hm : (idx z,idx (T.X j))∈C9EightTwo.baseEdges f++C9EightTwo.positiveEdges f :=
      List.mem_append.mpr (Or.inr he)
    exact ⟨native_core_edge_bit8 f idx hvalid (Or.inr hm),
      native_core_edge_bit8 f idx hvalid (Or.inl hm)⟩
  have hu : P u∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have hr := T.native_directCover_near8 F f idx (T.nativeIndex8_cycle P) hcore hchild (P u) hu i h
  have hindex : idx (P u)=17+u.val := T.nativeIndex8_positive P hP u
  rw [hindex] at hr
  have hdata : (C9EightTwo.data f).a4.getD u.val 0=C9EightTwo.raw4 (C9EightTwo.core f) u.val := by
    have hlt : u.val<(List.range (C9EightTwo.P f)).length := by simpa [f] using u.isLt
    rw [numeric_data_a4_proj8,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlt]
    simp
  rw [hdata]
  exact (raw4_near8 _ _ _).mpr hr

theorem actual_numeric_tariff_all8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    ((List.range 9).all (fun i=>decide (17≤C9EightTwo.tariff T.numericFrame8
      (C9EightTwo.data T.numericFrame8) i)))=true := by
  obtain ⟨P,hP,hlabels⟩ := T.actual_positive_embedding8 F hD
  apply List.all_eq_true.mpr
  intro i hi
  let j : Fin 9 := ⟨i,List.mem_range.mp hi⟩
  exact decide_eq_true (T.native_tariff_lower8 F T.numericFrame8 P hP (C9EightTwo.data T.numericFrame8) j
    (T.actual_numeric_q8 F P hlabels)
    (fun u h=>T.actual_numeric_a4_8 F hD P hP hlabels u j h)
    (fun u h=>T.actual_numeric_a2_8 F hD P hlabels u j h))

#print axioms actual_numeric_tariff_all8
#print axioms toMask9_card_of_bounded8
#print axioms actual_numeric_q8
#print axioms actual_numeric_raw_mem8
#print axioms actual_numeric_a2_8
end Cycle9Frame
end Erdos934Subcubic
