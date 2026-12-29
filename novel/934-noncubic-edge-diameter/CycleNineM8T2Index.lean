/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual positive embedding and total index with exact region identities.
Held candidate; no arbitrary-label injectivity claim outside active support.
-/
import CycleNineM8T2ParentGuard
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 10000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem actual_positive_embedding8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    ∃ P : Fin (C9EightTwo.P T.numericFrame8)↪V,univ.image P=T.L9s ∧
      ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val []) := by
  obtain ⟨xs,hlen,hn,he,hm⟩ := T.actual_numeric_parent_order8 F hD
  have hlenP : xs.length=C9EightTwo.P T.numericFrame8 := by
    simpa [C9EightTwo.P] using congrArg List.length hm
  have hcard : T.L9s.card=C9EightTwo.P T.numericFrame8 := by
    rw [←he,List.toFinset_card_of_nodup hn,hlenP]
  obtain ⟨h,P,hP,horder⟩ := ordered_list_embedding_fixed T.L9s xs hn he hcard
  refine ⟨P,hP,?_⟩
  intro u
  have hp : u.val<(C9EightTwo.parents T.numericFrame8).length := u.isLt
  have hx : u.val<xs.length := by rw [hlenP]; exact u.isLt
  have hget := congrArg (fun l : List (Finset (Fin 9))=>l.getD u.val ∅) hm
  rw [horder u]
  simpa [List.getD_eq_getElem?_getD,hx,hp] using hget

theorem native_positive_count8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    C9EightTwo.P T.numericFrame8+T.twoParent8.card=11 := by
  obtain ⟨xs,hlen,hn,he,hm⟩ := T.actual_numeric_parent_order8 F hD
  have hlenP : xs.length=C9EightTwo.P T.numericFrame8 := by
    simpa [C9EightTwo.P] using congrArg List.length hm
  omega

noncomputable def nativeIndex8 (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (z : V) : Nat := by
  classical
  exact if hc : ∃ i : Fin 9,T.C i=z then (Classical.choose hc).val
    else if hx : ∃ r : Fin 9,r∈spokeReps9 T.DoubleSet ∧ T.X r=z then
      C9EightTwo.spoke (Classical.choose hx).val
    else if hp : ∃ u : Fin (C9EightTwo.P T.numericFrame8),P u=z then
      17+(Classical.choose hp).val
    else 32

theorem nativeIndex8_cycle (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (i : Fin 9) :
    T.nativeIndex8 P (T.C i)=i.val := by
  classical
  have h : ∃ j : Fin 9,T.C j=T.C i := ⟨i,rfl⟩
  rw [nativeIndex8,dite_eq_left h]
  exact congrArg Fin.val (T.C.injective (Classical.choose_spec h))

theorem nativeIndex8_spoke (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (i : Fin 9) :
    T.nativeIndex8 P (T.X i)=C9EightTwo.spoke (C9EightTwo.rep i.val) := by
  classical
  have hc : ¬∃ j : Fin 9,T.C j=T.X i := by
    rintro ⟨j,h⟩
    exact T.spoke9_off_cycle F.cubic F.girth i j h.symm
  let r := spokeRep9 T.DoubleSet i
  have hr : r∈spokeReps9 T.DoubleSet := mem_filter.mpr
    ⟨mem_univ _,spokeRep9_idem _ (T.doubleSet_sparse F.cubic F.girth) i⟩
  have hx : ∃ j : Fin 9,j∈spokeReps9 T.DoubleSet ∧ T.X j=T.X i :=
    ⟨r,hr,T.actual_spoke_rep F.cubic F.girth i⟩
  rw [nativeIndex8,dite_eq_right hc,dite_eq_left hx]
  have he := T.actual_spoke_reps_inj F.cubic F.girth (Classical.choose_spec hx).1 hr
    ((Classical.choose_spec hx).2.trans (T.actual_spoke_rep F.cubic F.girth i).symm)
  rw [he]
  change C9EightTwo.spoke (spokeRep9 T.DoubleSet i).val=_
  rw [hD,rep_value8]

theorem nativeIndex8_positive (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hP : univ.image P=T.L9s) (u : Fin (C9EightTwo.P T.numericFrame8)) :
    T.nativeIndex8 P (P u)=17+u.val := by
  classical
  have hu : P u∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have houtside := (mem_sdiff.mp (T.L_outer_R1 hu)).2
  have hc : ¬∃ i : Fin 9,T.C i=P u := by
    rintro ⟨i,hi⟩
    exact houtside (hi ▸ T.C_mem_CX9 i)
  have hx : ¬∃ i : Fin 9,i∈spokeReps9 T.DoubleSet ∧ T.X i=P u := by
    rintro ⟨i,_,hi⟩
    exact houtside (hi ▸ T.X_mem_CX9 i)
  have hp : ∃ v : Fin (C9EightTwo.P T.numericFrame8),P v=P u := ⟨u,rfl⟩
  rw [nativeIndex8,dite_eq_right hc,dite_eq_right hx,dite_eq_left hp]
  rw [P.injective (Classical.choose_spec hp)]


theorem numericFrame_edges_guard8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    ∀ e∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8,
      e.1<32 ∧ e.2<32 ∧ e.1≠e.2 := by
  have hP := T.native_positive_count8 F hD
  intro e he
  rcases List.mem_append.mp he with h|h
  · change e∈((List.range 9).map fun i=>(i,(i+1)%9))++
      ((List.range 9).map fun i=>(i,C9EightTwo.spoke (C9EightTwo.rep i)))++
      (T.numericDirect8.map fun e=>(C9EightTwo.spoke e.1,C9EightTwo.spoke e.2)) at h
    simp only [List.mem_append,or_assoc] at h
    rcases h with h|h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      have hlt := List.mem_range.mp hi
      exact ⟨by omega,by omega,by omega⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      let t : Fin 9 := ⟨i,List.mem_range.mp hi⟩
      have ht : ∀ t : Fin 9,9≤C9EightTwo.spoke (C9EightTwo.rep t.val) ∧
          C9EightTwo.spoke (C9EightTwo.rep t.val)<17 := by decide +kernel
      obtain ⟨h1,h2⟩ := ht t
      change i<32 ∧ C9EightTwo.spoke (C9EightTwo.rep i)<32 ∧
        i≠C9EightTwo.spoke (C9EightTwo.rep i)
      have hlt := t.isLt
      change i<9 at hlt
      change 9≤C9EightTwo.spoke (C9EightTwo.rep i) at h1
      change C9EightTwo.spoke (C9EightTwo.rep i)<17 at h2
      omega
    · obtain ⟨ed,hed,rfl⟩ := List.mem_map.mp h
      have hg := allPairs8_guard ed (T.numericDirect8_sublist.mem hed)
      let r : Fin 9 := ⟨ed.1,hg.1⟩
      let s : Fin 9 := ⟨ed.2,hg.2.1⟩
      have hr : pairLabel8 ed.1=r := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.1
      have hs : pairLabel8 ed.2=s := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.2.1
      have hfinite : ∀ r s : Fin 9, r ∈ spokeReps9 {0} → s ∈ spokeReps9 {0} → r < s →
          C9EightTwo.spoke r.val<32 ∧ C9EightTwo.spoke s.val<32 ∧
            C9EightTwo.spoke r.val≠C9EightTwo.spoke s.val := by decide +kernel
      exact hfinite r s (hr ▸ hg.2.2.2.1) (hs ▸ hg.2.2.2.2) hg.2.2.1
  · obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
    have hu' : u<C9EightTwo.P T.numericFrame8 := List.mem_range.mp hu
    have hlt : u<(C9EightTwo.parents T.numericFrame8).length := hu'
    have hm : (C9EightTwo.parents T.numericFrame8).getD u []∈C9EightTwo.parents T.numericFrame8 := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
      exact List.getElem_mem hlt
    have hv' := (reps_nat_bound8 v (T.parent_entries_bound8 hm hv)).2
    change 17+u<32 ∧ C9EightTwo.spoke v<32 ∧ 17+u≠C9EightTwo.spoke v
    omega

theorem actual_numericFrame_demandOK8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    C9EightTwo.demandOK (C9EightTwo.core T.numericFrame8)=true := by
  obtain ⟨P,hP,hlabels⟩ := T.actual_positive_embedding8 F hD
  exact T.numericFrame_demandOK8 F hD (T.nativeIndex8 P) P
    (T.nativeIndex8_cycle P) (T.nativeIndex8_spoke F hD P)
    (T.nativeIndex8_positive P hP) hP hlabels (T.parent_getD_bound8)
    (T.numericFrame_edges_guard8 F hD)

#print axioms actual_numericFrame_demandOK8
#print axioms actual_positive_embedding8
#print axioms native_positive_count8
#print axioms nativeIndex8_cycle
#print axioms nativeIndex8_spoke
#print axioms nativeIndex8_positive
end Cycle9Frame
end Erdos934Subcubic
