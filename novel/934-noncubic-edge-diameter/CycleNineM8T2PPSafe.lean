/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual positive-positive edge insertion and active support for m8/t2.
No weighted budget assumption.
-/
import CycleNineM8T2FrameGood
import CycleNineM8T2LabInjective
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem native_core_active8 (e : C9Loss4.Edge)
    (he : e∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8) :
    e.1<17+C9EightTwo.P T.numericFrame8 ∧
    e.2<17+C9EightTwo.P T.numericFrame8 ∧ (e.1<17∨e.2<17) := by
  rcases List.mem_append.mp he with hb|hp
  · obtain ⟨h1,h2⟩ := T.baseEdges8_core_bound e hb
    exact ⟨by omega,by omega,Or.inl h1⟩
  · obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    let i : Fin (C9EightTwo.P T.numericFrame8) := ⟨u,List.mem_range.mp hu⟩
    have hv := (reps_nat_bound8 r (T.parent_entries_bound8 (T.parent_getD_mem8 i) hr)).2
    have hu' := i.isLt
    change u<C9EightTwo.P T.numericFrame8 at hu'
    change 17+u<17+C9EightTwo.P T.numericFrame8 ∧
      C9EightTwo.spoke r<17+C9EightTwo.P T.numericFrame8 ∧
        (17+u<17∨C9EightTwo.spoke r<17)
    exact ⟨by omega,by omega,Or.inr hv⟩

theorem native_pp_edge8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (e : C9Loss4.Edge)
    (he : e∈T.numericOuterPP8 P) :
    17+e.1<17+C9EightTwo.P T.numericFrame8 ∧
    17+e.2<17+C9EightTwo.P T.numericFrame8 ∧
    17+e.1<17+e.2 ∧
    G.Adj (T.nativeLab8 P (17+e.1)) (T.nativeLab8 P (17+e.2)) := by
  obtain ⟨h1,h2,h3⟩ := T.numericOuterPP8_guard F hD P he
  let u : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.1,h1⟩
  let v : Fin (C9EightTwo.P T.numericFrame8) := ⟨e.2,h2⟩
  refine ⟨by omega,by omega,by omega,?_⟩
  change G.Adj (T.nativeLab8 P (17+u.val)) (T.nativeLab8 P (17+v.val))
  rw [T.nativeLab8_positive,T.nativeLab8_positive]
  exact ((T.numericOuterPP8_mem F hD P u v).mp he).2

theorem actual_pp_safe8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    C9Loss4.safeEdges (C9EightTwo.core T.numericFrame8)
      ((T.numericOuterPP8 P).map fun e=>(17+e.1,17+e.2))=
      some (C9Loss4.addEdges (C9EightTwo.core T.numericFrame8)
        ((T.numericOuterPP8 P).map fun e=>(17+e.1,17+e.2))) := by
  let old := C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8
  let new := (T.numericOuterPP8 P).map fun e=>(17+e.1,17+e.2)
  let lab := T.nativeLab8 P
  have hPsize := T.native_pp_size8 F hD
  have hnew : ∀ e∈new,e.1<17+C9EightTwo.P T.numericFrame8 ∧
      e.2<17+C9EightTwo.P T.numericFrame8 ∧ e.1<e.2 ∧
      17≤e.1 ∧ 17≤e.2 ∧ G.Adj (lab e.1) (lab e.2) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨h1,h2,h3,h4⟩ := T.native_pp_edge8 F hD P p hp
    exact ⟨h1,h2,h3,by omega,by omega,h4⟩
  have hvalid : ∀ e∈old++new,e.1<32∧e.2<32∧e.1≠e.2∧G.Adj (lab e.1) (lab e.2) := by
    intro e he
    rcases List.mem_append.mp he with ho|hn
    · obtain ⟨h1,h2,h3⟩ := T.numericFrame_edges_guard8 F hD e ho
      exact ⟨h1,h2,h3,T.nativeCore8_adjacency F hD P hlabels e ho⟩
    · obtain ⟨h1,h2,h3,_,_,h4⟩ := hnew e hn
      exact ⟨by omega,by omega,by omega,h4⟩
  have hn : new.Nodup := (T.numericOuterPP8_nodup F hD P).map_on (by
    intro e he p hp h
    exact Prod.ext (by have hh:=congrArg Prod.fst h; omega)
      (by have hh:=congrArg Prod.snd h; omega))
  have hinj : ∀ e∈new,∀ p∈new,
      C9Loss4Native.edgeImage lab e=C9Loss4Native.edgeImage lab p→e=p := by
    intro e he p hp h
    obtain ⟨e1,e2,e12,_,_,_⟩ := hnew e he
    obtain ⟨p1,p2,p12,_,_,_⟩ := hnew p hp
    change s(lab e.1,lab e.2)=s(lab p.1,lab p.2) at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext (T.nativeLab8_injOn F hD P hP e1 p1 h1)
        (T.nativeLab8_injOn F hD P hP e2 p2 h2)
    · have ha := T.nativeLab8_injOn F hD P hP e1 p2 h1
      have hb := T.nativeLab8_injOn F hD P hP e2 p1 h2
      omega
  have hdis : ∀ e∈old,C9Loss4Native.edgeImage lab e∉new.map (C9Loss4Native.edgeImage lab) := by
    intro e he hm
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
    obtain ⟨e1,e2,etouch⟩ := T.native_core_active8 e he
    obtain ⟨p1,p2,_,pL,pR,_⟩ := hnew p hp
    change s(lab p.1,lab p.2)=s(lab e.1,lab e.2) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1,h2⟩|⟨h1,h2⟩
    · have ha := T.nativeLab8_injOn F hD P hP p1 e1 h1
      have hb := T.nativeLab8_injOn F hD P hP p2 e2 h2
      omega
    · have ha := T.nativeLab8_injOn F hD P hP p1 e2 h1
      have hb := T.nativeLab8_injOn F hD P hP p2 e1 h2
      omega
  have hs := T.native_safe_append8 F lab old new hvalid (hn.map_on hinj) hdis
  exact hs

#print axioms native_core_active8
#print axioms native_pp_edge8
#print axioms actual_pp_safe8
end Cycle9Frame
end Erdos934Subcubic
