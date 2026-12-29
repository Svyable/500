/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held actual PP preparation and arc/domain transport candidate.
-/
import CycleNineR2NativeCost
import C9Loss4NativeArcAdapters
import C9Loss4NativePrefix
import C9Loss4FrameProjections
import C9Loss4NativeCrossPairs
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)
def positiveLab9 (P : Fin 10 ↪ V) (z : V) (n : Nat) : V :=
  if h : n<10 then P ⟨n,h⟩ else z

namespace R2EdgeContext
variable {T} (F : T.R2EdgeContext)
include F

theorem raw2_positive9 {i : Fin 9} {y : V} (hy : y∈T.O9s) (h : T.Raw2Hit9 i y) : y∈T.L9s := by
  obtain ⟨k,hk,_⟩ := h
  have hpos : 0<(T.directLabels9 y).card := card_pos.mpr ⟨k,hk⟩
  have hq : 0<T.qR1 y := by
    by_contra! hh
    have hzero := T.raw_label_zero_of_no_spoke9 (by change T.qR1 y=0; omega)
    omega
  exact mem_filter.mpr ⟨hy,hq⟩

theorem blank_no_raw4_9 {z : V} (hz : z∈T.Z9s) (i : Fin 9) : ¬T.Raw4Hit9 i z := by
  intro h
  obtain ⟨k,hk,_⟩ := h
  have hzero : (T.directLabels9 z).card=0 := T.Z_l0_R1 hz
  rw [card_eq_zero.mp hzero] at hk
  simp at hk

theorem blank_no_raw2_9 {z : V} (hz : z∈T.Z9s) (i : Fin 9) : ¬T.Raw2Hit9 i z := by
  intro h
  obtain ⟨k,hk,_⟩ := h
  have hzero : (T.directLabels9 z).card=0 := T.Z_l0_R1 hz
  rw [card_eq_zero.mp hzero] at hk
  simp at hk

theorem actual_positiveLab_arc9 (P : Fin 10 ↪ V) (z : V) (hz : z∈T.Z9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    (∀ j i,T.Raw4Hit9 i (positiveLab9 P z j)→((C9Loss4.frameData f).a4.getD j 0).testBit i.val=true) ∧
    (∀ j i,T.Raw2Hit9 i (positiveLab9 P z j)→((C9Loss4.frameData f).a2.getD j 0).testBit i.val=true) := by
  constructor
  · intro j i h
    by_cases hj : j<10
    · rw [positiveLab9,dite_eq_left hj] at h
      exact (T.native_frame_arc_hits9 F.cubic F.girth f hf hD P hlabels ⟨j,hj⟩ i).2 h
    · rw [positiveLab9,dite_eq_right hj] at h
      exact (F.blank_no_raw4_9 hz i h).elim
  · intro j i h
    by_cases hj : j<10
    · rw [positiveLab9,dite_eq_left hj] at h
      exact (T.native_frame_arc_hits9 F.cubic F.girth f hf hD P hlabels ⟨j,hj⟩ i).1 h
    · rw [positiveLab9,dite_eq_right hj] at h
      exact (F.blank_no_raw2_9 hz i h).elim

theorem actual_positiveLab_neighbour9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (z : V) {j : Nat} (hj : j<10) (i : Fin 9) (y : V)
    (hy : y∈G.neighborFinset (positiveLab9 P z j)∩T.O9s) (h : T.Raw2Hit9 i y) :
    ∃ k∈C9Loss4.neighbours (nativePPList (G:=G) P) j,positiveLab9 P z k=y := by
  have hyL := F.raw2_positive9 (mem_inter.mp hy).2 h
  rw [←hP] at hyL
  obtain ⟨k,_,rfl⟩ := mem_image.mp hyL
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
  rw [positiveLab9,dite_eq_left hj] at he
  exact ⟨k.val,(F.nativePP_neighbour_mem9 P ⟨j,hj⟩ k).mpr he,by rw [positiveLab9,dite_eq_left k.isLt]⟩

theorem actual_ppCover9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (z : V) (hz : z∈T.Z9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (e : C9Loss4.Edge) (he : e∈nativePPList (G:=G) P) :
    C9Loss4.ppCover (C9Loss4.frameData f) (nativePPList (G:=G) P) e=true := by
  obtain ⟨u,v⟩ := e
  have hg := nativePPList_guard P he
  let a : Fin 10 := ⟨u,hg.1⟩
  let b : Fin 10 := ⟨v,hg.2.1⟩
  have ha : P a∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have hb : P b∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  have hadj := (nativePPList_mem (G:=G) P a b).mp he |>.2
  have harc := F.actual_positiveLab_arc9 P z hz f hf hD hlabels
  have hbound := frameData_bounded_arcs9 f hf
  apply T.native_ppCover9 F.noFar F.case_data.1 _ _ (positiveLab9 P z)
    harc.1 harc.2 hbound.1 hbound.2
  · intro j hj i y hy h
    have hj' : j<10 := by rcases hj with rfl|rfl <;> omega
    exact F.actual_positiveLab_neighbour9 P hP z hj' i y hy h
  · rw [positiveLab9,dite_eq_left hg.1]
    exact T.L_outer_R1 ha
  · rw [positiveLab9,dite_eq_left hg.2.1]
    exact T.L_outer_R1 hb
  · rw [positiveLab9,dite_eq_left hg.1,positiveLab9,dite_eq_left hg.2.1]
    exact hadj

/-- Exact PP insertion legality from actual core rows, actual PP edges,
and the fact that every core row has a cycle/spoke endpoint. -/
theorem actual_pp_safe9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    let es := (nativePPList (G:=G) P).map (fun e=>(16+e.1,16+e.2))
    C9Loss4.safeEdges (C9Loss4.core f) es=some (C9Loss4.addEdges (C9Loss4.core f) es) := by
  classical
  dsimp only
  let pp := nativePPList (G:=G) P
  let es := pp.map (fun e=>(16+e.1,16+e.2))
  let lab := T.nativeLab f P B
  have hpp := F.nativePP_choice_of_image9 P hP
  have hcore := T.nativeCore_adjacency9 F.cubic F.girth f hf hD P B hlabels
  have hpos : ∀ e∈pp,lab (16+e.1)∈T.O9s ∧ lab (16+e.2)∈T.O9s := by
    intro e he
    have h := nativePPList_guard (G:=G) P he
    exact ⟨T.L_outer_R1 (T.nativeLab_positive_member f P B hP (by omega) (by omega)),
      T.L_outer_R1 (T.nativeLab_positive_member f P B hP (by omega) (by omega))⟩
  have hvalid : ∀ e∈es,e.1<(C9Loss4.core f).length ∧ e.2<(C9Loss4.core f).length ∧
      e.1≠e.2 ∧ G.Adj (lab e.1) (lab e.2) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have hg := nativePPList_guard (G:=G) P ha
    let u : Fin 10 := ⟨a.1,hg.1⟩
    let v : Fin 10 := ⟨a.2,hg.2.1⟩
    rw [C9Loss4.core_length]
    refine ⟨by omega,by omega,by omega,?_⟩
    change G.Adj (T.nativeLab f P B (16+u.val)) (T.nativeLab f P B (16+v.val))
    rw [T.nativeLab_positive,T.nativeLab_positive]
    exact (nativePPList_mem (G:=G) P u v).mp ha |>.2
  have hinj : ∀ a∈pp,∀ b∈pp,
      C9Loss4Native.edgeImage lab (16+a.1,16+a.2)=
        C9Loss4Native.edgeImage lab (16+b.1,16+b.2)→a=b := by
    intro a ha b hb hh
    have hag := nativePPList_guard (G:=G) P ha
    have hbg := nativePPList_guard (G:=G) P hb
    let i : Fin 10 := ⟨a.1,hag.1⟩
    let j : Fin 10 := ⟨a.2,hag.2.1⟩
    let k : Fin 10 := ⟨b.1,hbg.1⟩
    let l : Fin 10 := ⟨b.2,hbg.2.1⟩
    change s(T.nativeLab f P B (16+i.val),T.nativeLab f P B (16+j.val))=
      s(T.nativeLab f P B (16+k.val),T.nativeLab f P B (16+l.val)) at hh
    rw [T.nativeLab_positive,T.nativeLab_positive,T.nativeLab_positive,T.nativeLab_positive,Sym2.eq_iff] at hh
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext (congrArg Fin.val (P.injective h1)) (congrArg Fin.val (P.injective h2))
    · have h1' := congrArg Fin.val (P.injective h1)
      have h2' := congrArg Fin.val (P.injective h2)
      change a.1=b.2 at h1'
      change a.2=b.1 at h2'
      omega
  have hn : (es.map (C9Loss4Native.edgeImage lab)).Nodup := by
    rw [show es=pp.map (fun e=>(16+e.1,16+e.2)) from rfl,List.map_map]
    exact (nativePPList_nodup (G:=G) P).map_on hinj
  have hrow : ∀ a b,((C9Loss4.core f).getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ C9Loss4Native.edgeImage lab (a,b)∉es.map (C9Loss4Native.edgeImage lab) := by
    intro a b h
    obtain ⟨ha,hcore'⟩ := C9Loss4.core_row_sound f hf (fun a b=>G.Adj (lab a) (lab b))
      hcore (fun e he=>(hcore e he).symm) h
    refine ⟨ha,?_⟩
    intro hm
    obtain ⟨ab,hab,heq⟩ := List.mem_map.mp hm
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hab
    have hp := hpos e he
    change s(lab (16+e.1),lab (16+e.2))=s(lab a,lab b) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1,h2⟩|⟨h1,h2⟩
    · rcases hcore' with hc|hc
      · exact (mem_sdiff.mp hp.1).2 (h1.symm ▸ T.nativeLab_core_member f P B hc)
      · exact (mem_sdiff.mp hp.2).2 (h2.symm ▸ T.nativeLab_core_member f P B hc)
    · rcases hcore' with hc|hc
      · exact (mem_sdiff.mp hp.2).2 (h2.symm ▸ T.nativeLab_core_member f P B hc)
      · exact (mem_sdiff.mp hp.1).2 (h1.symm ▸ T.nativeLab_core_member f P B hc)
  exact C9Loss4Native.safeEdges_native G lab (C9Loss4.core f) F.girth es hvalid hn hrow

/-- Native cubic degree implies the numeric PP degrees are affordable. -/
theorem actual_pp_degree9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    ∀ u<10,(C9Loss4.frameData f).q.getD u 0+
      (C9Loss4.neighbours (nativePPList (G:=G) P) u).length≤3 := by
  intro u hu
  let i : Fin 10 := ⟨u,hu⟩
  have hx : P i∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hd := F.qd3 (T.L_outer_R1 hx)
  have hs := T.degLZ_R1 (P i)
  change (C9Loss4.frameData f).q.getD i.val 0+
    (C9Loss4.neighbours (nativePPList (G:=G) P) i.val).length≤3
  rw [(T.actual_frame_data9 F.cubic F.girth f hf hD P hlabels i).1,
    (F.nativePP_degree_mass9 P hP f hf hD hlabels i).1]
  omega

/-- Transport safe-edge proof through the exact finite Data projection. -/
theorem actual_pp_data_safe9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    let es := (nativePPList (G:=G) P).map (fun e=>(16+e.1,16+e.2))
    C9Loss4.safeEdges (C9Loss4.frameData f).g es=some (C9Loss4.addEdges (C9Loss4.core f) es) := by
  let es := (nativePPList (G:=G) P).map (fun e=>(16+e.1,16+e.2))
  have hcore := C9Loss4.frameData_core_eq f
  have hsafe0 := F.actual_pp_safe9 P hP B f hf hD hlabels
  exact (congrArg (fun graph=>C9Loss4.safeEdges graph es) hcore).trans hsafe0

set_option maxHeartbeats 30000000 in
/-- Actual PP list has successful static preparation. Each native
obligation was established separately before invoking the finite API. -/
theorem actual_preparePP9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V) (hB : univ.image B=T.Z9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    let d := C9Loss4.frameData f
    let pp := nativePPList (G:=G) P
    let g := C9Loss4.addEdges (C9Loss4.core f) (pp.map (fun e=>(16+e.1,16+e.2)))
    C9Loss4.preparePP true d pp=some ⟨(List.range 10).map
      (fun u=>3-d.q.getD u 0-(C9Loss4.neighbours pp u).length),
      pp,g,(List.range 10).map (fun u=>C9Loss4.reach g (C9Loss4.bit (16+u)) 3)⟩ := by
  let d := C9Loss4.frameData f
  let pp := nativePPList (G:=G) P
  let g := C9Loss4.addEdges (C9Loss4.core f) (pp.map (fun e=>(16+e.1,16+e.2)))
  have hdeg := F.actual_pp_degree9 P hP f hf hD hlabels
  have hcost := F.nativePP_cost9 P hP f hf hD hlabels
  have hsafe := F.actual_pp_data_safe9 P hP B f hf hD hlabels
  have hcov : ∀ e∈pp,C9Loss4.ppCover d pp e=true := by
    intro e he
    have hz : B 0∈T.Z9s := by rw [←hB]; exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    exact F.actual_ppCover9 P hP (B 0) hz f hf hD hlabels e he
  exact C9Loss4.preparePP_accepted d pp g hdeg hcost hsafe hcov

/-- The exact actual positive-neighbor list of a blank passes the
static arc coverage component. -/
theorem actual_crossCover9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (z : V) (hz : z∈T.Z9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (p : C9Loss4.PPData) (hpp : p.pp=nativePPList (G:=G) P) :
    C9Loss4.crossCover (C9Loss4.frameData f) p (nativeNbrList (G:=G) P z)=true := by
  have harc := F.actual_positiveLab_arc9 P z hz f hf hD hlabels
  have hbound := frameData_bounded_arcs9 f hf
  refine T.native_crossCover9 F.noFar F.case_data.1 (C9Loss4.frameData f) p (positiveLab9 P z)
    (nativeNbrList (G:=G) P z) z (T.Z_outer_R1 hz) (F.blank_no_raw4_9 hz)
    ?_ harc.1 harc.2 hbound.1 hbound.2 ?_ ?_
  · intro u hu
    obtain ⟨hu',hadj⟩ := (nativeNbrList_mem (G:=G) P z u).mp hu
    have hx : P ⟨u,hu'⟩∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rw [positiveLab9,dite_eq_left hu']
    exact ⟨T.L_outer_R1 hx,hadj.symm⟩
  · intro j hj i y hy h
    obtain ⟨hj',_⟩ := (nativeNbrList_mem (G:=G) P z j).mp hj
    rw [hpp]
    exact F.actual_positiveLab_neighbour9 P hP z hj' i y hy h
  · intro i y hy h
    have hyL := F.raw2_positive9 (mem_inter.mp hy).2 h
    rw [←hP] at hyL
    obtain ⟨k,_,rfl⟩ := mem_image.mp hyL
    have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    exact ⟨k.val,(nativeNbrList_mem (G:=G) P z k.val).mpr ⟨k.isLt,he⟩,
      by rw [positiveLab9,dite_eq_left k.isLt]⟩

end R2EdgeContext
#print axioms R2EdgeContext.actual_preparePP9
#print axioms R2EdgeContext.actual_crossCover9

#print axioms R2EdgeContext.actual_ppCover9
#print axioms R2EdgeContext.actual_pp_safe9
end Cycle9Frame
end Erdos934Subcubic
