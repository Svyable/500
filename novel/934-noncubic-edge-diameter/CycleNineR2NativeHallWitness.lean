/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Held actual static cross-domain Hall witness candidate.
-/
import CycleNineR2NativePrepare
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)
namespace R2EdgeContext
variable {T} (F : T.R2EdgeContext)
include F

theorem unorderedPairs_nodup_sound {α : Type} [DecidableEq α] {s : List α}
    (hn : s.Nodup) {e : α×α} (he : e∈C9Loss4.unorderedPairs s) :
    e.1∈s ∧ e.2∈s ∧ e.1≠e.2 := by
  induction s with
  | nil => simp [C9Loss4.unorderedPairs] at he
  | cons x xs ih =>
    obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
    simp only [C9Loss4.unorderedPairs,List.mem_append] at he
    rcases he with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      refine ⟨by simp,by simp [hy],?_⟩
      intro heq
      change x=y at heq
      subst y
      exact hx hy
    · obtain ⟨ha,hb,hne⟩ := ih hn' h
      exact ⟨by simp [ha],by simp [hb],hne⟩

omit F in
/-- Every fixed finite core edge is below the blank coordinate block. -/
theorem coreEdges_nonblank_guard :
    C9Loss4.residualFrames.all (fun f=>(C9Loss4.coreEdges f).all
      (fun e=>decide (e.1<26 ∧ e.2<26)))=true := by decide +kernel

theorem nativeLab_no_blank9 (P : Fin 10 ↪ V) (B : Fin 6 ↪ V)
    (hP : univ.image P=T.L9s) (f : C9Loss4.Frame) {n : Nat} (hn : n<26) :
    T.nativeLab f P B n∉T.Z9s := by
  intro hz
  by_cases h : n<16
  · exact (mem_sdiff.mp (T.Z_outer_R1 hz)).2 (T.nativeLab_core_member f P B h)
  · exact (disjoint_left.mp T.outer_disjoint_R1)
      (T.nativeLab_positive_member f P B hP (by omega) hn) hz

/-- The prepared core-plus-PP graph contains only true native edges,
and neither endpoint is a blank. -/
theorem actual_prepared_rows9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    let lab := T.nativeLab f P B
    let es := (nativePPList (G:=G) P).map (fun e=>(16+e.1,16+e.2))
    ∀ a b,((C9Loss4.addEdges (C9Loss4.core f) es).getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ lab a∉T.Z9s ∧ lab b∉T.Z9s := by
  dsimp only
  intro a b h
  let lab := T.nativeLab f P B
  let es := (nativePPList (G:=G) P).map (fun e=>(16+e.1,16+e.2))
  have hcore := T.nativeCore_adjacency9 F.cubic F.girth f hf hD P B hlabels
  have hvalid : ∀ e∈es,e.1<(C9Loss4.core f).length ∧ e.2<(C9Loss4.core f).length ∧ e.1≠e.2 := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    have hg := nativePPList_guard (G:=G) P hx
    rw [C9Loss4.core_length]
    omega
  have hr : ∀ a b,((C9Loss4.core f).getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ lab a∉T.Z9s ∧ lab b∉T.Z9s := by
    intro a b hh
    obtain ⟨e,he,hEq⟩ := (C9Loss4.core_row_iff f hf a b).mp hh
    have hg := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp coreEdges_nonblank_guard) f hf)) e he)
    rcases hEq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hcore e he,F.nativeLab_no_blank9 P B hP f hg.1,F.nativeLab_no_blank9 P B hP f hg.2⟩
    · exact ⟨(hcore e he).symm,F.nativeLab_no_blank9 P B hP f hg.2,F.nativeLab_no_blank9 P B hP f hg.1⟩
  rcases (C9Loss4.row_addEdges_iff (C9Loss4.core f) es a b hvalid).mp h with hh|⟨e,he,hEq⟩
  · exact hr a b hh
  · obtain ⟨xy,hxy,rfl⟩ := List.mem_map.mp he
    have hg := nativePPList_guard (G:=G) P hxy
    let i : Fin 10 := ⟨xy.1,hg.1⟩
    let j : Fin 10 := ⟨xy.2,hg.2.1⟩
    have he' : G.Adj (lab (16+xy.1)) (lab (16+xy.2)) := by
      change G.Adj (T.nativeLab f P B (16+i.val)) (T.nativeLab f P B (16+j.val))
      rw [T.nativeLab_positive,T.nativeLab_positive]
      exact (nativePPList_mem (G:=G) P i j).mp hxy |>.2
    rcases hEq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨he',F.nativeLab_no_blank9 P B hP f (by omega),
        F.nativeLab_no_blank9 P B hP f (by omega)⟩
    · exact ⟨he'.symm,F.nativeLab_no_blank9 P B hP f (by omega),
        F.nativeLab_no_blank9 P B hP f (by omega)⟩

omit F in
/-- Exact numeric preparation data built from the actual PP list. -/
def actualPPData9 (P : Fin 10 ↪ V) (f : C9Loss4.Frame) : C9Loss4.PPData :=
  let d := C9Loss4.frameData f
  let pp := nativePPList (G:=G) P
  let g := C9Loss4.addEdges (C9Loss4.core f) (pp.map fun e=>(16+e.1,16+e.2))
  ⟨(List.range 10).map (fun u=>3-d.q.getD u 0-(C9Loss4.neighbours pp u).length),
    pp,g,(List.range 10).map (fun u=>C9Loss4.reach g (C9Loss4.bit (16+u)) 3)⟩

omit F in
theorem actualPPData_rem9 (P : Fin 10 ↪ V) (f : C9Loss4.Frame) (u : Fin 10) :
    (actualPPData9 (G:=G) P f).rem.getD u.val 0 =
      3-(C9Loss4.frameData f).q.getD u.val 0-
        (C9Loss4.neighbours (nativePPList (G:=G) P) u.val).length := by
  simp [actualPPData9,List.getD_eq_getElem?_getD]

theorem actualPPData_rem_native9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) (u : Fin 10) :
    (actualPPData9 (G:=G) P f).rem.getD u.val 0=T.dZ1 (P u) := by
  rw [actualPPData_rem9,(T.actual_frame_data9 F.cubic F.girth f hf hD P hlabels u).1,
    (F.nativePP_degree_mass9 P hP f hf hD hlabels u).1]
  have hx : P u∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have hd := F.qd3 (T.L_outer_R1 hx)
  have hs := T.degLZ_R1 (P u)
  omega

/-- Each actual blank's distinct positive neighbors cannot be joined
by a length-three route in the core-plus-PP graph, since that would
close a forbidden short cycle through the blank. -/
theorem actual_crossPairSafe9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V) (z : V) (hz : z∈T.Z9s)
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    C9Loss4.crossPairSafe (actualPPData9 (G:=G) P f) (nativeNbrList (G:=G) P z)=true := by
  apply C9Loss4.crossPairSafe_accepted
  intro e he
  have hp := F.unorderedPairs_nodup_sound (nativeNbrList_nodup (G:=G) P z) he
  obtain ⟨hu,hadjU⟩ := (nativeNbrList_mem (G:=G) P z e.1).mp hp.1
  obtain ⟨hv,hadjV⟩ := (nativeNbrList_mem (G:=G) P z e.2).mp hp.2.1
  let i : Fin 10 := ⟨e.1,hu⟩
  let j : Fin 10 := ⟨e.2,hv⟩
  let g := C9Loss4.addEdges (C9Loss4.core f)
    ((nativePPList (G:=G) P).map (fun e=>(16+e.1,16+e.2)))
  have hne : T.nativeLab f P B (16+e.1)≠T.nativeLab f P B (16+e.2) := by
    change T.nativeLab f P B (16+i.val)≠T.nativeLab f P B (16+j.val)
    rw [T.nativeLab_positive,T.nativeLab_positive]
    exact fun h=>hp.2.2 (congrArg Fin.val (P.injective h))
  have hU : G.Adj (T.nativeLab f P B (16+e.1)) z := by
    change G.Adj (T.nativeLab f P B (16+i.val)) z
    rw [T.nativeLab_positive]
    exact hadjU.symm
  have hV : G.Adj z (T.nativeLab f P B (16+e.2)) := by
    change G.Adj z (T.nativeLab f P B (16+j.val))
    rw [T.nativeLab_positive]
    exact hadjV
  have hnear := C9Loss4Native.near3_false_of_actual_two_edge_path G (T.nativeLab f P B) g F.girth hne hU hV
    (by
      intro a b h
      obtain ⟨ha,hna,hnb⟩:=F.actual_prepared_rows9 P hP B f hf hD hlabels a b h
      refine ⟨ha,?_⟩
      intro hh
      change s(T.nativeLab f P B a,T.nativeLab f P B b)=s(T.nativeLab f P B (16+e.1),z) at hh
      rw [Sym2.eq_iff] at hh
      rcases hh with ⟨_,h⟩|⟨h,_⟩
      · exact hnb (h.symm ▸ hz)
      · exact hna (h.symm ▸ hz))
  change (( (List.range 10).map (fun u=>C9Loss4.reach g (C9Loss4.bit (16+u)) 3)).getD e.1 0).testBit (16+e.2)=false
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hu]
  simpa only [Option.map_some,Option.getD_some,C9Loss4.near] using hnear

/-- The canonical actual blank shape has exactly the corresponding
numeric internal blank degrees. -/
theorem actual_BB_degree9 (B : Fin 6 ↪ V) (hB : univ.image B=T.Z9s)
    (path : Bool) (hshape : ∀ i j : Fin 6,G.Adj (B i) (B j) ↔
      (i=0∧j=1) ∨ (i=1∧j=0) ∨
      (if path then (i=1∧j=2) ∨ (i=2∧j=1)
       else (i=2∧j=3) ∨ (i=3∧j=2))) (b : Fin 6) :
    (C9Loss4.neighbours (C9Loss4.bbEdges path) b.val).length=T.dZ1 (B b) := by
  classical
  have hmatch : ∀ i j : Fin 6,
      j.val∈C9Loss4.neighbours (C9Loss4.bbEdges path) i.val ↔
      (i=0∧j=1) ∨ (i=1∧j=0) ∨ (if path then (i=1∧j=2) ∨ (i=2∧j=1)
       else (i=2∧j=3) ∨ (i=3∧j=2)) := by
    cases path <;> decide +kernel
  have hn := C9Loss4.bbEdges_neighbours_nodup path b.val b.isLt
  have hset : (C9Loss4.neighbours (C9Loss4.bbEdges path) b.val).toFinset=
      (nativeNbrList (G:=G) B (B b)).toFinset := by
    ext v
    simp only [List.mem_toFinset]
    constructor
    · intro hv
      have hv' : v<6 := by
        rcases (C9Loss4.mem_neighbours_iff _ _ _).mp hv with h|h
        · exact (C9Loss4.bbEdges_endpoints path _ h).2
        · have hh := C9Loss4.bbEdges_endpoints path _ h; omega
      exact (nativeNbrList_mem (G:=G) B (B b) v).mpr
        ⟨hv',(hshape b ⟨v,hv'⟩).mpr ((hmatch b ⟨v,hv'⟩).mp hv)⟩
    · intro hv
      obtain ⟨hv',he⟩ := (nativeNbrList_mem (G:=G) B (B b) v).mp hv
      exact (hmatch b ⟨v,hv'⟩).mpr ((hshape b ⟨v,hv'⟩).mp he)
  have hc := congrArg Finset.card hset
  rw [List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup (nativeNbrList_nodup (G:=G) B (B b)),
    nativeNbrList_length,hB] at hc
  exact hc

/-- The actual static cross list belongs to the corresponding exact
finite cross-domain for every blank. This is the Hall allowed-support
premise, and requires no sequential cross-edge insertion. -/
theorem actual_static_domain9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V) (hB : univ.image B=T.Z9s) (path : Bool)
    (hshape : ∀ i j : Fin 6,G.Adj (B i) (B j) ↔
      (i=0∧j=1) ∨ (i=1∧j=0) ∨
      (if path then (i=1∧j=2) ∨ (i=2∧j=1)
       else (i=2∧j=3) ∨ (i=3∧j=2)))
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val []))
    (b : Fin 6) :
    nativeNbrList (G:=G) P (B b)∈
      (C9Loss4.domains true (C9Loss4.frameData f) (actualPPData9 (G:=G) P f) path).getD b.val [] := by
  have hz : B b∈T.Z9s := by rw [←hB]; exact mem_image.mpr ⟨b,mem_univ _,rfl⟩
  rw [C9Loss4.domains_getD_exact _ _ _ _ b.isLt]
  apply C9Loss4.crossDomain_accepted
  · apply nativeNbrList_sublist_avail
    intro u hu
    have hpos : 0<T.dZ1 (P u) := card_pos.mpr
      ⟨B b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu.symm,hz⟩⟩
    rw [decide_eq_true_eq,F.actualPPData_rem_native9 P hP f hf hD hlabels u]
    exact hpos
  · rw [nativeNbrList_length,hP,F.actual_BB_degree9 B hB path hshape b]
    have hdeg := F.qd3 (T.Z_outer_R1 hz)
    rw [T.Z_q0_R1 hz,zero_add] at hdeg
    have hs := T.degLZ_R1 (B b)
    change T.dL1 (B b)=3-T.dZ1 (B b)
    omega
  · exact F.actual_crossPairSafe9 P hP B (B b) hz f hf hD hlabels
  · exact F.actual_crossCover9 P hP (B b) hz f hf hD hlabels _ rfl

/-- All actual cross rows supply precisely the hypotheses for the Hall
necessity contradiction, conditional only on the exact finite cut. -/
theorem actual_Hall_inputs9 (P : Fin 10 ↪ V) (hP : univ.image P=T.L9s)
    (B : Fin 6 ↪ V) (hB : univ.image B=T.Z9s) (path : Bool)
    (hshape : ∀ i j : Fin 6,G.Adj (B i) (B j) ↔
      (i=0∧j=1) ∨ (i=1∧j=0) ∨
      (if path then (i=1∧j=2) ∨ (i=2∧j=1)
       else (i=2∧j=3) ∨ (i=3∧j=2)))
    (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames) (hD : frameDouble9 f=T.DoubleSet)
    (hlabels : ∀ i : Fin 10,T.childLabels9 (P i)=toMask9 ((C9Loss4.parents f).getD i.val [])) :
    let p := actualPPData9 (G:=G) P f
    let S := nativeCross (G:=G) P B
    (∀ b<6,S b⊆range 10) ∧
    (∀ b<6,(S b).card=3-(C9Loss4.neighbours (C9Loss4.bbEdges path) b).length) ∧
    (∀ b<6,∀ u∈S b,((C9Loss4.domains true (C9Loss4.frameData f) p path).getD b []).any
      (fun s=>s.contains u)=true) ∧
    (∀ u<10,((range 6).filter fun b=>u∈S b).card≤p.rem.getD u 0) := by
  dsimp only
  refine ⟨fun b hb=>nativeCross_subset (G:=G) P B hb,?_,?_,?_⟩
  · intro b hb
    let i : Fin 6 := ⟨b,hb⟩
    rw [(F.nativeCross_budgets P B hP hB).1 b hb,F.actual_BB_degree9 B hB path hshape i]
  · intro b hb u hu
    let i : Fin 6 := ⟨b,hb⟩
    have hm := F.actual_static_domain9 P hP B hB path hshape f hf hD hlabels i
    apply C9Loss4.allowed_of_domain _ _ _ _ _ hm
    rw [nativeCross,dite_eq_left hb] at hu
    exact List.mem_toFinset.mp hu
  · intro u hu
    let i : Fin 10 := ⟨u,hu⟩
    rw [(F.nativeCross_budgets P B hP hB).2 u hu,
      F.actualPPData_rem_native9 P hP f hf hD hlabels i]
    have hx : P i∈T.L9s := by rw [←hP]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have hd := F.qd3 (T.L_outer_R1 hx)
    have hs := T.degLZ_R1 (P i)
    change 3-T.qR1 (P i)-T.dL1 (P i)≤T.dZ1 (P i)
    omega

end R2EdgeContext
#print axioms R2EdgeContext.actual_prepared_rows9
#print axioms R2EdgeContext.actualPPData_rem_native9
#print axioms R2EdgeContext.actual_crossPairSafe9
#print axioms R2EdgeContext.actual_BB_degree9
#print axioms R2EdgeContext.actual_static_domain9
#print axioms R2EdgeContext.actual_Hall_inputs9
end Cycle9Frame
end Erdos934Subcubic
