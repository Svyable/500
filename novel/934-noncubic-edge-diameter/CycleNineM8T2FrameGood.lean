/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native girth-safe construction of actual m8/t2 numeric frame.
Held uncompiled candidate, depends on actual data and shared admissibility.
-/
import CycleNineM8T2OuterPP
import CycleNineM8T2SharedAllowed
import CycleNineM8T2RawLoss
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 15000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem actual_direct_safe8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    let old:=C9EightTwo.cycleSpokes
    let new:=T.numericDirect8.map fun e=>(C9EightTwo.spoke e.1,C9EightTwo.spoke e.2)
    (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) old) new).isSome=true := by
  dsimp
  let old:=C9EightTwo.cycleSpokes
  let new:=T.numericDirect8.map fun e=>(C9EightTwo.spoke e.1,C9EightTwo.spoke e.2)
  let lab:=T.nativeLab8 P
  have hvalid : ∀ e∈old++new,e.1<32∧e.2<32∧e.1≠e.2∧G.Adj (lab e.1) (lab e.2) := by
    intro e he
    have hm : e∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8 :=
      List.mem_append.mpr (Or.inl he)
    obtain ⟨h1,h2,h3⟩ := T.numericFrame_edges_guard8 F hD e hm
    exact ⟨h1,h2,h3,T.nativeCore8_adjacency F hD P hlabels e hm⟩
  have hlab : ∀ e∈T.numericDirect8,
      lab (C9EightTwo.spoke e.1)=T.X (pairLabel8 e.1) ∧
        lab (C9EightTwo.spoke e.2)=T.X (pairLabel8 e.2) := by
    intro e he
    have hg := allPairs8_guard e (T.numericDirect8_sublist.mem he)
    let a : Fin 9 := ⟨e.1,hg.1⟩
    let b : Fin 9 := ⟨e.2,hg.2.1⟩
    have ha : pairLabel8 e.1=a := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.1
    have hb : pairLabel8 e.2=b := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.2.1
    rw [ha,hb]
    exact ⟨T.nativeLab8_spoke P a (ha ▸ hg.2.2.2.1),
      T.nativeLab8_spoke P b (hb ▸ hg.2.2.2.2)⟩
  have hinj : ∀ e∈T.numericDirect8,∀ p∈T.numericDirect8,
      C9Loss4Native.edgeImage lab (C9EightTwo.spoke e.1,C9EightTwo.spoke e.2)=
        C9Loss4Native.edgeImage lab (C9EightTwo.spoke p.1,C9EightTwo.spoke p.2)→e=p := by
    intro e he p hp hh
    have he' := allPairs8_guard e (T.numericDirect8_sublist.mem he)
    have hp' := allPairs8_guard p (T.numericDirect8_sublist.mem hp)
    change s(lab (C9EightTwo.spoke e.1),lab (C9EightTwo.spoke e.2))=
      s(lab (C9EightTwo.spoke p.1),lab (C9EightTwo.spoke p.2)) at hh
    rw [(hlab e he).1,(hlab e he).2,(hlab p hp).1,(hlab p hp).2,Sym2.eq_iff] at hh
    have hv : ∀ a b : Nat,a<9→b<9→pairLabel8 a∈spokeReps9 {0}→pairLabel8 b∈spokeReps9 {0}→
        T.X (pairLabel8 a)=T.X (pairLabel8 b)→a=b := by
      intro a b ha hb har hbr h
      have heq := T.actual_spoke_reps_inj F.cubic F.girth (hD.symm ▸ har) (hD.symm ▸ hbr) h
      have hv := congrArg Fin.val heq
      change a%9=b%9 at hv
      simpa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hv
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext (hv _ _ he'.1 hp'.1 he'.2.2.2.1 hp'.2.2.2.1 h1)
        (hv _ _ he'.2.1 hp'.2.1 he'.2.2.2.2 hp'.2.2.2.2 h2)
    · have h1' := hv _ _ he'.1 hp'.2.1 he'.2.2.2.1 hp'.2.2.2.2 h1
      have h2' := hv _ _ he'.2.1 hp'.1 he'.2.2.2.2 hp'.2.2.2.1 h2
      omega
  have hn : (new.map (C9Loss4Native.edgeImage lab)).Nodup := by
    rw [show new=T.numericDirect8.map (fun e=>(C9EightTwo.spoke e.1,C9EightTwo.spoke e.2)) from rfl,List.map_map]
    exact (allPairs8_nodup.filter _).map_on hinj
  have hdis : ∀ e∈old,C9Loss4Native.edgeImage lab e∉new.map (C9Loss4Native.edgeImage lab) := by
    intro e he hm
    obtain ⟨ed,hed,hEq⟩ := List.mem_map.mp hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hed
    obtain ⟨i,hi⟩ := T.cycleSpokes8_touches_cycle P e he
    change s(lab (C9EightTwo.spoke p.1),lab (C9EightTwo.spoke p.2))=s(lab e.1,lab e.2) at hEq
    rw [(hlab p hp).1,(hlab p hp).2,Sym2.eq_iff] at hEq
    change lab e.1=T.C i at hi
    rcases hEq with ⟨h,_⟩|⟨_,h⟩
    · exact T.spoke9_off_cycle F.cubic F.girth _ _ (h.trans hi)
    · exact T.spoke9_off_cycle F.cubic F.girth _ _ (h.trans hi)
  have hsafe := T.native_safe_append8 F lab old new hvalid hn hdis
  change (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) old) new).isSome=true
  rw [hsafe] <;> rfl

theorem actual_directGood8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    C9EightTwo.directGood T.numericDirect8=true := by
  obtain ⟨P,hP,hlabels⟩ := T.actual_positive_embedding8 F hD
  unfold C9EightTwo.directGood
  apply Bool.and_eq_true.mpr
  refine ⟨List.all_eq_true.mpr ?_,T.actual_direct_safe8 F hD P hlabels⟩
  intro u hu
  let r : Fin 9 := ⟨u,(reps_nat_bound8 u hu).1⟩
  have hr : r∈spokeReps9 {0} := (rep_list8 r).mp hu
  have hcap := T.numeric_spoke_capacity8 F hD hr
  exact decide_eq_true (by
    change (C9Loss4.neighbours T.numericDirect8 r.val).length+(C9EightTwo.raw [r.val]).length≤3
    omega : (C9Loss4.neighbours T.numericDirect8 u).length+(C9EightTwo.raw [u]).length≤3)


theorem spoke_num_inj8 {a b : Nat} (ha : a∈C9EightTwo.reps) (hb : b∈C9EightTwo.reps)
    (h : C9EightTwo.spoke a=C9EightTwo.spoke b) : a=b := by
  let r : Fin 9 := ⟨a,(reps_nat_bound8 a ha).1⟩
  let s : Fin 9 := ⟨b,(reps_nat_bound8 b hb).1⟩
  have hfin : ∀ r s : Fin 9, r∈spokeReps9 {0} → s∈spokeReps9 {0} →
      C9EightTwo.spoke r.val=C9EightTwo.spoke s.val → r=s := by decide +kernel
  exact congrArg Fin.val (hfin r s ((rep_list8 r).mp ha) ((rep_list8 s).mp hb) h)

theorem numericPositiveEdges_nodup8 :
    (C9EightTwo.positiveEdges T.numericFrame8).Nodup := by
  unfold C9EightTwo.positiveEdges
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro u hu
    let i : Fin (C9EightTwo.P T.numericFrame8) := ⟨u,List.mem_range.mp hu⟩
    apply (T.parent_entries_nodup8 (T.parent_getD_mem8 i)).map_on
    intro a ha b hb he
    have hm := T.parent_getD_mem8 i
    exact spoke_num_inj8 (T.parent_entries_bound8 hm ha) (T.parent_entries_bound8 hm hb)
      (congrArg Prod.snd he)
  · exact List.nodup_range.imp (fun {a b} hne e ha hb=>by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨s,_,he⟩ := List.mem_map.mp hb
      have h := congrArg Prod.fst he
      exact hne (by omega))

/-- Positive-edge insertion is sound in exactly the actual numeric
core, since the old edges are internal to CX and new edges attach
a distinct positive child to one representative spoke. -/
theorem actual_positive_safe8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (hP : univ.image P=T.L9s)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    (C9Loss4.safeEdges (C9EightTwo.directGraph T.numericDirect8)
      (C9EightTwo.positiveEdges T.numericFrame8)).isSome=true := by
  let old:=C9EightTwo.baseEdges T.numericFrame8
  let new:=C9EightTwo.positiveEdges T.numericFrame8
  let lab:=T.nativeLab8 P
  have hvalid : ∀ e∈old++new,e.1<32∧e.2<32∧e.1≠e.2∧G.Adj (lab e.1) (lab e.2) := by
    intro e he
    obtain ⟨h1,h2,h3⟩ := T.numericFrame_edges_guard8 F hD e he
    exact ⟨h1,h2,h3,T.nativeCore8_adjacency F hD P hlabels e he⟩
  have helem : ∀ e∈new,∃ u : Fin (C9EightTwo.P T.numericFrame8),∃ r : Fin 9,
      r∈spokeReps9 {0} ∧ e=(17+u.val,C9EightTwo.spoke r.val) ∧
      lab e.1=P u ∧ lab e.2=T.X r := by
    intro e he
    obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    let i : Fin (C9EightTwo.P T.numericFrame8) := ⟨u,List.mem_range.mp hu⟩
    let s : Fin 9 := ⟨r,T.parent_getD_bound8 i r hr⟩
    have hs : s∈spokeReps9 {0} := (rep_list8 s).mp
      (T.parent_entries_bound8 (T.parent_getD_mem8 i) hr)
    exact ⟨i,s,hs,rfl,T.nativeLab8_positive P i,T.nativeLab8_spoke P s hs⟩
  have huO : ∀ u : Fin (C9EightTwo.P T.numericFrame8),P u∈T.O9s := by
    intro u
    apply T.L_outer_R1
    rw [←hP]
    exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have himage_inj : ∀ e∈new,∀ p∈new,
      C9Loss4Native.edgeImage lab e=C9Loss4Native.edgeImage lab p→e=p := by
    intro e he p hp hh
    obtain ⟨u,r,hr,heq,hu,hr'⟩ := helem e he
    obtain ⟨v,t,hs,hpeq,hv,hs'⟩ := helem p hp
    change s(lab e.1,lab e.2)=s(lab p.1,lab p.2) at hh
    rw [hu,hr',hv,hs',Sym2.eq_iff] at hh
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · have hUV := P.injective h1
      have hRS := T.actual_spoke_reps_inj F.cubic F.girth (hD.symm ▸ hr) (hD.symm ▸ hs) h2
      rw [heq,hpeq,hUV,hRS]
    · exact ((mem_sdiff.mp (huO u)).2 (h1.symm ▸ T.X_mem_CX9 t)).elim
  have hn : (new.map (C9Loss4Native.edgeImage lab)).Nodup :=
    T.numericPositiveEdges_nodup8.map_on himage_inj
  have hdis : ∀ e∈old,C9Loss4Native.edgeImage lab e∉new.map (C9Loss4Native.edgeImage lab) := by
    intro e he hm
    obtain ⟨p,hp,hEq⟩ := List.mem_map.mp hm
    obtain ⟨u,r,hr,hpeq,hu,hr'⟩ := helem p hp
    have hbound := T.baseEdges8_core_bound e he
    have h1 := T.nativeLab8_core_mem P hbound.1
    have h2 := T.nativeLab8_core_mem P hbound.2
    change s(lab p.1,lab p.2)=s(lab e.1,lab e.2) at hEq
    rw [hu,hr',Sym2.eq_iff] at hEq
    rcases hEq with ⟨h,_⟩|⟨h,_⟩
    · exact (mem_sdiff.mp (huO u)).2 (h.symm ▸ h1)
    · exact (mem_sdiff.mp (huO u)).2 (h.symm ▸ h2)
  have hsafe := T.native_safe_append8 F lab old new hvalid hn hdis
  change (C9Loss4.safeEdges (C9Loss4.addEdges (List.replicate 32 0) old) new).isSome=true
  rw [hsafe] <;> rfl

theorem actual_frameGood8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    C9EightTwo.frameGood T.numericFrame8=true := by
  obtain ⟨P,hP,hlabels⟩ := T.actual_positive_embedding8 F hD
  unfold C9EightTwo.frameGood
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨T.numeric_spoke_capacity_all8 F hD,?_⟩,?_⟩,?_⟩,?_⟩
  · exact decide_eq_true (T.shared_raw_loss8 F hD)
  · exact T.actual_positive_safe8 F hD P hP hlabels
  · exact T.actual_numericFrame_demandOK8 F hD
  · exact T.actual_numeric_tariff_all8 F hD

#print axioms actual_positive_safe8
#print axioms actual_frameGood8
#print axioms actual_direct_safe8
#print axioms actual_directGood8
end Cycle9Frame
end Erdos934Subcubic
