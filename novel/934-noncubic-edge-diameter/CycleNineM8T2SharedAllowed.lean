/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Shared parent pairs are admissible by actual degree capacity and girth.
Held uncompiled native necessity candidate.
-/
import CycleNineM8T2Allowed
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem nativeLab8_core_mem (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    {n : Nat} (h : n<17) : T.nativeLab8 P n∈T.CX9 := by
  by_cases hn : n<9
  · rw [nativeLab8,dite_eq_left hn]
    exact T.C_mem_CX9 _
  · rw [nativeLab8,dite_eq_right hn,dite_eq_left h]
    exact T.X_mem_CX9 _

theorem baseEdges8_core_bound : ∀ e∈C9EightTwo.baseEdges T.numericFrame8,e.1<17∧e.2<17 := by
  intro e he
  unfold C9EightTwo.baseEdges at he
  simp only [List.mem_append,or_assoc] at he
  rcases he with h|h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    exact ⟨by omega,by omega⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    let j : Fin 9 := ⟨i,hi'⟩
    have ht : ∀ j : Fin 9,C9EightTwo.spoke (C9EightTwo.rep j.val)<17 := by decide +kernel
    exact ⟨by omega,ht j⟩
  · obtain ⟨ed,hed,rfl⟩ := List.mem_map.mp h
    have hg := allPairs8_guard ed (T.numericDirect8_sublist.mem hed)
    let a : Fin 9 := ⟨ed.1,hg.1⟩
    let b : Fin 9 := ⟨ed.2,hg.2.1⟩
    have ha : pairLabel8 ed.1=a := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.1
    have hb : pairLabel8 ed.2=b := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.2.1
    exact ⟨(reps_nat_bound8 a.val ((rep_list8 a).mpr (ha ▸ hg.2.2.2.1))).2,
      (reps_nat_bound8 b.val ((rep_list8 b).mpr (hb ▸ hg.2.2.2.2))).2⟩

theorem actual_sharedAllowed8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    T.numericShared8.Sublist (C9EightTwo.sharedAllowed T.numericDirect8) := by
  obtain ⟨P,hP,hlabels⟩ := T.actual_positive_embedding8 F hD
  let lab := T.nativeLab8 P
  let es := C9EightTwo.baseEdges T.numericFrame8
  let g := C9Loss4.addEdges (List.replicate 32 0) es
  unfold numericShared8 C9EightTwo.sharedAllowed
  apply filter_sublist_filter8
  intro e he h
  have hg := allPairs8_guard e he
  let a : Fin 9 := ⟨e.1,hg.1⟩
  let b : Fin 9 := ⟨e.2,hg.2.1⟩
  have ha : pairLabel8 e.1=a := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.1
  have hb : pairLabel8 e.2=b := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.2.1
  have har : a∈spokeReps9 {0} := ha ▸ hg.2.2.2.1
  have hbr : b∈spokeReps9 {0} := hb ▸ hg.2.2.2.2
  have hm : ({a,b}:Finset (Fin 9))∈T.multiMasks9 := by
    have he' := of_decide_eq_true h
    change pairMask8 (a.val,b.val)∈T.multiMasks9 at he'
    rwa [pairMask8_vals] at he'
  obtain ⟨z,hz,heq⟩ := mem_image.mp hm
  have hzO : z∈T.O9s := (mem_filter.mp hz).1
  have haZ : a∈T.childLabels9 z := by rw [heq]; simp
  have hbZ : b∈T.childLabels9 z := by rw [heq]; simp
  have hXa : lab (C9EightTwo.spoke e.1)=T.X a := T.nativeLab8_spoke P a har
  have hXb : lab (C9EightTwo.spoke e.2)=T.X b := T.nativeLab8_spoke P b hbr
  have h1 : G.Adj (lab (C9EightTwo.spoke e.1)) z := by rw [hXa]; exact (mem_filter.mp haZ).2
  have h2 : G.Adj z (lab (C9EightTwo.spoke e.2)) := by rw [hXb]; exact (mem_filter.mp hbZ).2.symm
  have hne : lab (C9EightTwo.spoke e.1)≠lab (C9EightTwo.spoke e.2) := by
    rw [hXa,hXb]
    intro eq
    have h := T.actual_spoke_reps_inj F.cubic F.girth (hD.symm ▸ har) (hD.symm ▸ hbr) eq
    have hv := congrArg Fin.val h
    change e.1=e.2 at hv
    omega
  let q : G.Walk (lab (C9EightTwo.spoke e.1)) (lab (C9EightTwo.spoke e.2)) :=
    .cons h1 (.cons h2 .nil)
  have hpath : q.IsPath := by simp [q,Walk.isPath_def,h1.ne,h2.ne.symm,hne]
  have hno : ¬C9Loss4.RowWithin g (C9EightTwo.spoke e.1) 3 (C9EightTwo.spoke e.2) := by
    apply C9Loss4Native.rowWithin_excluded_path G lab g F.girth q hpath
      (e:=s(lab (C9EightTwo.spoke e.1),z)) (by simp [q]) (by simp [q])
    intro x y hr
    have hguard := T.numericFrame_edges_guard8 F hD
    obtain ⟨ed,hed,hh⟩ := native_row_from_edges8 es x y
      (fun ed hed=>hguard ed (List.mem_append.mpr (Or.inl hed))) hr
    have hAdj := T.nativeCore8_adjacency F hD P hlabels ed (List.mem_append.mpr (Or.inl hed))
    have hbound := T.baseEdges8_core_bound ed hed
    have hx : lab ed.1∈T.CX9 := T.nativeLab8_core_mem P hbound.1
    have hy : lab ed.2∈T.CX9 := T.nativeLab8_core_mem P hbound.2
    have hn : C9Loss4Native.edgeImage lab ed≠s(lab (C9EightTwo.spoke e.1),z) := by
      intro he
      change s(lab ed.1,lab ed.2)=s(lab (C9EightTwo.spoke e.1),z) at he
      rw [Sym2.eq_iff] at he
      rcases he with ⟨_,h⟩|⟨h,_⟩
      · exact (mem_sdiff.mp hzO).2 (h ▸ hy)
      · exact (mem_sdiff.mp hzO).2 (h ▸ hx)
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hAdj,hn⟩
    · exact ⟨hAdj.symm,by simpa [C9Loss4Native.edgeImage,Sym2.eq_swap] using hn⟩
  have hnear : C9Loss4.near g (C9EightTwo.spoke e.1) (C9EightTwo.spoke e.2) 3=false := by
    cases hn : C9Loss4.near g (C9EightTwo.spoke e.1) (C9EightTwo.spoke e.2) 3 with
    | false => rfl
    | true => exact (hno (C9Loss4.near_sound _ _ _ _ hn)).elim
  have heS : e∈T.numericShared8 := List.mem_filter.mpr ⟨he,h⟩
  have hdeg : ∀ r : Fin 9,r∈spokeReps9 {0}→0<(C9Loss4.neighbours T.numericShared8 r.val).length →
      (C9Loss4.neighbours T.numericDirect8 r.val).length+(C9EightTwo.raw [r.val]).length<3 := by
    intro r hr hp
    have hc := T.numeric_spoke_capacity8 F hD hr
    omega
  have hposa : 0<(C9Loss4.neighbours T.numericShared8 a.val).length := by
    have hh : b.val∈C9Loss4.neighbours T.numericShared8 a.val :=
      (C9Loss4.mem_neighbours_iff _ _ _).mpr (Or.inl heS)
    exact List.length_pos_iff_ne_nil.mpr (fun he=>by rw [he] at hh; simp at hh)
  have hposb : 0<(C9Loss4.neighbours T.numericShared8 b.val).length := by
    have hh : a.val∈C9Loss4.neighbours T.numericShared8 b.val :=
      (C9Loss4.mem_neighbours_iff _ _ _).mpr (Or.inr heS)
    exact List.length_pos_iff_ne_nil.mpr (fun he=>by rw [he] at hh; simp at hh)
  have hdA := hdeg a har hposa
  have hdB := hdeg b hbr hposb
  change decide ((C9Loss4.neighbours T.numericDirect8 a.val).length+
      (C9EightTwo.raw [a.val]).length<3 ∧
      (C9Loss4.neighbours T.numericDirect8 b.val).length+
      (C9EightTwo.raw [b.val]).length<3) && !C9Loss4.near g (C9EightTwo.spoke e.1) (C9EightTwo.spoke e.2) 3=true
  simp [hdA,hdB,hnear]

#print axioms nativeLab8_core_mem
#print axioms baseEdges8_core_bound
#print axioms actual_sharedAllowed8
end Cycle9Frame
end Erdos934Subcubic
