/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native numeric-to-actual core labeling and forward core adjacency, m8/t2.
Held uncompiled candidate.
-/
import CycleNineM8T2Index
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

def nativeLab8 (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (n : Nat) : V :=
  if h : n<9 then T.C ⟨n,h⟩
  else if h : n<17 then T.X (pairLabel8 (C9EightTwo.reps.getD (n-9) 0))
  else if h : n<17+C9EightTwo.P T.numericFrame8 then P ⟨n-17,by omega⟩
  else T.C 0

theorem nativeLab8_cycle (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (i : Fin 9) :
    T.nativeLab8 P i.val=T.C i := by
  rw [nativeLab8,dite_eq_left i.isLt]

theorem nativeLab8_spoke (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (r : Fin 9)
    (hr : r∈spokeReps9 {0}) :
    T.nativeLab8 P (C9EightTwo.spoke r.val)=T.X r := by
  have hfinite : ∀ r : Fin 9,r∈spokeReps9 {0}→
      9≤C9EightTwo.spoke r.val ∧ C9EightTwo.spoke r.val<17 ∧
      pairLabel8 (C9EightTwo.reps.getD (C9EightTwo.spoke r.val-9) 0)=r := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := hfinite r hr
  rw [nativeLab8,dite_eq_right (by omega : ¬C9EightTwo.spoke r.val<9),dite_eq_left h2,h3]

theorem nativeLab8_spoke_raw (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V) (i : Fin 9) :
    T.nativeLab8 P (C9EightTwo.spoke (C9EightTwo.rep i.val))=T.X i := by
  let r := spokeRep9 T.DoubleSet i
  have hr : r∈spokeReps9 T.DoubleSet :=
    mem_filter.mpr ⟨mem_univ _,spokeRep9_idem _ (T.doubleSet_sparse F.cubic F.girth) i⟩
  have hr' : r∈spokeReps9 {0} := hD ▸ hr
  have hv : r.val=C9EightTwo.rep i.val := by
    change (spokeRep9 T.DoubleSet i).val=_
    rw [hD,rep_value8]
  rw [←hv,T.nativeLab8_spoke P r hr']
  exact T.actual_spoke_rep F.cubic F.girth i

theorem nativeLab8_positive (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (u : Fin (C9EightTwo.P T.numericFrame8)) :
    T.nativeLab8 P (17+u.val)=P u := by
  have h := u.isLt
  rw [nativeLab8,dite_eq_right (by omega : ¬17+u.val<9),
    dite_eq_right (by omega : ¬17+u.val<17),
    dite_eq_left (by omega : 17+u.val<17+C9EightTwo.P T.numericFrame8)]
  congr 1
  apply Fin.ext
  change 17+u.val-17=u.val
  omega

theorem nativeCore8_adjacency (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    ∀ e∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8,
      G.Adj (T.nativeLab8 P e.1) (T.nativeLab8 P e.2) := by
  intro e he
  unfold C9EightTwo.baseEdges C9EightTwo.positiveEdges at he
  simp only [List.mem_append,or_assoc] at he
  rcases he with h|h|h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let u : Fin 9 := ⟨i,List.mem_range.mp hi⟩
    change G.Adj (T.nativeLab8 P u.val) (T.nativeLab8 P (u+1).val)
    rw [T.nativeLab8_cycle,T.nativeLab8_cycle]
    exact T.cyc_next u
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let u : Fin 9 := ⟨i,List.mem_range.mp hi⟩
    rw [T.nativeLab8_cycle P u,T.nativeLab8_spoke_raw F hD P u]
    exact T.CX u
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    have hg := allPairs8_guard e (T.numericDirect8_sublist.mem he)
    let a : Fin 9 := ⟨e.1,hg.1⟩
    let b : Fin 9 := ⟨e.2,hg.2.1⟩
    have h := (T.numericDirect8_mem a b).mp he
    change G.Adj (T.nativeLab8 P (C9EightTwo.spoke a.val)) (T.nativeLab8 P (C9EightTwo.spoke b.val))
    rw [T.nativeLab8_spoke P a h.1.2.1,T.nativeLab8_spoke P b h.1.2.2]
    exact h.2
  · obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
    let i : Fin (C9EightTwo.P T.numericFrame8) := ⟨u,List.mem_range.mp hu⟩
    have hlt : r<9 := T.parent_getD_bound8 i r hr
    let s : Fin 9 := ⟨r,hlt⟩
    have hs : s∈T.childLabels9 (P i) := by
      rw [hlabels i]
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨r,hr,by apply Fin.ext; exact Nat.mod_eq_of_lt hlt⟩
    have hrep : s∈spokeReps9 {0} := hD ▸ T.child_label_subset9 (P i) hs
    rw [T.nativeLab8_positive P i,T.nativeLab8_spoke P s hrep]
    exact (mem_filter.mp hs).2.symm

#print axioms nativeLab8_cycle
#print axioms nativeLab8_spoke
#print axioms nativeLab8_positive
#print axioms nativeCore8_adjacency
end Cycle9Frame
end Erdos934Subcubic
