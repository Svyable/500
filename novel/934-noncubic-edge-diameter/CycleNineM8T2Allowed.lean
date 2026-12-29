/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact native directAllowed sublist in the finite m8/t2 core census.
Held candidate; further sharedAllowed and positive insertion proofs are separate.
-/
import CycleNineM8T2SafeCore
import C9EightTwoCensus
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem filter_sublist_filter8 {A : Type*} (xs : List A) (p q : A→Bool)
    (h : ∀ x∈xs,p x=true→q x=true) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht : ∀ y∈xs,p y=true→q y=true := fun y hy hp=>h y (by simp [hy]) hp
    by_cases hp : p x=true
    · have hq := h x (by simp) hp
      simpa [List.filter_cons,hp,hq] using List.Sublist.cons_cons x (ih ht)
    · by_cases hq : q x=true
      · simpa [List.filter_cons,hp,hq] using List.Sublist.cons x (ih ht)
      · simpa [List.filter_cons,hp,hq] using ih ht

theorem cycleSpokes8_valid (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0})
    (P : Fin (C9EightTwo.P T.numericFrame8)↪V)
    (hlabels : ∀ u,T.childLabels9 (P u)=toMask9 ((C9EightTwo.parents T.numericFrame8).getD u.val [])) :
    ∀ e∈C9EightTwo.cycleSpokes,e.1<32∧e.2<32∧e.1≠e.2∧
      G.Adj (T.nativeLab8 P e.1) (T.nativeLab8 P e.2) := by
  intro e he
  have hb : e∈C9EightTwo.baseEdges T.numericFrame8++C9EightTwo.positiveEdges T.numericFrame8 := by
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he)))
  obtain ⟨h1,h2,h3⟩ := T.numericFrame_edges_guard8 F hD e hb
  exact ⟨h1,h2,h3,T.nativeCore8_adjacency F hD P hlabels e hb⟩

theorem cycleSpokes8_touches_cycle (P : Fin (C9EightTwo.P T.numericFrame8)↪V) :
    ∀ e∈C9EightTwo.cycleSpokes,∃ i : Fin 9,T.nativeLab8 P e.1=T.C i := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let u : Fin 9 := ⟨i,List.mem_range.mp hi⟩
    exact ⟨u,T.nativeLab8_cycle P u⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let u : Fin 9 := ⟨i,List.mem_range.mp hi⟩
    exact ⟨u,T.nativeLab8_cycle P u⟩

theorem actual_directAllowed8 (F : EightSpokeTwoContext T) (hD : T.DoubleSet={0}) :
    T.numericDirect8.Sublist C9EightTwo.directAllowed := by
  obtain ⟨P,hP,hlabels⟩ := T.actual_positive_embedding8 F hD
  let lab := T.nativeLab8 P
  unfold numericDirect8 C9EightTwo.directAllowed
  apply filter_sublist_filter8
  intro e he h
  have hg := allPairs8_guard e he
  let a : Fin 9 := ⟨e.1,hg.1⟩
  let b : Fin 9 := ⟨e.2,hg.2.1⟩
  have ha : pairLabel8 e.1=a := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.1
  have hb : pairLabel8 e.2=b := by apply Fin.ext; exact Nat.mod_eq_of_lt hg.2.1
  have hXa : lab (C9EightTwo.spoke e.1)=T.X a := T.nativeLab8_spoke P a (ha ▸ hg.2.2.2.1)
  have hXb : lab (C9EightTwo.spoke e.2)=T.X b := T.nativeLab8_spoke P b (hb ▸ hg.2.2.2.2)
  have hadj : G.Adj (lab (C9EightTwo.spoke e.1)) (lab (C9EightTwo.spoke e.2)) := by
    rw [hXa,hXb]
    have h' := of_decide_eq_true h
    rw [ha,hb] at h'
    exact h'
  have hdis : ∀ p∈C9EightTwo.cycleSpokes,
      C9Loss4Native.edgeImage lab p≠C9Loss4Native.edgeImage lab (C9EightTwo.spoke e.1,C9EightTwo.spoke e.2) := by
    intro p hp heq
    obtain ⟨i,hi⟩ := T.cycleSpokes8_touches_cycle P p hp
    change s(lab p.1,lab p.2)=s(lab (C9EightTwo.spoke e.1),lab (C9EightTwo.spoke e.2)) at heq
    rw [hXa,hXb,Sym2.eq_iff] at heq
    change lab p.1=T.C i at hi
    rcases heq with ⟨h1,_⟩|⟨h1,_⟩
    · exact T.spoke9_off_cycle F.cubic F.girth a i (h1.symm.trans hi)
    · exact T.spoke9_off_cycle F.cubic F.girth b i (h1.symm.trans hi)
  have hn := T.native_near_direct_false8 F lab C9EightTwo.cycleSpokes _ _
    (T.cycleSpokes8_valid F hD P hlabels) hadj hdis
  change (!C9Loss4.near (C9Loss4.addEdges (List.replicate 32 0) C9EightTwo.cycleSpokes)
    (C9EightTwo.spoke e.1) (C9EightTwo.spoke e.2) 4)=true
  rw [hn]
  rfl

#print axioms filter_sublist_filter8
#print axioms actual_directAllowed8
end Cycle9Frame
end Erdos934Subcubic
