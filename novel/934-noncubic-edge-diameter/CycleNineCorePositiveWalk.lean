/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Any actual short walk between core endpoints lies in
the core plus positive children. This is independent of the eight-
or nine-spoke case and enables PP-only optimistic edge tests.
Held uncompiled candidate.
-/
import CycleNineChildLabels
import CycleNineR1Ledger
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable (T : Cycle9Frame G)

theorem core_adj_positive_or_core8 {a y : V} (ha : a∈T.CX9)
    (he : G.Adj a y) : y∈T.CX9 ∨ y∈T.L9s := by
  by_cases hy : y∈T.CX9
  · exact Or.inl hy
  · obtain ⟨i,hi⟩ := T.core_adj_outside9 ha hy he
    have hyO : y∈T.O9s := mem_sdiff.mpr ⟨adj_active G he.symm,hy⟩
    have hq : 0<T.qR1 y := by
      apply card_pos.mpr
      refine ⟨T.X i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,T.X9s_mem i⟩⟩
      exact hi ▸ he.symm
    exact Or.inr (mem_filter.mpr ⟨hyO,hq⟩)

theorem short_walk_core_positive8 {a b : V} (ha : a∈T.CX9) (hb : b∈T.CX9)
    (w : G.Walk a b) (hw : w.length≤3) :
    ∀ z∈w.support,z∈T.CX9 ∨ z∈T.L9s := by
  cases w with
  | nil => simp [ha]
  | @cons _ x b e p =>
    have hx := T.core_adj_positive_or_core8 ha e
    simp only [Walk.length_cons] at hw
    cases p with
    | nil =>
      intro z hz
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact Or.inl ha
      · exact Or.inl hb
    | @cons _ y b f q =>
      simp only [Walk.length_cons] at hw
      cases q with
      | nil =>
        intro z hz
        simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl
        · exact Or.inl ha
        · exact hx
        · exact Or.inl hb
      | @cons _ z b g r =>
        simp only [Walk.length_cons] at hw
        cases r with
        | nil =>
          have hy := T.core_adj_positive_or_core8 hb g.symm
          intro v hv
          simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl|rfl|rfl|rfl
          · exact Or.inl ha
          · exact hx
          · exact hy
          · exact Or.inl hb
        | cons h r => simp only [Walk.length_cons] at hw; omega

/-- An actual no-far graph supplies a short walk between every pair
of mandatory core edges. No blank vertex is needed in such a walk. -/
theorem actual_core_edges_near_positive8 (hf : ¬HasFarEdges G 4) {a b c d : V}
    (ha : a∈T.CX9) (hb : b∈T.CX9) (hc : c∈T.CX9) (hd : d∈T.CX9)
    (h1 : G.Adj a b) (h2 : G.Adj c d) :
    ∃ x∈({a,b}:Set V),∃ y∈({c,d}:Set V),∃ w : G.Walk x y,
      w.length≤3 ∧ ∀ z∈w.support,z∈T.CX9 ∨ z∈T.L9s := by
  obtain ⟨x,hx,y,hy,w,hw⟩ := near_edges G hf h1 h2
  have hx' : x∈T.CX9 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> assumption
  have hy' : y∈T.CX9 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl <;> assumption
  exact ⟨x,hx,y,hy,w,by omega,T.short_walk_core_positive8 hx' hy' w (by omega)⟩

#print axioms core_adj_positive_or_core8
#print axioms short_walk_core_positive8
#print axioms actual_core_edges_near_positive8
end Cycle9Frame
end Erdos934Subcubic
