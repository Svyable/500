/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenSearch
namespace Erdos539Eleven
abbrev State := List ℕ×List ℕ
structure Node where
  depth : ℕ
  state : State
  kids : List State

def checkNode (a : Node) : Bool :=
  (firstDup a.state.1).isSome && (supportedChildren a.state).all (fun z=>decide (z∈a.kids))

theorem checkNodeDup {a : Node} (h : checkNode a=true) : ∃ t,firstDup a.state.1=some t := by
  simp only [checkNode,Bool.and_eq_true] at h
  have h' := h.1
  cases hh : firstDup a.state.1 with
  | none => simp [hh] at h'
  | some t => exact ⟨t,rfl⟩

theorem checkNodeChild {a : Node} (h : checkNode a=true) {z : State} (hz : z∈supportedChildren a.state) :
    z∈a.kids := by
  simp only [checkNode,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 z hz)

end Erdos539Eleven
