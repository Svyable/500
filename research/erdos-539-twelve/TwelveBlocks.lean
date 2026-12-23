/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveCertBase
namespace Erdos539Twelve

def checkBlock (a : Node) (ps : List (List ℕ × ℕ)) : Bool :=
  match firstDup a.state.1 with
  | none => false
  | some t => ps.all fun p=>
    checkAux (a.state.2.length+1) (p.2::a.state.2) t a.kids
      a.state.1 (digits p.1) [] []

theorem checkNode_blocks (a : Node) (h : blocks.all (checkBlock a)=true) :
    checkNode a=true := by
  cases ht : firstDup a.state.1 with
  | none =>
    simp [blocks,checkBlock,ht] at h
  | some t =>
    simp only [checkNode,ht,←catalog_blocks,List.all_flatten]
    have he : checkBlock a = fun ps=>ps.all fun p=>
      checkAux (a.state.2.length+1) (p.2::a.state.2) t a.kids
        a.state.1 (digits p.1) [] [] := by
      funext ps
      simp only [checkBlock,ht]
    rw [he] at h
    exact h
end Erdos539Twelve
