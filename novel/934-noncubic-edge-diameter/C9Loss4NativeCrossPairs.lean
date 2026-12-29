/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import C9Loss4NativePrefix
import C9Loss4CoreRows

namespace Erdos934Subcubic
open SimpleGraph
namespace C9Loss4Native
variable {V : Type*} (G : SimpleGraph V) (lab : Nat→V)

/-- Native adjacency and any specified edge restriction persist after
adding a list of actual, valid numeric edges. -/
theorem row_addEdges_native (g : C9Loss4.Graph) (es : List C9Loss4.Edge)
    (P : Sym2 V→Prop)
    (hvalid : ∀ e∈es,e.1<g.length ∧ e.2<g.length ∧ e.1≠e.2)
    (hcore : ∀ a b,(g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ P (edgeImage lab (a,b)))
    (hes : ∀ e∈es,G.Adj (lab e.1) (lab e.2) ∧ P (edgeImage lab e))
    {a b : Nat} (h : ((C9Loss4.addEdges g es).getD a 0).testBit b=true) :
    G.Adj (lab a) (lab b) ∧ P (edgeImage lab (a,b)) := by
  rcases (C9Loss4.row_addEdges_iff g es a b hvalid).mp h with hh|⟨e,he,hEq⟩
  · exact hcore a b hh
  · obtain ⟨hadj,hP⟩ := hes e he
    rcases hEq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hadj,hP⟩
    · refine ⟨hadj.symm,?_⟩
      change P s(lab e.2,lab e.1)
      rw [Sym2.eq_swap]
      exact hP

section
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- If an actual blank provides a two-edge path between distinct
positive vertices, a row-prefix omitting that path's first edge
cannot contain a route of length at most three in girth six. -/
theorem near3_false_of_actual_two_edge_path (g : C9Loss4.Graph) (hg : GirthSix G)
    {u v : Nat} {z : V} (hneq : lab u≠lab v)
    (ha : G.Adj (lab u) z) (hb : G.Adj z (lab v))
    (hrow : ∀ a b,(g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ edgeImage lab (a,b)≠s(lab u,z)) :
    C9Loss4.near g u v 3=false := by
  let q : G.Walk (lab u) (lab v) := .cons ha (.cons hb .nil)
  have hpath : q.IsPath := by simp [q,Walk.isPath_def,ha.ne,hb.ne,hneq]
  have he : s(lab u,z)∈q.edges := by simp [q]
  have hlen : 3+q.length≤5 := by simp [q]
  cases hn : C9Loss4.near g u v 3 with
  | false => rfl
  | true =>
    exact False.elim ((rowWithin_excluded_path G lab g hg q hpath he hlen hrow)
      (C9Loss4.near_sound g u v 3 hn))
end

#print axioms row_addEdges_native
#print axioms near3_false_of_actual_two_edge_path
end C9Loss4Native
end Erdos934Subcubic
