/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Walk soundness for exact row-encoded subgraphs. A candidate edge
is not rejected merely because the full graph contains that edge:
the current prefix is proved to avoid all uninserted edges.
-/
import C9Loss4Semantics
import AdjacentRoot

namespace Erdos934Subcubic
open SimpleGraph

namespace C9Loss4Native
variable {V : Type*}
variable (G : SimpleGraph V) (lab : Nat → V)

def edgeImage (e : C9Loss4.Edge) : Sym2 V := s(lab e.1,lab e.2)

theorem rowWithin_walk (g : C9Loss4.Graph) (P : Sym2 V → Prop)
    (hrow : ∀ a b, (g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ P (edgeImage lab (a,b)))
    {u v k : Nat} (h : C9Loss4.RowWithin g u k v) :
    ∃ p : G.Walk (lab u) (lab v),p.length≤k ∧ ∀ e∈p.edges,P e := by
  induction h with
  | zero => exact ⟨Walk.nil,by simp,by simp⟩
  | stay h ih =>
    obtain ⟨p,hp,hP⟩ := ih
    exact ⟨p,by omega,hP⟩
  | @edge k w v h hb ih =>
    obtain ⟨p,hp,hP⟩ := ih
    obtain ⟨hadj,he⟩ := hrow w v hb
    let q : G.Walk (lab w) (lab v) := .cons hadj .nil
    refine ⟨p.append q,?_,?_⟩
    · simpa [q] using Nat.succ_le_succ hp
    · intro e hm
      rw [Walk.edges_append] at hm
      rcases List.mem_append.mp hm with hh|hh
      · exact hP e hh
      · have hEq : e=edgeImage lab (w,v) := by simpa [q,edgeImage] using hh
        exact hEq.symm ▸ he

section
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The same argument excludes a short row route whenever a known
actual path is short enough and uses an edge absent from the prefix.
The two-edge path through a not-yet-inserted blank is the cross-pair case. -/
theorem rowWithin_excluded_path (g : C9Loss4.Graph)
    (hg : GirthSix G) {u v k : Nat} (q : G.Walk (lab u) (lab v))
    (hq : q.IsPath) {e : Sym2 V} (he : e∈q.edges) (hlen : k+q.length≤5)
    (hrow : ∀ a b, (g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ edgeImage lab (a,b)≠e) :
    ¬ C9Loss4.RowWithin g u k v := by
  intro h
  obtain ⟨p,hp,havoid⟩ := rowWithin_walk G lab g
    (fun e' => e'≠e) hrow h
  have hp' := p.length_bypass_le_length
  have heq := short_paths_unique_g6 G hg p.bypass_isPath hq
    (by omega : p.bypass.length+q.length≤5)
  have hm : e∈p.bypass.edges := by rw [heq]; exact he
  exact havoid _ (p.edges_bypass_subset_edges hm) rfl

theorem rowWithin_excluded_edge (g : C9Loss4.Graph)
    (hg : GirthSix G) {u v : Nat} (he : G.Adj (lab u) (lab v))
    (hrow : ∀ a b, (g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ edgeImage lab (a,b)≠edgeImage lab (u,v)) :
    ¬ C9Loss4.RowWithin g u 4 v := by
  intro h
  obtain ⟨p,hp,havoid⟩ := rowWithin_walk G lab g
    (fun e=>e≠edgeImage lab (u,v)) hrow h
  let direct : G.Walk (lab u) (lab v) := .cons he .nil
  have hdirect : direct.IsPath := by simp [direct,Walk.isPath_def,he.ne]
  have hp' := p.length_bypass_le_length
  have heq := short_paths_unique_g6 G hg p.bypass_isPath hdirect
    (by change p.bypass.length+1≤5; omega)
  have hm : edgeImage lab (u,v)∈p.bypass.edges := by
    rw [heq]
    simp [direct,edgeImage]
  exact havoid _ (p.edges_bypass_subset_edges hm) rfl

/-- All uninserted edges are absent in the row prefix, and the
list has distinct actual unordered edges. Then each insertion is safe. -/
theorem noShortPrefixes_native (g : C9Loss4.Graph) (hg : GirthSix G)
    (es : List C9Loss4.Edge)
    (hvalid : ∀ e∈es,e.1<g.length ∧ e.2<g.length ∧ e.1≠e.2 ∧
      G.Adj (lab e.1) (lab e.2))
    (hnodup : (es.map (edgeImage lab)).Nodup)
    (hrow : ∀ a b,(g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ edgeImage lab (a,b)∉es.map (edgeImage lab)) :
    C9Loss4.NoShortPrefixes g es := by
  induction es generalizing g with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have hcur := hvalid (u,v) (by simp)
    have htail : ∀ e∈es,e.1<(C9Loss4.addEdge g u v).length ∧
        e.2<(C9Loss4.addEdge g u v).length ∧ e.1≠e.2 ∧
        G.Adj (lab e.1) (lab e.2) := by
      intro e he
      simpa [C9Loss4.addEdge] using hvalid e (by simp [he])
    simp only [List.map_cons,List.nodup_cons] at hnodup
    change (¬ C9Loss4.RowWithin g u 4 v) ∧
      C9Loss4.NoShortPrefixes (C9Loss4.addEdge g u v) es
    refine ⟨rowWithin_excluded_edge G lab g hg hcur.2.2.2 ?_,ih _ htail hnodup.2 ?_⟩
    · intro a b h
      obtain ⟨hadj,hn⟩ := hrow a b h
      exact ⟨hadj,fun heq=>hn (by rw [heq]; simp)⟩
    · intro a b h
      rcases (C9Loss4.row_addEdge_iff g u v a b hcur.1 hcur.2.1 hcur.2.2.1).mp h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨hadj,ha⟩ := hrow a b h
        exact ⟨hadj,fun hm=>ha (by simp [hm])⟩
      · exact ⟨hcur.2.2.2,hnodup.1⟩
      · refine ⟨hcur.2.2.2.symm,?_⟩
        rw [edgeImage,Sym2.eq_swap]
        exact hnodup.1

theorem safeEdges_native (g : C9Loss4.Graph) (hg : GirthSix G)
    (es : List C9Loss4.Edge)
    (hvalid : ∀ e∈es,e.1<g.length ∧ e.2<g.length ∧ e.1≠e.2 ∧
      G.Adj (lab e.1) (lab e.2))
    (hnodup : (es.map (edgeImage lab)).Nodup)
    (hrow : ∀ a b,(g.getD a 0).testBit b=true →
      G.Adj (lab a) (lab b) ∧ edgeImage lab (a,b)∉es.map (edgeImage lab)) :
    C9Loss4.safeEdges g es=some (C9Loss4.addEdges g es) :=
  C9Loss4.safeEdges_accepted_of_noShortPrefixes g es
    (noShortPrefixes_native G lab g hg es hvalid hnodup hrow)

end

#print axioms rowWithin_walk
#print axioms rowWithin_excluded_path
#print axioms rowWithin_excluded_edge
#print axioms noShortPrefixes_native
#print axioms safeEdges_native

end C9Loss4Native
end Erdos934Subcubic
