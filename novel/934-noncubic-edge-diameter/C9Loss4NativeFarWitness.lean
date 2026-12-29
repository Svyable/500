/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import C9Loss4ReachComplete
import EdgeDiameter

namespace Erdos934Subcubic
open SimpleGraph
open C9Loss4
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every actual walk is recognized by exact row adjacency when every actual adjacency is included and the
label embedding covers every incident (nonisolated) vertex. Isolated
ambient vertices need not be encoded. -/
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem rowWithin_of_actual_walk (g : C9Loss4.Graph)
    (lab : Fin g.length ↪ V)
    (hrow : ∀ i j, G.Adj (lab i) (lab j) → (g.getD i.val 0).testBit j.val=true)
    (hcover : ∀ a b, G.Adj a b → ∃ j,lab j=b)
    {a b : V} (w : G.Walk a b) :
    ∀ i j,lab i=a → lab j=b →
      C9Loss4.RowWithin g i.val w.length j.val := by
  induction w with
  | nil =>
    intro i j hi hj
    have he : i=j := lab.injective (hi.trans hj.symm)
    subst j
    exact C9Loss4.RowWithin.zero
  | @cons a b c hab w ih =>
    intro i j hi hj
    obtain ⟨k,hk⟩ := hcover a b hab
    have he : G.Adj (lab i) (lab k) := by rw [hi,hk]; exact hab
    have p : C9Loss4.RowWithin g i.val 1 k.val :=
      C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero (hrow i k he)
    have q := ih k j hk hj
    have h := p.append q
    rw [Walk.length_cons]
    simpa only [Nat.add_comm 1 w.length] using h

/-- A negative finite depth-three reachability bit is a genuine lower
bound on the actual extended graph distance, provided all actual adjacencies and
incident vertices are included in the row graph. -/
theorem actual_edist_ge_four_of_row_false (g : C9Loss4.Graph)
    (lab : Fin g.length ↪ V)
    (hrow : ∀ i j, G.Adj (lab i) (lab j) → (g.getD i.val 0).testBit j.val=true)
    (hcover : ∀ a b, G.Adj a b → ∃ j,lab j=b)
    (i j : Fin g.length) (h : C9Loss4.near g i.val j.val 3=false) :
    (4 : ℕ∞)≤G.edist (lab i) (lab j) := by
  by_contra! hn
  have htop : G.edist (lab i) (lab j)≠⊤ := by
    intro ht
    rw [ht] at hn
    exact (not_lt_of_ge le_top) hn
  obtain ⟨w,hw⟩ := G.exists_walk_of_edist_ne_top htop
  have hlen : w.length<4 := by
    rw [←hw] at hn
    exact_mod_cast hn
  have p := rowWithin_of_actual_walk G g lab hrow hcover w i j rfl rfl
  have ht := C9Loss4.near_complete g i.val j.val 3 (p.pad (by omega))
  rw [h] at ht
  contradiction

/-- An actual pair of mandatory edges with four negative depth-three
bits in any optimistic supergraph certifies far edges in the actual graph.
The supergraph may contain arbitrary additional edges. -/
theorem actual_far_edges_of_optimistic_certificate (g : C9Loss4.Graph)
    (lab : Fin g.length ↪ V)
    (hrow : ∀ i j, G.Adj (lab i) (lab j) → (g.getD i.val 0).testBit j.val=true)
    (hcover : ∀ a b, G.Adj a b → ∃ j,lab j=b)
    (a b c d : Fin g.length)
    (hab : G.Adj (lab a) (lab b))
    (hcd : G.Adj (lab c) (lab d))
    (hac : C9Loss4.near g a.val c.val 3=false)
    (had : C9Loss4.near g a.val d.val 3=false)
    (hbc : C9Loss4.near g b.val c.val 3=false)
    (hbd : C9Loss4.near g b.val d.val 3=false) :
    HasFarEdges G 4 := by
  refine ⟨lab a,lab b,lab c,lab d,hab,hcd,?_⟩
  intro u hu v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact actual_edist_ge_four_of_row_false G g lab hrow hcover a c hac
  · exact actual_edist_ge_four_of_row_false G g lab hrow hcover a d had
  · exact actual_edist_ge_four_of_row_false G g lab hrow hcover b c hbc
  · exact actual_edist_ge_four_of_row_false G g lab hrow hcover b d hbd

/-- An explicit pair of encoded edges with four negative depth-three
reachability bits certifies the actual far-edge proposition. -/
theorem actual_far_edges_of_row_certificate (g : C9Loss4.Graph)
    (lab : Fin g.length ↪ V)
    (hrow : ∀ i j, (g.getD i.val 0).testBit j.val=true ↔ G.Adj (lab i) (lab j))
    (hcover : ∀ a b, G.Adj a b → ∃ j,lab j=b)
    (a b c d : Fin g.length)
    (hab : (g.getD a.val 0).testBit b.val=true)
    (hcd : (g.getD c.val 0).testBit d.val=true)
    (hac : C9Loss4.near g a.val c.val 3=false)
    (had : C9Loss4.near g a.val d.val 3=false)
    (hbc : C9Loss4.near g b.val c.val 3=false)
    (hbd : C9Loss4.near g b.val d.val 3=false) :
    HasFarEdges G 4 :=
  actual_far_edges_of_optimistic_certificate G g lab (fun i j=>(hrow i j).mpr) hcover
    a b c d ((hrow a b).mp hab) ((hrow c d).mp hcd) hac had hbc hbd

#print axioms rowWithin_of_actual_walk
#print axioms actual_edist_ge_four_of_row_false
#print axioms actual_far_edges_of_optimistic_certificate
#print axioms actual_far_edges_of_row_certificate
end Erdos934Subcubic
