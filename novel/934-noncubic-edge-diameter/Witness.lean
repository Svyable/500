/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeDiameter
import Mathlib.Tactic.FinCases

namespace Erdos934Subcubic

open Finset SimpleGraph
/-- The generalized quadrangle GQ(2,2) incidence graph, using duads of six
symbols (0..14) and synthemes (15..29), with edge (0,15) subdivided by 30.
The construction by subdivision is classical CCJK22, Section 2. -/
def neighborMask (v : Fin 31) : ℕ :=
  #[1073938432,1835008,14680064,117440512,939524096,153092096,302252032,541589504,76546048,604012544,276889600,37879808,135397376,17367040,2392064,1073758720,9217,6145,16450,8322,4354,16420,2180,1284,8232,2120,776,4144,1104,656,32769][v.val]!

def witnessAdj (u v : Fin 31) : Prop := (neighborMask u).testBit v.val = true

instance (u v : Fin 31) : Decidable (witnessAdj u v) :=
  inferInstanceAs (Decidable ((neighborMask u).testBit v.val = true))

def witnessGraph : SimpleGraph (Fin 31) where
  Adj := witnessAdj
  symm := by
    have h : ∀ u v : Fin 31, witnessAdj u v → witnessAdj v u := by decide
    exact ⟨fun {u v} huv => h u v huv⟩
  loopless := by
    have h : ∀ u : Fin 31, ¬ witnessAdj u u := by decide
    exact ⟨h⟩

instance : DecidableRel witnessGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (witnessAdj u v))

theorem witness_degree : ∀ v, (witnessGraph.neighborFinset v).card ≤ 3 := by decide

theorem witness_degree_two : (witnessGraph.neighborFinset (30 : Fin 31)).card = 2 := by decide

theorem witness_card : witnessGraph.edgeFinset.card = 46 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every root edge sees all 46 edges in its four-round nonbacktracking ball. -/
theorem witness_ball : ∀ a b : Fin 31, witnessGraph.Adj a b →
    witnessGraph.edgeFinset ⊆ ball witnessGraph 4 a b := by
  intro a
  fin_cases a <;> decide

theorem witness_no_far : ¬ HasFarEdges witnessGraph 4 := by
  rintro ⟨a,b,x,y,hab,hxy,hfar⟩
  have he : s(x,y) ∈ witnessGraph.edgeFinset := by simpa using hxy
  obtain ⟨p,hp,q,hq,hd⟩ := ball_hit_four witnessGraph (witness_ball a b hab he)
  exact (not_lt_of_ge (hfar p hp q hq)) hd

/-- Actual 46-edge example, not an abstract branching-tree count. -/
theorem sharp_noncubic :
    witnessGraph.edgeFinset.card = 46 ∧
    (∀ v, (witnessGraph.neighborFinset v).card ≤ 3) ∧
    (witnessGraph.neighborFinset (30 : Fin 31)).card = 2 ∧
    ¬ HasFarEdges witnessGraph 4 :=
  ⟨witness_card,witness_degree,witness_degree_two,witness_no_far⟩

end Erdos934Subcubic
