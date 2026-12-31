/- Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped BigOperators

namespace SmallCutTwins

set_option maxHeartbeats 4000000

/-- Parent arrays for the crossed bridge `AC|BD` and `AD|BC`, rooted at 0. -/
def mixedLeft : Array Nat :=
  #[0,0,1,1,1,1,0,6,7,6,9,0,0,0,13,14,0,16,17,17,17,20,16,22,22,22,25,16,27,16,29,29]

def mixedRight : Array Nat :=
  #[0,0,1,1,1,1,0,6,7,6,9,0,11,0,13,13,0,16,17,17,17,20,16,22,22,22,25,16,16,16,29,30]

def parent32 (p : Array Nat) (v : Fin 32) : Fin 32 :=
  ⟨p[v.val]! % 32, Nat.mod_lt _ (by decide)⟩

/-- The underlying ordinary unweighted graph of a parent array. -/
def parentGraph (p : Array Nat) : SimpleGraph (Fin 32) :=
  SimpleGraph.fromRel (fun u v => u = parent32 p v)

instance (p : Array Nat) : DecidableRel (parentGraph p).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun u v => u = parent32 p v)).Adj)

theorem parent_descent_tree (p : Array Nat)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (hdegree : ∑ v : Fin 32, (parentGraph p).degree v = 62) :
    (parentGraph p).IsTree := by
  let G := parentGraph p
  have reach (k : Nat) : ∀ v : Fin 32, v.val = k → G.Reachable 0 v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst v
        exact SimpleGraph.Reachable.rfl
      · have hlt : (parent32 p v).val < k := by
          rw [← hv]
          exact hparent v h0
        have ha : G.Adj (parent32 p v) v :=
          ⟨fun h => (Nat.ne_of_lt (hparent v h0)) (congrArg Fin.val h), Or.inl rfl⟩
        exact (ih _ hlt _ rfl).trans ha.reachable
  apply (SimpleGraph.isTree_iff_connected_and_card (G := G)).2
  refine ⟨G.connected_iff_exists_forall_reachable.2 ⟨0, fun v => reach v.val v rfl⟩, ?_⟩
  have hs := G.sum_degrees_eq_twice_card_edges
  change (∑ v : Fin 32, G.degree v) = 62 at hdegree
  rw [hdegree] at hs
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Fintype.card_fin]
  omega

theorem mixedLeft_tree : (parentGraph mixedLeft).IsTree :=
  parent_descent_tree mixedLeft (by decide +kernel) (by decide +kernel)

theorem mixedRight_tree : (parentGraph mixedRight).IsTree :=
  parent_descent_tree mixedRight (by decide +kernel) (by decide +kernel)

/-- One graph has two degree-five neighbors of its degree-six vertex; in the
other, its unique degree-six vertex has only one. This forbids an isomorphism
of the ordinary unweighted graphs, regardless of the chosen roots. -/
theorem mixed_pair_nonisomorphic :
    ¬ Nonempty (parentGraph mixedLeft ≃g parentGraph mixedRight) := by
  rintro ⟨f⟩
  have h0 : (parentGraph mixedLeft).degree 0 = 6 := by decide +kernel
  have uniqueSix : ∀ v : Fin 32, (parentGraph mixedRight).degree v = 6 → v = 16 :=
    by decide +kernel
  have f0 : f 0 = 16 := uniqueSix _ ((f.degree_eq 0).trans h0)
  have uniqueFive : ∀ v : Fin 32,
      (parentGraph mixedRight).Adj 16 v → (parentGraph mixedRight).degree v = 5 → v = 0 :=
    by decide +kernel
  have forced (v : Fin 32) (ha : (parentGraph mixedLeft).Adj 0 v)
      (hd : (parentGraph mixedLeft).degree v = 5) : f v = 0 := by
    have ha' := f.toHom.map_adj ha
    change (parentGraph mixedRight).Adj (f 0) (f v) at ha'
    rw [f0] at ha'
    exact uniqueFive _ ha' ((f.degree_eq v).trans hd)
  have h1 := forced 1 (by decide +kernel) (by decide +kernel)
  have h16 := forced 16 (by decide +kernel) (by decide +kernel)
  have he : (1 : Fin 32) = 16 := f.injective (h1.trans h16.symm)
  exact (by decide : (1 : Fin 32) ≠ 16) he

#print axioms mixedLeft_tree
#print axioms mixedRight_tree
#print axioms mixed_pair_nonisomorphic

end SmallCutTwins
