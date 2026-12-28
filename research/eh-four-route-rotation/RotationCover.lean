import Mathlib

/-!
# Four routes and the two-hub rotating tree

An independent finite-configuration proof inspired by Dai, Ma, Wang and Zhao,
Counterexamples to the Erdős–Hajnal conjecture (Dec 27, 2026),
https://hexagonmath.org/2612.09547v1. No donor Lean source is copied.

The reusable heart is a four-route maneuver with two stationary tokens. A path
which is clear of the other tokens lifts to the ordered configuration space.
Two hubs with two arms each supply the required four routes for any finite
spine length. The result is an actual rotation witness; its consequence for
the Erdős–Hajnal property is conditional on the donor's independent theorem.
-/

namespace RotationCover

open Relation

variable {V : Type*}

/-- Two marked positions neither collide nor share an edge. -/
def Separated (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y

theorem separated_swap {G : SimpleGraph V} {x y : V}
    (h : Separated G x y) : Separated G y x :=
  ⟨h.1.symm, fun e => h.2 ((G.adj_comm _ _).mp e)⟩

/-- Ordered three-token configurations with hard-core separation. -/
def Legal (G : SimpleGraph V) (t : Fin 3 → V) : Prop :=
  Function.Injective t ∧ ∀ i j, i≠j → ¬ G.Adj (t i) (t j)

/-- A single labelled token slide. -/
def Move (G : SimpleGraph V) (t u : Fin 3 → V) : Prop :=
  Legal G u ∧ ∃ i, G.Adj (t i) (u i) ∧ ∀ j, j≠i → u j=t j

/-- Existence of a nontrivial cyclic permutation of three labels. -/
def Rotates (G : SimpleGraph V) : Prop :=
  ∃ t : Fin 3 → V, Legal G t ∧ ReflTransGen (Move G) t (fun i => t (i+1))

/-- A third moving vertex has clearance from both stationary vertices. -/
def Clear (G : SimpleGraph V) (x y z : V) : Prop :=
  Separated G z x ∧ Separated G z y

/-- The graph traversal is guarded at both ends by stationary tokens. -/
def GuardedStep (G : SimpleGraph V) (x y u v : V) : Prop :=
  G.Adj u v ∧ Clear G x y u ∧ Clear G x y v

abbrev Route (G : SimpleGraph V) (x y : V) :=
  ReflTransGen (GuardedStep G x y)

/-- A three-point independent set can be placed in the ordered carrier. -/
theorem legal_three {G : SimpleGraph V} {x y z : V}
    (hxy : Separated G x y) (hxz : Separated G x z) (hyz : Separated G y z) :
    Legal G ![x,y,z] := by
  have hyx := separated_swap hxy
  have hzx := separated_swap hxz
  have hzy := separated_swap hyz
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Separated]
  · intro i j hn
    fin_cases i <;> fin_cases j <;> simp_all [Separated]

/-- Reversing a clear route is still clear. -/
theorem route_reverse {G : SimpleGraph V} {x y u v : V} (r : Route G x y u v) :
    Route G x y v u := by
  induction r with
  | refl => exact .refl
  | tail _ hs ih =>
    exact (ReflTransGen.single ⟨(G.adj_comm _ _).mp hs.1,hs.2.2,hs.2.1⟩).trans ih

/-- Move just the first token along a guarded path. -/
theorem route_first {G : SimpleGraph V} {y z u v : V}
    (hyz : Separated G y z) (r : Route G y z u v) :
    ReflTransGen (Move G) ![u,y,z] ![v,y,z] := by
  induction r with
  | refl => exact .refl
  | tail _ hs ih =>
    apply ih.tail
    refine ⟨legal_three hs.2.2.1 hs.2.2.2 hyz,0,?_,?_⟩
    · simpa using hs.1
    · intro j hj
      fin_cases j <;> simp_all

/-- Move just the second token along a guarded path. -/
theorem route_second {G : SimpleGraph V} {x z u v : V}
    (hxz : Separated G x z) (r : Route G x z u v) :
    ReflTransGen (Move G) ![x,u,z] ![x,v,z] := by
  induction r with
  | refl => exact .refl
  | tail _ hs ih =>
    apply ih.tail
    refine ⟨legal_three (separated_swap hs.2.2.1) hxz hs.2.2.2,1,?_,?_⟩
    · simpa using hs.1
    · intro j hj
      fin_cases j <;> simp_all

/-- Move just the third token along a guarded path. -/
theorem route_third {G : SimpleGraph V} {x y u v : V}
    (hxy : Separated G x y) (r : Route G x y u v) :
    ReflTransGen (Move G) ![x,y,u] ![x,y,v] := by
  induction r with
  | refl => exact .refl
  | tail _ hs ih =>
    apply ih.tail
    refine ⟨legal_three hxy (separated_swap hs.2.2.1)
      (separated_swap hs.2.2.2),2,?_,?_⟩
    · simpa using hs.1
    · intro j hj
      fin_cases j <;> simp_all

/-- The four-route book certificate: the vacant position d is a buffer.
c→d, b→c, a→b, d→a rotates the three labelled tokens. -/
theorem four_route_cycle {G : SimpleGraph V} {a b c d : V}
    (hab : Separated G a b) (hac : Separated G a c)
    (hbc : Separated G b c) (had : Separated G a d)
    (hcd : Separated G c d)
    (r₁ : Route G a b c d) (r₂ : Route G a d b c)
    (r₃ : Route G c d a b) (r₄ : Route G b c d a) :
    Rotates G := by
  refine ⟨![a,b,c], legal_three hab hac hbc, ?_⟩
  have he : (fun i : Fin 3 => (![a,b,c] : Fin 3 → V) (i+1)) = ![b,c,a] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact (route_third hab r₁).trans
    ((route_second had r₂).trans ((route_first hcd r₃).trans (route_third hbc r₄)))

namespace TwoHub
/-- A finite spine and two vertices for each of four arms. False marks
the middle vertex, true the outer leaf. -/
abbrev Node (L : ℕ) := Sum (Fin (L+1)) (Fin 4 × Bool)

def core {L : ℕ} (i : Fin (L+1)) : Node L := .inl i
def middle {L : ℕ} (i : Fin 4) : Node L := .inr (i,false)
def leaf {L : ℕ} (i : Fin 4) : Node L := .inr (i,true)

def hubIndex (L : ℕ) (i : Fin 4) : Fin (L+1) :=
  ⟨if i.val<2 then 0 else L, by split_ifs <;> omega⟩

/-- Spine edges, its four attachments, and each arm's final edge. -/
def adjacency (L : ℕ) : Node L → Node L → Prop
  | .inl i, .inl j => i.val+1=j.val ∨ j.val+1=i.val
  | .inl i, .inr j => i=hubIndex L j.1 ∧ j.2=false
  | .inr i, .inl j => j=hubIndex L i.1 ∧ i.2=false
  | .inr i, .inr j => i.1=j.1 ∧ i.2≠j.2

def graph (L : ℕ) : SimpleGraph (Node L) where
  Adj := adjacency L
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only [adjacency] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by
    intro x
    cases x <;> simp [adjacency]⟩

theorem leaf_pair {L : ℕ} {i j : Fin 4} (hne : i≠j) :
    Separated (graph L) (leaf i) (leaf j) := by
  constructor
  · simpa [leaf] using hne
  · simp [graph,adjacency,leaf]

theorem core_clear_leaf {L : ℕ} (i : Fin (L+1)) (j : Fin 4) :
    Separated (graph L) (core i) (leaf j) := by
  constructor <;> simp [core,leaf,graph,adjacency]

theorem middle_clear_leaf {L : ℕ} {i j : Fin 4} (hne : i≠j) :
    Separated (graph L) (middle i) (leaf j) := by
  constructor <;> simp [middle,leaf,graph,adjacency,hne]

theorem arm_to_spine {L : ℕ} {i x y : Fin 4} (hix : i≠x) (hiy : i≠y) :
    Route (graph L) (leaf x) (leaf y) (leaf i) (core (hubIndex L i)) := by
  have r₁ : GuardedStep (graph L) (leaf x) (leaf y) (leaf i) (middle i) :=
    ⟨by simp [graph,adjacency,leaf,middle],
      ⟨leaf_pair hix,leaf_pair hiy⟩,
      ⟨middle_clear_leaf hix,middle_clear_leaf hiy⟩⟩
  have r₂ : GuardedStep (graph L) (leaf x) (leaf y) (middle i) (core (hubIndex L i)) :=
    ⟨by simp [graph,adjacency,core,middle],
      ⟨middle_clear_leaf hix,middle_clear_leaf hiy⟩,
      ⟨core_clear_leaf _ _,core_clear_leaf _ _⟩⟩
  exact (ReflTransGen.single r₁).tail r₂

/-- Every spine vertex is reached from its left end by a route clear of
any two stationary outer leaves. -/
theorem spine_route (L : ℕ) (x y : Fin 4) (k : ℕ) (hk : k≤L) :
    Route (graph L) (leaf x) (leaf y) (core (⟨0,by omega⟩ : Fin (L+1)))
      (core (⟨k,by omega⟩ : Fin (L+1))) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have hprev : k≤L := by omega
    apply (ih hprev).tail
    refine ⟨?_,⟨core_clear_leaf _ _,core_clear_leaf _ _⟩,
      ⟨core_clear_leaf _ _,core_clear_leaf _ _⟩⟩
    change k+1=k+1 ∨ k+1+1=k
    exact Or.inl rfl

theorem spine_between {L : ℕ} (x y i j : Fin 4) :
    Route (graph L) (leaf x) (leaf y) (core (hubIndex L i)) (core (hubIndex L j)) := by
  have r₁ := spine_route L x y (hubIndex L i).val (by
    have := (hubIndex L i).isLt
    omega)
  have r₂ := spine_route L x y (hubIndex L j).val (by
    have := (hubIndex L j).isLt
    omega)
  exact (route_reverse r₁).trans r₂

theorem leaf_route {L : ℕ} {i j x y : Fin 4}
    (hix : i≠x) (hiy : i≠y) (hjx : j≠x) (hjy : j≠y) :
    Route (graph L) (leaf x) (leaf y) (leaf i) (leaf j) :=
  (arm_to_spine hix hiy).trans
    ((spine_between x y i j).trans (route_reverse (arm_to_spine hjx hjy)))

/-- All finite spine lengths admit a rotation. For positive length the
two hubs are distinct and the displayed graph is subcubic. -/
theorem rotates_family (L : ℕ) : Rotates (graph L) := by
  exact four_route_cycle
    (a := leaf (L := L) 0) (b := leaf 1) (c := leaf 2) (d := leaf 3)
    (leaf_pair (by decide)) (leaf_pair (by decide)) (leaf_pair (by decide))
    (leaf_pair (by decide)) (leaf_pair (by decide))
    (leaf_route (by decide) (by decide) (by decide) (by decide))
    (leaf_route (by decide) (by decide) (by decide) (by decide))
    (leaf_route (by decide) (by decide) (by decide) (by decide))
    (leaf_route (by decide) (by decide) (by decide) (by decide))

theorem vertex_count (L : ℕ) : Fintype.card (Node L) = L+9 := by
  simp [Node,Nat.add_assoc]

end TwoHub
end RotationCover

#print axioms RotationCover.separated_swap
#print axioms RotationCover.legal_three
#print axioms RotationCover.route_reverse
#print axioms RotationCover.route_first
#print axioms RotationCover.route_second
#print axioms RotationCover.route_third
#print axioms RotationCover.four_route_cycle
#print axioms RotationCover.TwoHub.leaf_pair
#print axioms RotationCover.TwoHub.core_clear_leaf
#print axioms RotationCover.TwoHub.middle_clear_leaf
#print axioms RotationCover.TwoHub.arm_to_spine
#print axioms RotationCover.TwoHub.spine_route
#print axioms RotationCover.TwoHub.spine_between
#print axioms RotationCover.TwoHub.leaf_route
#print axioms RotationCover.TwoHub.rotates_family
#print axioms RotationCover.TwoHub.vertex_count
