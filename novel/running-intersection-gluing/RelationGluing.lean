/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Classical local/global consistency of acyclic database schemes:
Beeri, Fagin, Maier, Yannakakis (1983); see Maier, The Theory of Relational
Databases, chapter 13, and Atserias–Kolaitis (ICDT 2026), Theorem 6.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic

/-!
# Exact relational gluing along a running-intersection order

Local relations consist of actual tuples on their finite variable scopes.
A reverse insertion order with a parent containing all shared variables
suffices for exact global projection preservation under bidirectional
parent-edge consistency. No numeric, geometric, or integer realizability
conclusion follows without the corresponding relations.
-/

namespace RelationGluing

/-- A relation of actual local tuples on a finite set of variables. -/
structure LocalRelation (V A : Type*) where
  scope : Finset V
  rows : Set (↥scope → A)

variable {V A : Type*} [DecidableEq V]

/-- Restrict a total assignment to the relation's actual scope. -/
def restrict (r : LocalRelation V A) (g : V → A) : ↥r.scope → A :=
  fun x => g x.val

/-- Compatibility checks all and only the shared variables. -/
def Compatible (r s : LocalRelation V A) (u : ↥r.scope → A) (v : ↥s.scope → A) : Prop :=
  ∀ x (hx : x ∈ r.scope) (hy : x ∈ s.scope), u ⟨x,hx⟩ = v ⟨x,hy⟩

/-- Both local relations have the same allowed tuples on their overlap,
expressed as two extension properties rather than only nonempty intersection. -/
def EdgeConsistent (r s : LocalRelation V A) : Prop :=
  (∀ u ∈ r.rows, ∃ v ∈ s.rows, Compatible r s u v) ∧
  (∀ v ∈ s.rows, ∃ u ∈ r.rows, Compatible r s u v)

/-- Total assignments satisfying all the actual local relations. -/
def Solutions (L : List (LocalRelation V A)) : Set (V → A) :=
  {g | ∀ r ∈ L, restrict r g ∈ r.rows}

/-- The inserted relation shares variables with earlier relations only through
its chosen parent. The list is stored in reverse insertion order so that a
constructor adds one new relation at the head. Singleton and empty orders
are allowed. Edge consistency is part of this certificate. -/
inductive RunningJoin : List (LocalRelation V A) → Prop where
  | nil : RunningJoin []
  | singleton (r : LocalRelation V A) : RunningJoin [r]
  | insert {r p : LocalRelation V A} {L : List (LocalRelation V A)}
      (old : RunningJoin L) (parent : p ∈ L) (edge : EdgeConsistent r p)
      (running : ∀ x ∈ r.scope, (∃ s ∈ L, x ∈ s.scope) → x ∈ p.scope) :
      RunningJoin (r :: L)

/-- Patch a global assignment on one finite scope by one chosen actual tuple. -/
def patch (r : LocalRelation V A) (u : ↥r.scope → A) (g : V → A) : V → A :=
  fun x => if hx : x ∈ r.scope then u ⟨x,hx⟩ else g x

/-- Patching realizes the new tuple exactly. -/
theorem patch_restrict (r : LocalRelation V A) (u : ↥r.scope → A) (g : V → A) :
    restrict r (patch r u g) = u := by
  funext x
  simp [restrict,patch,x.property]

/-- The running-intersection parent preserves every earlier projection, not
just the parent's own tuple. This is the reusable gluing step. -/
theorem patch_preserves_old (r p : LocalRelation V A) (L : List (LocalRelation V A))
    (u : ↥r.scope → A) (g : V → A)
    (hcompat : Compatible r p u (restrict p g))
    (hrun : ∀ x ∈ r.scope, (∃ s ∈ L, x ∈ s.scope) → x ∈ p.scope) :
    ∀ s ∈ L, restrict s (patch r u g) = restrict s g := by
  intro s hs
  funext x
  change (if hx : x.val ∈ r.scope then u ⟨x.val,hx⟩ else g x.val) = g x.val
  split
  · rename_i hx
    exact hcompat x.val hx (hrun _ hx ⟨s,hs,x.property⟩)
  · rfl

private theorem patch_solution (r p : LocalRelation V A) (L : List (LocalRelation V A))
    (u : ↥r.scope → A) (g : V → A) (hu : u ∈ r.rows) (hg : g ∈ Solutions L)
    (hcompat : Compatible r p u (restrict p g))
    (hrun : ∀ x ∈ r.scope, (∃ s ∈ L, x ∈ s.scope) → x ∈ p.scope) :
    patch r u g ∈ Solutions (r::L) := by
  intro s hs
  rcases List.mem_cons.1 hs with he | hs
  · subst s
    rw [patch_restrict]; exact hu
  · rw [patch_preserves_old r p L u g hcompat hrun s hs]
    exact hg s hs

/-- Every allowed tuple of every local relation extends to a global
solution. This is stronger than merely producing one consistent subset
of witnesses. The finite scopes need not cover every variable. -/
theorem every_tuple_extends [Nonempty A] {L : List (LocalRelation V A)}
    (h : RunningJoin L) :
    ∀ s ∈ L, ∀ v ∈ s.rows, ∃ g ∈ Solutions L, restrict s g = v := by
  classical
  induction h with
  | nil => simp
  | singleton r =>
    intro s hs v hv
    have he : s=r := by simpa using hs
    subst s
    let g := patch r v (fun _ => Classical.choice ‹Nonempty A›)
    have hg : restrict r g = v := patch_restrict _ _ _
    refine ⟨g,?_,hg⟩
    intro s hs
    have he : s=r := by simpa using hs
    subst s
    rw [hg]; exact hv
  | @insert r p L old hp hedge hrun ih =>
    intro s hs v hv
    rcases List.mem_cons.1 hs with he | hs
    · subst s
      obtain ⟨w,hw,hc⟩ := hedge.1 v hv
      obtain ⟨g,hg,hgp⟩ := ih p hp w hw
      rw [← hgp] at hc
      exact ⟨patch r v g,patch_solution r p L v g hv hg hc hrun,patch_restrict _ _ _⟩
    · obtain ⟨g,hg,hgs⟩ := ih s hs v hv
      obtain ⟨u,hu,hc⟩ := hedge.2 (restrict p g) (hg p hp)
      refine ⟨patch r u g,patch_solution r p L u g hu hg hc hrun,?_⟩
      exact (patch_preserves_old r p L u g hc hrun s hs).trans hgs

/-- Exact losslessness: the natural join projects onto precisely each input
relation, including empty relations, not just a subset of the rows. -/
theorem projection_eq [Nonempty A] {L : List (LocalRelation V A)} (h : RunningJoin L)
    (r : LocalRelation V A) (hr : r ∈ L) :
    restrict r '' Solutions L = r.rows := by
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg r hr
  · intro hu
    obtain ⟨g,hg,he⟩ := every_tuple_extends h r hr u hu
    exact ⟨g,hg,he⟩

/-- On any nonempty certified join order, nonemptiness of every local relation
is necessary and sufficient for a global solution. -/
theorem global_nonempty_iff [Nonempty A] {L : List (LocalRelation V A)}
    (h : RunningJoin L) (hne : L ≠ []) :
    (Solutions L).Nonempty ↔ ∀ r ∈ L, r.rows.Nonempty := by
  constructor
  · rintro ⟨g,hg⟩ r hr
    exact ⟨restrict r g,hg r hr⟩
  · intro he
    obtain ⟨r,L',rfl⟩ := List.exists_cons_of_ne_nil hne
    have hr : r ∈ r::L' := List.mem_cons_self
    obtain ⟨u,hu⟩ := he r hr
    obtain ⟨g,hg,_⟩ := every_tuple_extends h r hr u hu
    exact ⟨g,hg⟩

/-- A relation admits every value on each individual coordinate. -/
def FullCoordinate (r : LocalRelation V A) : Prop :=
  ∀ x (hx : x ∈ r.scope) (a : A), ∃ u ∈ r.rows, u ⟨x,hx⟩ = a

omit [DecidableEq V] in
/-- Two relations having precisely one common coordinate are edge-consistent
when both relations admit every value at that coordinate. Pairwise
consistency alone therefore does not imply joint consistency. -/
theorem edge_of_single_shared (r s : LocalRelation V A)
    (x : V) (hr : x ∈ r.scope) (hs : x ∈ s.scope)
    (honly : ∀ y ∈ r.scope, y ∈ s.scope → y=x)
    (hR : FullCoordinate r) (hS : FullCoordinate s) :
    EdgeConsistent r s := by
  constructor
  · intro u hu
    obtain ⟨v,hv,h⟩ := hS x hs (u ⟨x,hr⟩)
    refine ⟨v,hv,?_⟩
    intro y hy hz
    have he := honly y hy hz
    subst y
    exact h.symm
  · intro v hv
    obtain ⟨u,hu,h⟩ := hR x hr (v ⟨x,hs⟩)
    refine ⟨u,hu,?_⟩
    intro y hy hz
    have he := honly y hy hz
    subst y
    exact h

/-- Binary equality or disequality on two actual local coordinates. -/
def binaryRel (i j : V) (same : Bool) : LocalRelation V Bool where
  scope := {i,j}
  rows := {u | u ⟨i,by simp⟩ = (if same then u ⟨j,by simp⟩ else !u ⟨j,by simp⟩)}

/-- Equality and disequality both project onto every Boolean value at either
of two distinct coordinates. -/
theorem binary_full (i j : V) (hne : i≠j) (same : Bool) :
    FullCoordinate (binaryRel i j same) := by
  intro x hx b
  change x ∈ ({i,j} : Finset V) at hx
  let u : ↥(binaryRel i j same).scope → Bool :=
    fun z => if z.val=x then b else if same then b else !b
  refine ⟨u,?_,?_⟩
  · change u ⟨i,by simp [binaryRel]⟩ =
      (if same then u ⟨j,by simp [binaryRel]⟩ else !u ⟨j,by simp [binaryRel]⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with he | he
    · subst x
      cases same <;> cases b <;> simp [u] <;> exact hne.symm
    · subst x
      cases same <;> cases b <;> simp [u] <;> exact hne
  · simp [u]

private def r01 : LocalRelation (Fin 3) Bool := binaryRel 0 1 true
private def r12 : LocalRelation (Fin 3) Bool := binaryRel 1 2 true
private def r20 : LocalRelation (Fin 3) Bool := binaryRel 2 0 false

/-- Actual cycle control: equality at 01 and 12 and disequality at 20
are pairwise edge-consistent, including all individual coordinate values. -/
theorem triangle_pairwise_consistent :
    EdgeConsistent r01 r12 ∧ EdgeConsistent r12 r20 ∧ EdgeConsistent r20 r01 := by
  refine ⟨edge_of_single_shared r01 r12 1 (by decide) (by decide) ?_
      (binary_full 0 1 (by decide) true) (binary_full 1 2 (by decide) true),
    edge_of_single_shared r12 r20 2 (by decide) (by decide) ?_
      (binary_full 1 2 (by decide) true) (binary_full 2 0 (by decide) false),
    edge_of_single_shared r20 r01 0 (by decide) (by decide) ?_
      (binary_full 2 0 (by decide) false) (binary_full 0 1 (by decide) true)⟩
  all_goals
    intro y hy hz
    fin_cases y <;> simp [r01,r12,r20,binaryRel] at hy hz ⊢

/-- Nevertheless the cycle has no global witness. -/
theorem triangle_no_global : Solutions [r01,r12,r20] = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro g hg
  have h01 := hg r01 (by simp)
  have h12 := hg r12 (by simp)
  have h20 := hg r20 (by simp)
  change g 0 = g 1 at h01
  change g 1 = g 2 at h12
  change g 2 = !g 0 at h20
  have he := h01.trans (h12.trans h20)
  cases h : g 0 <;> simp [h] at he


/-- Removing the closing disequality edge gives a genuine running-intersection
path. Both equality input relations are exact projections of the joint solution. -/
theorem equality_path_exact_projections :
    restrict r01 '' Solutions [r12,r01] = r01.rows ∧
      restrict r12 '' Solutions [r12,r01] = r12.rows := by
  have hedge : EdgeConsistent r12 r01 := by
    apply edge_of_single_shared r12 r01 1 (by decide) (by decide) _
      (binary_full 1 2 (by decide) true) (binary_full 0 1 (by decide) true)
    intro y hy hz
    fin_cases y <;> simp [r01,r12,binaryRel] at hy hz ⊢
  have hj : RunningJoin [r12,r01] := by
    apply RunningJoin.insert (p := r01) (RunningJoin.singleton r01) (by simp) hedge
    intro x _ hx
    obtain ⟨s,hs,hx⟩ := hx
    have he : s=r01 := by simpa using hs
    subst s
    exact hx
  exact ⟨projection_eq hj r01 (by simp),projection_eq hj r12 (by simp)⟩

end RelationGluing

#print axioms RelationGluing.patch_restrict
#print axioms RelationGluing.patch_preserves_old
#print axioms RelationGluing.every_tuple_extends
#print axioms RelationGluing.projection_eq
#print axioms RelationGluing.global_nonempty_iff
#print axioms RelationGluing.edge_of_single_shared
#print axioms RelationGluing.binary_full
#print axioms RelationGluing.triangle_pairwise_consistent
#print axioms RelationGluing.triangle_no_global
#print axioms RelationGluing.equality_path_exact_projections
