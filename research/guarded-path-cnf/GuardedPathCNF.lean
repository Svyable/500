/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Std.Sat.CNF

/-!
# Guarded path rank certificates

A finite graph has directed edges enabled by signed Boolean literals. Threshold rank
clauses project exactly onto assignments for which there is no walk of a specified
length. States may be ordered pairs and guards may be ordered triple signs; the
encoding therefore also covers the adjacent-triple cup/cap rank mechanism.

Inspired by the rank clauses used in Grenfell et al., *Every 63 points contain a
convex heptagon*, Hexagon 2612.08083 (2026). This independent proof neither
certifies the paper's geometric clauses nor asserts its numerical result.
-/

namespace GuardedPathCNF

open Std.Sat

structure Edge (V A : Type) where
  src : V
  dst : V
  guard : A
  sign : Bool
  deriving DecidableEq

/-- A path with exactly k transitions ending at a specified state. -/
def Reach {V A : Type} (vertices : List V) (edges : List (Edge V A)) (a : A → Bool) :
    Nat → V → Prop
  | 0, v => v ∈ vertices
  | k + 1, v => ∃ e ∈ edges, e.dst = v ∧ a e.guard = e.sign ∧ Reach vertices edges a k e.src

abbrev Atom (V A : Type) := Sum A (V × Nat)

def assignment {V A : Type} (a : A → Bool) (r : V → Nat → Bool) : Atom V A → Bool
  | .inl x => a x
  | .inr (v, k) => r v k

def startClause {V A : Type} (v : V) : CNF.Clause (Atom V A) :=
  CNF.Clause.empty.add (.inr (v, 0)) true

def stopClause {V A : Type} (K : Nat) (v : V) : CNF.Clause (Atom V A) :=
  CNF.Clause.empty.add (.inr (v, K)) false

def stepClause {V A : Type} (e : Edge V A) (k : Nat) : CNF.Clause (Atom V A) :=
  ((CNF.Clause.empty.add (.inr (e.dst, k + 1)) true).add (.inr (e.src, k)) false).add
    (.inl e.guard) (!e.sign)

@[simp] theorem start_sat {V A : Type} (a : A → Bool) (r : V → Nat → Bool) (v : V) :
    (startClause (A := A) v).Sat (assignment a r) ↔ r v 0 = true := by
  simp [startClause, assignment]

@[simp] theorem stop_sat {V A : Type} (a : A → Bool) (r : V → Nat → Bool) (K : Nat) (v : V) :
    (stopClause (A := A) K v).Sat (assignment a r) ↔ r v K = false := by
  simp [stopClause, assignment]

theorem step_sat {V A : Type} (a : A → Bool) (r : V → Nat → Bool) (e : Edge V A) (k : Nat) :
    (stepClause e k).Sat (assignment a r) ↔
      (a e.guard = e.sign → r e.src k = true → r e.dst (k + 1) = true) := by
  cases ha : a e.guard <;> cases hs : e.sign <;> cases hr : r e.src k <;>
    cases ht : r e.dst (k + 1) <;> simp [stepClause, assignment, ha, hs, hr, ht]

def clauses {V A : Type} (vertices : List V) (edges : List (Edge V A)) (K : Nat) :
    List (CNF.Clause (Atom V A)) :=
  vertices.map startClause ++ vertices.map (stopClause K) ++
    (List.range K).flatMap fun k => edges.map fun e => stepClause e k

def formula {V A : Type} (vertices : List V) (edges : List (Edge V A)) (K : Nat) :
    CNF (Atom V A) := ⟨(clauses vertices edges K).toArray⟩

theorem sat_iff {V A : Type} (vertices : List V) (edges : List (Edge V A)) (K : Nat)
    (a : A → Bool) (r : V → Nat → Bool) :
    (formula vertices edges K).Sat (assignment a r) ↔
      (∀ v ∈ vertices, r v 0 = true) ∧ (∀ v ∈ vertices, r v K = false) ∧
      (∀ k < K, ∀ e ∈ edges, a e.guard = e.sign → r e.src k = true → r e.dst (k + 1) = true) := by
  rw [CNF.sat_iff_all_mem_sat]
  simp only [CNF.Internal.mem_iff, formula, List.mem_toArray, clauses, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      exact (start_sat a r v).mp (h _ (Or.inl (Or.inl ⟨v, hv, rfl⟩)))
    · intro v hv
      exact (stop_sat a r K v).mp (h _ (Or.inl (Or.inr ⟨v, hv, rfl⟩)))
    · intro k hk e he
      exact (step_sat a r e k).mp (h _ (Or.inr ⟨k, hk, e, he, rfl⟩))
  · rintro ⟨h0, hK, hs⟩ c hc
    rcases hc with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨k, hk, e, he, rfl⟩
    · exact (start_sat a r v).mpr (h0 v hv)
    · exact (stop_sat a r K v).mpr (hK v hv)
    · exact (step_sat a r e k).mpr (hs k hk e he)

theorem reach_paid {V A : Type} {vertices : List V} {edges : List (Edge V A)} {K : Nat}
    {a : A → Bool} {r : V → Nat → Bool}
    (h : (formula vertices edges K).Sat (assignment a r)) :
    ∀ k ≤ K, ∀ v, Reach vertices edges a k v → r v k = true := by
  obtain ⟨h0, _, hs⟩ := (sat_iff vertices edges K a r).mp h
  intro k
  induction k with
  | zero =>
    intro _ v hv
    exact h0 v hv
  | succ k ih =>
    intro hk v hv
    obtain ⟨e, he, rfl, hg, hprev⟩ := hv
    exact hs k (Nat.lt_of_succ_le hk) e he hg (ih (Nat.le_of_succ_le hk) e.src hprev)

theorem reach_mem {V A : Type} {vertices : List V} {edges : List (Edge V A)}
    {a : A → Bool} (closed : ∀ e ∈ edges, e.dst ∈ vertices) :
    ∀ k v, Reach vertices edges a k v → v ∈ vertices := by
  intro k v h
  cases k with
  | zero => exact h
  | succ k =>
    obtain ⟨e, he, rfl, _, _⟩ := h
    exact closed e he

/-- Exact projection: the auxiliary rank variables add neither false positives nor
false negatives for bounded walks. The endpoint membership hypothesis is explicit. -/
theorem rank_projection {V A : Type} (vertices : List V) (edges : List (Edge V A)) (K : Nat)
    (a : A → Bool) (closed : ∀ e ∈ edges, e.dst ∈ vertices) :
    (∃ r : V → Nat → Bool, (formula vertices edges K).Sat (assignment a r)) ↔
      ∀ v, ¬ Reach vertices edges a K v := by
  constructor
  · rintro ⟨r, hr⟩ v h
    have hmem := reach_mem closed K v h
    have htrue := reach_paid hr K (Nat.le_refl _) v h
    have hfalse := ((sat_iff vertices edges K a r).mp hr).2.1 v hmem
    rw [hfalse] at htrue
    contradiction
  · intro h
    classical
    let r : V → Nat → Bool := fun v k => decide (Reach vertices edges a k v)
    refine ⟨r, (sat_iff vertices edges K a r).mpr ⟨?_, ?_, ?_⟩⟩
    · intro v hv
      exact decide_eq_true hv
    · intro v _
      exact decide_eq_false (h v)
    · intro k _ e he hg hr
      have hprev : Reach vertices edges a k e.src := of_decide_eq_true hr
      exact decide_eq_true ⟨e, he, rfl, hg, hprev⟩

/-- Native UNSAT certificates now transfer to the semantic guarded graph. Any
additional CNF can constrain literals and ranks, provided its semantic extension
has been proved. This endpoint does not assert that a solver output is valid. -/
theorem unsat_forces_walk {V A : Type} (vertices : List V) (edges : List (Edge V A)) (K : Nat)
    (a : A → Bool) (closed : ∀ e ∈ edges, e.dst ∈ vertices)
    (h : (formula vertices edges K).Unsat) :
    ∃ v, Reach vertices edges a K v := by
  classical
  by_cases hx : ∃ v, Reach vertices edges a K v
  · exact hx
  have hn (v : V) : ¬ Reach vertices edges a K v := fun hv => hx ⟨v, hv⟩
  exfalso
  obtain ⟨r, hr⟩ := (rank_projection vertices edges K a closed).mpr hn
  exact (CNF.unsat_iff_not_sat.mp h (assignment a r)) hr

/-- The generic native certificate bridge with application clauses: a semantic
extension to every additional clause is the remaining application obligation. -/
theorem unsat_with_constraints_forces_walk {V A : Type}
    (vertices : List V) (edges : List (Edge V A)) (K : Nat) (a : A → Bool)
    (closed : ∀ e ∈ edges, e.dst ∈ vertices) (extra : CNF (Atom V A))
    (hextra : ∀ r : V → Nat → Bool, (formula vertices edges K).Sat (assignment a r) →
      extra.Sat (assignment a r))
    (h : (formula vertices edges K ++ extra).Unsat) : ∃ v, Reach vertices edges a K v := by
  classical
  by_cases hx : ∃ v, Reach vertices edges a K v
  · exact hx
  have hn (v : V) : ¬ Reach vertices edges a K v := fun hv => hx ⟨v, hv⟩
  exfalso
  obtain ⟨r, hr⟩ := (rank_projection vertices edges K a closed).mpr hn
  exact (CNF.unsat_iff_not_sat.mp h (assignment a r)) (CNF.sat_append.mpr ⟨hr, hextra r hr⟩)


section Controls

def controlEdges : List (Edge Nat Nat) := [⟨0, 1, 0, true⟩, ⟨1, 2, 1, false⟩]

def controlAssignment (i : Nat) : Bool := i == 0

theorem control_walk : Reach [0, 1, 2] controlEdges controlAssignment 2 2 := by
  refine ⟨⟨1, 2, 1, false⟩, by simp [controlEdges], rfl, rfl, ?_⟩
  exact ⟨⟨0, 1, 0, true⟩, by simp [controlEdges], rfl, rfl, by simp [Reach]⟩

theorem control_closed : ∀ e ∈ controlEdges, e.dst ∈ [0, 1, 2] := by
  intro e he
  simp [controlEdges] at he
  rcases he with rfl | rfl <;> simp

theorem control_no_rank :
    ¬ ∃ r : Nat → Nat → Bool, (formula [0, 1, 2] controlEdges 2).Sat (assignment controlAssignment r) :=
  fun h => (rank_projection [0, 1, 2] controlEdges 2 controlAssignment control_closed).mp h 2 control_walk

/-- Removing transitions makes the rank test accept the forbidden path. -/
theorem control_drop_steps :
    (CNF.mk (([0, 1, 2].map (startClause (A := Nat)) ++
      [0, 1, 2].map (stopClause (A := Nat) 2)).toArray)).Sat
      (assignment controlAssignment (fun _ k => k == 0)) := by
  rw [CNF.sat_iff_all_mem_sat]
  intro c hc
  simp only [CNF.Internal.mem_iff, List.mem_toArray, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
  · exact (start_sat controlAssignment (fun _ k => k == 0) v).mpr rfl
  · exact (stop_sat controlAssignment (fun _ k => k == 0) 2 v).mpr rfl

/-- An unlisted target executes a walk but is not constrained by the stop clauses. -/
theorem control_drop_closure :
    Reach [0] ([⟨0, 1, 0, true⟩] : List (Edge Nat Nat)) (fun _ => true) 1 1 ∧
    (formula [0] ([⟨0, 1, 0, true⟩] : List (Edge Nat Nat)) 1).Sat
      (assignment (fun _ => true) (fun v k => v == 1 || k == 0)) := by
  constructor
  · exact ⟨⟨0, 1, 0, true⟩, by simp, rfl, rfl, by simp [Reach]⟩
  · apply (sat_iff _ _ _ _ _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp at hv
      subst v
      rfl
    · intro v hv
      simp at hv
      subst v
      rfl
    · intro k _ e he _ _
      simp at he
      subst e
      rfl

end Controls

end GuardedPathCNF

#print axioms GuardedPathCNF.sat_iff
#print axioms GuardedPathCNF.reach_paid
#print axioms GuardedPathCNF.rank_projection
#print axioms GuardedPathCNF.unsat_forces_walk
#print axioms GuardedPathCNF.unsat_with_constraints_forces_walk

#print axioms GuardedPathCNF.control_no_rank
#print axioms GuardedPathCNF.control_drop_steps
#print axioms GuardedPathCNF.control_drop_closure
