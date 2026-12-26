/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Authors: Sven Hardy Benson
-/
import Std

/-!
# Incremental evaluation of ordered dependency graphs

A deterministic local rule receives values only at its explicit predecessors.
Every finite prefix of the natural-number order is a finite topological graph.
Evaluation and recomputation recurse only to strictly earlier predecessors.
An input edit is represented by a change to its local rule; unchanged rules
must agree on every assignment of their dependency values.

Forward reachability identifies the structurally affected nodes. The reverse
cone of requested roots is an independent restriction. The theorem is about
deterministic local computations, not truth or completeness of human proof audits.
Classical background: incremental and self-adjusting computation.
-/

namespace IncrementalDependency

/-- Nodes are numbered in topological order; every finite initial segment is
closed under dependencies. -/
structure Graph where
  deps : Nat → List Nat
  earlier : ∀ {i j}, j ∈ deps i → j < i

/-- The input slots of a rule at a node are exactly its declared predecessors. -/
abbrev Rules (g : Graph) (α : Type) :=
  (i : Nat) → ({j : Nat // j ∈ g.deps i} → α) → α

/-- Full recursively defined evaluation of the dependency graph. -/
def eval {g : Graph} {α : Type} (rule : Rules g α) (i : Nat) : α :=
  rule i (fun j => eval rule j.val)
termination_by i
decreasing_by exact g.earlier j.property

/-- Forward reachability from a finite set of changed local rules. -/
inductive Reach (g : Graph) (changes : List Nat) : Nat → Prop
  | seed {i} : i ∈ changes → Reach g changes i
  | edge {i j} : Reach g changes j → j ∈ g.deps i → Reach g changes i

/-- Executable forward cone membership, defined using only earlier dependencies. -/
def affected (g : Graph) (changes : List Nat) (i : Nat) : Bool :=
  if i ∈ changes then true
  else (g.deps i).attach.any (fun j => affected g changes j.val)
termination_by i
decreasing_by exact g.earlier j.property

theorem affected_of_reach {g : Graph} {changes : List Nat} {i : Nat}
    (h : Reach g changes i) : affected g changes i = true := by
  induction h with
  | seed hm =>
    rw [affected]
    simp [hm]
  | @edge i j _ hd ih =>
    rw [affected]
    split
    · rfl
    · exact List.any_eq_true.mpr ⟨⟨j, hd⟩, by simp, ih⟩

theorem reach_of_affected (g : Graph) (changes : List Nat) (i : Nat)
    (h : affected g changes i = true) : Reach g changes i := by
  rw [affected] at h
  split at h
  · exact Reach.seed ‹i ∈ changes›
  · obtain ⟨j, _, h'⟩ := List.any_eq_true.mp h
    exact Reach.edge (reach_of_affected g changes j.val h') j.property
termination_by i
decreasing_by exact g.earlier j.property

/-- Computed cone membership is exactly graph reachability. -/
theorem affected_iff_reach (g : Graph) (changes : List Nat) (i : Nat) :
    affected g changes i = true ↔ Reach g changes i :=
  ⟨reach_of_affected g changes i, affected_of_reach⟩

/-- A new rule may differ arbitrarily at changed nodes. At every other node
it is the same deterministic mapping on dependency values. -/
def AgreeOutside {g : Graph} {α : Type} (old new : Rules g α)
    (changes : List Nat) : Prop :=
  ∀ i, i ∉ changes → ∀ x, new i x = old i x

/-- Reusing cached values outside a selected cone, and recomputing only within it. -/
def refresh {g : Graph} {α : Type} (rule : Rules g α) (cache : Nat → α)
    (selected : Nat → Bool) (i : Nat) : α :=
  if selected i then rule i (fun j => refresh rule cache selected j.val)
  else cache i
termination_by i
decreasing_by exact g.earlier j.property

/-- Outside forward reach, even a full recomputation leaves the value unchanged. -/
theorem eval_unchanged {g : Graph} {α : Type} (old new : Rules g α)
    (changes : List Nat) (ha : AgreeOutside old new changes)
    (i : Nat) (hi : ¬ Reach g changes i) :
    eval new i = eval old i := by
  calc
    eval new i = new i (fun j => eval new j.val) := by rw [eval]
    _ = old i (fun j => eval new j.val) := ha i (fun h => hi (.seed h)) _
    _ = old i (fun j => eval old j.val) := by
      congr 1
      funext j
      exact eval_unchanged old new changes ha j.val (fun h => hi (.edge h j.property))
    _ = eval old i := by rw [eval]
termination_by i
decreasing_by exact g.earlier j.property

/-- Refreshing just the computed forward cone is exactly full recomputation,
when the cache is the original evaluation. -/
theorem refresh_exact {g : Graph} {α : Type} (old new : Rules g α)
    (changes : List Nat) (ha : AgreeOutside old new changes) (i : Nat) :
    refresh new (eval old) (affected g changes) i = eval new i := by
  rw [refresh]
  split
  · calc
      _ = new i (fun j => eval new j.val) := by
        congr 1
        funext j
        exact refresh_exact old new changes ha j.val
      _ = _ := by rw [eval]
  · symm
    apply eval_unchanged old new changes ha i
    intro h
    exact ‹¬affected g changes i = true› (affected_of_reach h)
termination_by i
decreasing_by exact g.earlier j.property

/-- Reachability can be composed by replacing each seed with an existing path. -/
theorem reach_substitute {g : Graph} {a b : List Nat}
    (hs : ∀ i ∈ b, Reach g a i) {i : Nat} (h : Reach g b i) : Reach g a i := by
  induction h with
  | seed hm => exact hs _ hm
  | edge _ hd ih => exact Reach.edge ih hd

/-- The backward cone: a node is needed if some requested root is reachable from it. -/
def needed (g : Graph) (roots : List Nat) (i : Nat) : Bool :=
  roots.any (fun r => affected g [i] r)

theorem needed_predecessor {g : Graph} {roots : List Nat} {i j : Nat}
    (hn : needed g roots i = true) (hd : j ∈ g.deps i) :
    needed g roots j = true := by
  obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hn
  have hji : Reach g [j] i := Reach.edge (.seed (by simp)) hd
  have hir : Reach g [i] r := reach_of_affected g [i] r hp
  have hjr : Reach g [j] r := reach_substitute (fun s hs => by
    have : s = i := by simpa using hs
    subst s
    exact hji) hir
  exact List.any_eq_true.mpr ⟨r, hr, affected_of_reach hjr⟩

/-- Each requested root is in its own backward cone (zero-length paths count). -/
theorem needed_root {g : Graph} {roots : List Nat} {i : Nat} (hi : i ∈ roots) :
    needed g roots i = true :=
  List.any_eq_true.mpr ⟨i, hi, affected_of_reach (.seed (by simp))⟩

/-- Intersecting the forward cone with the backward cone still suffices at every
needed node; no other local rule is recomputed. -/
theorem refresh_both_cones {g : Graph} {α : Type} (old new : Rules g α)
    (changes roots : List Nat) (ha : AgreeOutside old new changes)
    (i : Nat) (hn : needed g roots i = true) :
    refresh new (eval old) (fun j => affected g changes j && needed g roots j) i =
      eval new i := by
  rw [refresh]
  simp only [hn, Bool.and_true]
  split
  · calc
      _ = new i (fun j => eval new j.val) := by
        congr 1
        funext j
        exact refresh_both_cones old new changes roots ha j.val
          (needed_predecessor hn j.property)
      _ = _ := by rw [eval]
  · symm
    apply eval_unchanged old new changes ha i
    intro h
    exact ‹¬affected g changes i = true› (affected_of_reach h)
termination_by i
decreasing_by exact g.earlier j.property

/-- A root-only refresh may ignore every node outside the intersection
of the forward and backward dependency cones. -/
theorem refresh_requested_root {g : Graph} {α : Type} (old new : Rules g α)
    (changes roots : List Nat) (ha : AgreeOutside old new changes)
    (i : Nat) (hi : i ∈ roots) :
    refresh new (eval old) (fun j => affected g changes j && needed g roots j) i =
      eval new i :=
  refresh_both_cones old new changes roots ha i (needed_root hi)

/-!
## Structural necessity (not a claim that every real edit changes every reachable node).
The Boolean OR rule transports the changed input to every reachable output.
-/

/-- A distinguished input is a Boolean constant; all other nodes OR their explicit inputs. -/
def pathRule (g : Graph) (s : Nat) (b : Bool) : Rules g Bool :=
  fun i read => if i = s then b else (g.deps i).attach.any read

theorem pathRule_agree (g : Graph) (s : Nat) :
    AgreeOutside (pathRule g s false) (pathRule g s true) [s] := by
  intro i hi x
  have h : i ≠ s := by simpa using hi
  simp [pathRule, h]

theorem path_old_false (g : Graph) (s i : Nat) :
    eval (pathRule g s false) i = false := by
  rw [eval]
  unfold pathRule
  split
  · rfl
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
    change eval (pathRule g s false) j.val = true at hj
    rw [path_old_false g s j.val] at hj
    contradiction
termination_by i
decreasing_by exact g.earlier j.property

theorem path_new_affected (g : Graph) (s i : Nat) :
    eval (pathRule g s true) i = affected g [s] i := by
  rw [eval, affected]
  unfold pathRule
  by_cases h : i = s
  · simp [h]
  · simp only [h, ite_false, List.mem_singleton]
    congr 1
    funext j
    exact path_new_affected g s j.val
termination_by i
decreasing_by exact g.earlier j.property

/-- If the changed input itself is never recomputed, all Boolean outputs remain
false, regardless of which other nodes are refreshed. -/
theorem path_skip_false (g : Graph) (s : Nat) (selected : Nat → Bool)
    (hs : selected s = false) (i : Nat) :
    refresh (pathRule g s true) (eval (pathRule g s false)) selected i = false := by
  rw [refresh]
  split
  · have hi : i ≠ s := by
      intro h
      subst i
      simp [hs] at *
    simp only [pathRule, hi, ite_false]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
    rw [path_skip_false g s selected hs j.val] at hj
    contradiction
  · exact path_old_false g s i
termination_by i
decreasing_by exact g.earlier j.property

/-- Every dependency path admits deterministic Boolean rules with the same local
mapping outside its source such that skipping the source cache is unsound at the
target, even if every other node is refreshed. -/
theorem path_structurally_necessary (g : Graph) (s target : Nat)
    (h : Reach g [s] target) (selected : Nat → Bool) (hs : selected s = false) :
    AgreeOutside (pathRule g s false) (pathRule g s true) [s] ∧
    eval (pathRule g s false) target = false ∧
    eval (pathRule g s true) target = true ∧
    refresh (pathRule g s true) (eval (pathRule g s false)) selected target ≠
      eval (pathRule g s true) target := by
  have ht := (path_new_affected g s target).trans (affected_of_reach h)
  exact ⟨pathRule_agree g s, path_old_false g s target, ht, by
    rw [path_skip_false g s selected hs target, ht]
    decide⟩

/-! A concrete diamond with an isolated node verifies both kinds of pruning. -/
def diamond : Graph where
  deps i := if i = 3 then [1, 2] else if i = 1 ∨ i = 2 then [0] else []
  earlier := by
    intro i j h
    split at h
    · simp at h
      omega
    · split at h
      · simp at h
        omega
      · simp at h

private theorem diamondToOne : Reach diamond [0] 1 :=
  .edge (j := 0) (.seed (by simp)) (by simp [diamond])

example : affected diamond [0] 3 = true :=
  affected_of_reach (.edge diamondToOne (by simp [diamond]))

example : affected diamond [0] 4 = false := by
  rw [affected]
  simp [diamond]

example : needed diamond [1] 2 = false := by
  have h0 : affected diamond [2] 0 = false := by
    rw [affected]
    simp [diamond]
  have h1 : affected diamond [2] 1 = false := by
    rw [affected]
    simp [diamond]
    exact h0
  simp [needed, h1]

example : affected diamond [0] 2 = true :=
  affected_of_reach (.edge (j := 0) (.seed (by simp)) (by simp [diamond]))

example : refresh (pathRule diamond 0 true) (eval (pathRule diamond 0 false))
    (fun i => affected diamond [0] i && needed diamond [1] i) 1 = true := by
  have h := refresh_requested_root (pathRule diamond 0 false) (pathRule diamond 0 true)
    [0] [1] (pathRule_agree diamond 0) 1 (by simp)
  exact h.trans ((path_new_affected diamond 0 1).trans (affected_of_reach diamondToOne))

example : refresh (pathRule diamond 0 true) (eval (pathRule diamond 0 false))
    (fun i => i != 0) 3 = false :=
  path_skip_false diamond 0 (fun i => i != 0) (by decide) 3

end IncrementalDependency

#print axioms IncrementalDependency.affected_iff_reach
#print axioms IncrementalDependency.eval_unchanged
#print axioms IncrementalDependency.refresh_exact
#print axioms IncrementalDependency.needed_predecessor
#print axioms IncrementalDependency.refresh_requested_root
#print axioms IncrementalDependency.path_structurally_necessary
