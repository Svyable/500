import Core
import Challenge

namespace MatchingBridge
open Matching

inductive Trie where
  | leaf (n : Nat)
  | ask (x : Nat) (t : Trie)
  | split (a b : Trie)

def Trie.paths : Trie → List (Nat × List Nat)
  | .leaf n => [(n, [])]
  | .ask x t => t.paths.map fun (w, xs) => (w, x :: xs)
  | .split a b => a.paths ++ b.paths

def Trie.mass : Trie → Nat
  | .leaf n => n
  | .ask _ t => t.mass
  | .split a b => a.mass + b.mass

private theorem sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem Trie.weight_eq (t : Trie) :
    (t.paths.map Prod.fst).sum = t.mass := by
  induction t with
  | leaf n => simp [paths, mass]
  | ask x t ih => simpa [paths, mass, List.map_map, Function.comp_def] using ih
  | split a b ha hb => simp [paths, mass, List.map_append, sum_append, ha, hb]

def choices (base : Game) : List Game → Game
  | [] => base
  | g :: gs => .choose g (choices base gs)

theorem plays_base {g s} (h : Plays g s) (gs : List Game) : Plays (choices g gs) s := by
  induction gs with
  | nil => exact h
  | cons a as ih => exact .right ih

theorem plays_mem {b g s} {gs : List Game} (mem : g ∈ gs) (h : Plays g s) :
    Plays (choices b gs) s := by
  induction gs with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with e | e
    · subst a; exact .left h
    · exact .right (ih e)

def legal (used : List Nat) (x i : Nat) : Prop :=
  i < 8 ∧ i ∉ used ∧ x.testBit i = true

instance (used : List Nat) (x i : Nat) : Decidable (legal used x i) := by
  unfold legal
  infer_instance

def game : Trie → List Nat → Game
  | .leaf _, _ => .done
  | .split a b, u => .see (game a u) (game b u)
  | .ask x t, u => choices (game t u) ((List.range 8).map fun i =>
      if legal u x i then .gain t.mass (game t (i :: u)) else game t u)

def pathScore (p : MatchingSpec.Policy) (seen used : List Nat)
    (xs : List (Nat × List Nat)) : Nat :=
  (xs.map fun r => r.1 * MatchingSpec.play p seen used r.2).sum

theorem score_ask (p : MatchingSpec.Policy) (s u : List Nat) (x : Nat)
    (xs : List (Nat × List Nat)) :
    pathScore p s u (xs.map (fun (w, ys) => (w, x :: ys))) =
      if legal u x (p (x :: s)) then
        (xs.map Prod.fst).sum + pathScore p (x :: s) (p (x :: s) :: u) xs
      else pathScore p (x :: s) u xs := by
  by_cases h : legal u x (p (x :: s))
  · have h' := h
    unfold legal at h'
    induction xs with
    | nil => simp [pathScore, h]
    | cons a as ih =>
      rcases a with ⟨w, ys⟩
      simp only [List.map_cons, List.sum_cons, h, if_true, pathScore, List.map_map, Function.comp_def] at ih ⊢
      rw [ih]
      simp [MatchingSpec.play, h', Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  · have h' := h
    unfold legal at h'
    induction xs with
    | nil => simp [pathScore, h]
    | cons a as ih =>
      rcases a with ⟨w, ys⟩
      simp only [List.map_cons, List.sum_cons, h, if_false, pathScore, List.map_map, Function.comp_def] at ih ⊢
      rw [ih]
      simp [MatchingSpec.play, h']

theorem pathScore_plays (t : Trie) (p : MatchingSpec.Policy) (s u : List Nat) :
    Plays (game t u) (pathScore p s u t.paths) := by
  induction t generalizing s u with
  | leaf n => simpa [Trie.paths, game, pathScore, MatchingSpec.play] using Plays.done
  | split a b ha hb =>
    simpa only [Trie.paths, game, pathScore, List.map_append, sum_append] using
      Plays.see (ha s u) (hb s u)
  | ask x t ih =>
    rw [Trie.paths, score_ask, Trie.weight_eq]
    unfold game
    by_cases h : legal u x (p (x :: s))
    · rw [if_pos h]
      apply plays_mem
      · apply List.mem_map.mpr
        exact ⟨p (x :: s), List.mem_range.mpr h.1, if_pos h⟩
      · exact .gain _ (ih (x :: s) (p (x :: s) :: u))
    · rw [if_neg h]
      exact plays_base (ih (x :: s) u) _

theorem policy_bound (t : Trie) (p : MatchingSpec.Policy) (s u : List Nat) :
    pathScore p s u t.paths ≤ value (game t u) := sound (pathScore_plays t p s u)

#print axioms pathScore_plays
#print axioms policy_bound
/-- The actual graph worlds, with one integer weight per stream. -/
def worlds : List (Nat × List Nat) :=
  MatchingSpec.instances.flatMap fun g =>
    (MatchingSpec.orders [1,2,4,8,16,32,64,128]).flatMap fun labels =>
      (MatchingSpec.orders (g.2.map (MatchingSpec.rename labels))).map fun ys => (g.1, ys)

private theorem sum_flatMap {α β : Type} (xs : List α) (f : α → List β) (w : β → Nat) :
    ((xs.flatMap f).map w).sum = (xs.map (fun a => ((f a).map w).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.flatMap_cons, List.map_append, sum_append, ih]

private theorem sum_scale {α : Type} (xs : List α) (f : α → Nat) (w : Nat) :
    (xs.map (fun a => w * f a)).sum = w * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem worlds_score (p : MatchingSpec.Policy) :
    pathScore p [] [] worlds = MatchingSpec.total p := by
  simp [pathScore, worlds, MatchingSpec.total, sum_flatMap, List.map_map, Function.comp_def,
    sum_scale]

theorem pathScore_perm (p : MatchingSpec.Policy) (s u : List Nat)
    {xs ys : List (Nat × List Nat)} (h : xs.Perm ys) :
    pathScore p s u xs = pathScore p s u ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [pathScore, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
  | swap a b as => simp [pathScore, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem actual_policy_bound (t : Trie) (p : MatchingSpec.Policy) (h : worlds.Perm t.paths) :
    MatchingSpec.total p ≤ value (game t []) := by
  rw [← worlds_score, pathScore_perm p [] [] h]
  exact policy_bound t p [] []

#print axioms actual_policy_bound

end MatchingBridge
