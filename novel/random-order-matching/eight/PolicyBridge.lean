import Core
import palomar.Challenge

namespace MatchingBridge
open Matching MatchingSpec

/-- An uncompressed multiset of observed streams. A fork can even split
identical observations: this relaxes the game, never invalidates an upper bound. -/
inductive Trie where
  | stop (copies : Nat)
  | next (row : Nat) (child : Trie)
  | fork (left right : Trie)

def Trie.streams : Trie → List (List Nat)
  | .stop n => List.replicate n []
  | .next row child => child.streams.map (row :: ·)
  | .fork a b => a.streams ++ b.streams

def options (skip : Game) (accept : Nat → Game) : List Nat → Game
  | [] => skip
  | i :: is => .choose (accept i) (options skip accept is)

theorem skip_ok (skip : Game) (accept : Nat → Game) (is : List Nat)
    (h : Plays skip s) : Plays (options skip accept is) s := by
  induction is with
  | nil => exact h
  | cons _ _ ih => exact .right ih

theorem accept_ok (skip : Game) (accept : Nat → Game) {is : List Nat}
    (hi : i ∈ is) (h : Plays (accept i) s) : Plays (options skip accept is) s := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · exact .left h
    · exact .right (ih hm)

def compile : Trie → List Nat → Game
  | .stop _, _ => .done
  | .fork a b, used => .see (compile a used) (compile b used)
  | .next row child, used =>
    let skip := compile child used
    options skip (fun i =>
      if i < 8 ∧ i ∉ used ∧ row.testBit i = true then
        .gain child.streams.length (compile child (i :: used))
      else skip) (List.range 8)

def score (records : List (List Nat)) (p : Policy) (seen used : List Nat) : Nat :=
  (records.map (play p seen used)).sum

private theorem sum_prepend (f : α → Nat) (xs : List α) :
    ((xs.map fun x => 1 + f x).sum) = xs.length + (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.length_cons, List.sum_cons, ih]; omega

private theorem sum_stops (copies : Nat) (p : Policy) (seen used : List Nat) :
    score (List.replicate copies []) p seen used = 0 := by
  induction copies with
  | zero => rfl
  | succ n ih =>
    simp only [score, List.replicate_succ, List.map_cons, List.sum_cons, play, Nat.zero_add] at *
    exact ih

/-- One choice is made for the entire next-observation branch. The score
is the actual sum of this arbitrary history-dependent policy, not a
policy chosen after looking at the hidden suffix. -/
theorem realizes (t : Trie) (p : Policy) (seen used : List Nat) :
    Plays (compile t used) (score t.streams p seen used) := by
  induction t generalizing seen used with
  | stop n =>
    rw [compile, Trie.streams, sum_stops]; exact .done
  | fork a b ha hb =>
    simp only [Trie.streams, compile, score, List.map_append, List.sum_append]
    exact .see (ha seen used) (hb seen used)
  | next row child ih =>
    rw [compile]
    change Plays (options (compile child used) _ (List.range 8)) _
    let i := p (row :: seen)
    by_cases legal : i < 8 ∧ i ∉ used ∧ row.testBit i = true
    · have hscore : score (Trie.next row child).streams p seen used =
          child.streams.length + score child.streams p (row :: seen) (i :: used) := by
        simp only [score, Trie.streams, List.map_map, Function.comp_def, play, i, ite_eq_left legal]
        exact sum_prepend _ _
      rw [hscore]
      apply accept_ok _ _ (i := i) (List.mem_range.mpr legal.1)
      simpa only [ite_eq_left legal] using Plays.gain child.streams.length (ih (row :: seen) (i :: used))
    · have hscore : score (Trie.next row child).streams p seen used =
          score child.streams p (row :: seen) used := by
        simp only [score, Trie.streams, List.map_map, Function.comp_def, play, i, ite_eq_right legal]
      rw [hscore]
      exact skip_ok _ _ _ (ih (row :: seen) used)

theorem policy_bound (t : Trie) (p : Policy) :
    score t.streams p [] [] ≤ value (compile t []) :=
  sound (realizes t p [] [])

def worlds : List (List Nat) := instances.flatMap fun g =>
  (orders [1,2,4,8,16,32,64,128]).flatMap fun labels =>
    (orders (g.2.map (rename labels))).flatMap (List.replicate g.1)

private theorem score_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_mul (w : Nat) (xs : List α) (g : α → Nat) :
    (xs.map fun x => w*g x).sum = w*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem sum_copies (n x : Nat) : (List.replicate n x).sum = n*x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem perm_sum {a b : List Nat} (h : a.Perm b) : a.sum=b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_eq_world_score (p : Policy) : total p = score worlds p [] [] := by
  unfold total score worlds
  simp only [score_flatMap, List.map_replicate, sum_copies, sum_mul]

/-- Final seam: the exact certificate must bound the value of the compiled
trie covering the original multiset of weighted graph worlds. -/
theorem claim_of_trie (t : Trie) (cover : t.streams.Perm worlds)
    (bounded : value (compile t []) ≤ 39929274737248) : Claim := by
  intro p
  rw [total_eq_world_score]
  have eq := perm_sum (cover.map (play p [] []))
  change score t.streams p [] [] = score worlds p [] [] at eq
  rw [← eq]
  exact Nat.le_trans (policy_bound t p) bounded

/-- Same weighted worlds. Splitting on a hidden fact before the first
observation illegally increases the optimal score from three to four.
This is why coverage alone cannot certify a compressed game's value. -/
theorem hidden_fork_control :
    let one := Trie.next 1 (.stop 1)
    let two := Trie.next 2 (.stop 1)
    let observed := Trie.next 3 (.fork one two)
    let leaked := Trie.fork (.next 3 one) (.next 3 two)
    observed.streams = leaked.streams ∧
      value (compile observed []) = 3 ∧ value (compile leaked []) = 4 := by
  decide

end MatchingBridge
#print axioms MatchingBridge.realizes
#print axioms MatchingBridge.total_eq_world_score
#print axioms MatchingBridge.claim_of_trie
#print axioms MatchingBridge.hidden_fork_control
