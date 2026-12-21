import Init

/-!
Finite games scored by total matches across equally weighted worlds.
An observation splits the worlds (plus), whereas best is one common
decision on all worlds in a branch. A match earns one per world there.
Repeated observations with isomorphic continuations may play differently.
-/
namespace Atlas493

inductive Game where
  | stop
  | earn (mass : Nat) (next : Game)
  | best (left right : Game)
  | plus (left right : Game)
  | copies (count : Nat) (next : Game)

def value : Game → Nat
  | .stop => 0
  | .earn n g => n + value g
  | .best g h => max (value g) (value h)
  | .plus g h => value g + value h
  | .copies n g => n * value g

/-- Each shared node carries its own kernel-checked evaluation. -/
structure Checked (n : Nat) where
  game : Game
  exactValue : value game = n

namespace Checked
def stop : Checked 0 := ⟨.stop, rfl⟩

def earn {s : Nat} (m : Nat) (a : Checked s) : Checked (m+s) :=
  ⟨.earn m a.game, by rw [value, a.exactValue]⟩

def best {s t : Nat} (a : Checked s) (b : Checked t) : Checked (max s t) :=
  ⟨.best a.game b.game, by rw [value, a.exactValue, b.exactValue]⟩

def plus {s t : Nat} (a : Checked s) (b : Checked t) : Checked (s+t) :=
  ⟨.plus a.game b.game, by rw [value, a.exactValue, b.exactValue]⟩

def copies {s : Nat} (m : Nat) (a : Checked s) : Checked (m*s) :=
  ⟨.copies m a.game, by rw [value, a.exactValue]⟩
end Checked

inductive Attains : Game → Nat → Prop where
  | stop : Attains .stop 0
  | earn {g s} (n : Nat) : Attains g s → Attains (.earn n g) (n+s)
  | left {g h s} : Attains g s → Attains (.best g h) s
  | right {g h s} : Attains h s → Attains (.best g h) s
  | plus {g h s t} : Attains g s → Attains h t → Attains (.plus g h) (s+t)
  | empty {g} : Attains (.copies 0 g) 0
  | more {n g s t} : Attains g s → Attains (.copies n g) t →
      Attains (.copies (n+1) g) (s+t)

theorem sound {g s} (play : Attains g s) : s ≤ value g := by
  induction play with
  | stop => exact Nat.le_refl 0
  | earn n _ ih => exact Nat.add_le_add_left ih n
  | left _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)
  | plus _ _ a b => exact Nat.add_le_add a b
  | empty => exact Nat.zero_le _
  | more _ _ a b =>
    rw [value, Nat.succ_mul, Nat.add_comm]
    rw [value] at b
    exact Nat.add_le_add b a

theorem tight (g : Game) : Attains g (value g) := by
  induction g with
  | stop => exact .stop
  | earn m _ ih => exact .earn m ih
  | plus _ _ a b => exact .plus a b
  | best l r a b =>
    rw [value]
    rcases Nat.le_total (value l) (value r) with h | h
    · rw [Nat.max_eq_right h]
      exact .right b
    · rw [Nat.max_eq_left h]
      exact .left a
  | copies n g ih =>
    rw [value]
    induction n with
    | zero => rw [Nat.zero_mul]; exact .empty
    | succ n h =>
      rw [Nat.succ_mul, Nat.add_comm (n * value g)]
      exact .more ih h

/-- A mixture of deterministic strategies, represented by integer weights. -/
def Mix (g : Game) (ws : List (Nat × Nat)) : Prop :=
  ∀ p ∈ ws, Attains g p.2

theorem mix_bound {g ws} (h : Mix g ws) :
    (ws.map (fun p => p.1 * p.2)).sum ≤ (ws.map Prod.fst).sum * value g := by
  induction ws with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (sound (h p (by simp))))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- If the total score has the claimed bound, some fixed labeling does too.
The entries are coin-weighted sums over arrival orders for each labeling. -/
theorem extract {scores : List Nat} {a b : Nat} (hne : scores ≠ [])
    (h : a * scores.sum ≤ scores.length * b) :
    ∃ s ∈ scores, a * s ≤ b := by
  by_cases e : ∃ s ∈ scores, a * s ≤ b
  · exact e
  exfalso
  suffices scores.length * b < a * scores.sum from (Nat.not_lt_of_ge h) this
  clear h
  induction scores with
  | nil => contradiction
  | cons x xs ih =>
    have hx : b < a * x := Nat.lt_of_not_ge (fun w => e ⟨x, by simp, w⟩)
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons, Nat.mul_add]
    rw [Nat.add_comm _ b]
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      exact Nat.add_lt_add hx (ih (by simp) (fun ⟨s, hm, hs⟩ =>
        e ⟨s, List.mem_cons_of_mem _ hm, hs⟩))

end Atlas493
