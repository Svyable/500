import Init

namespace Matching
inductive Game where
  | done
  | gain (mass : Nat) (g : Game)
  | choose (g h : Game)
  | see (g h : Game)
  | copies (n : Nat) (g : Game)

def value : Game → Nat
  | .done => 0
  | .gain m g => m + value g
  | .choose g h => max (value g) (value h)
  | .see g h => value g + value h
  | .copies n g => n * value g

inductive Plays : Game → Nat → Prop where
  | done : Plays .done 0
  | gain {g s} (m : Nat) : Plays g s → Plays (.gain m g) (m+s)
  | left {g h s} : Plays g s → Plays (.choose g h) s
  | right {g h s} : Plays h s → Plays (.choose g h) s
  | see {g h s t} : Plays g s → Plays h t → Plays (.see g h) (s+t)
  | empty {g} : Plays (.copies 0 g) 0
  | more {g n s t} : Plays g s → Plays (.copies n g) t → Plays (.copies (n+1) g) (s+t)

theorem sound {g s} (h : Plays g s) : s ≤ value g := by
  induction h with
  | done => exact Nat.le_refl _
  | gain m _ ih => exact Nat.add_le_add_left ih m
  | left _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
  | right _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)
  | see _ _ a b => exact Nat.add_le_add a b
  | empty => exact Nat.zero_le _
  | more _ _ a b =>
    rw [value, Nat.succ_mul, Nat.add_comm]
    rw [value] at b
    exact Nat.add_le_add b a

theorem tight (g : Game) : Plays g (value g) := by
  induction g with
  | done => exact .done
  | gain m _ h => exact .gain m h
  | see _ _ a b => exact .see a b
  | choose g h a b =>
    rw [value]
    rcases Nat.le_total (value g) (value h) with e | e
    · rw [Nat.max_eq_right e]; exact .right b
    · rw [Nat.max_eq_left e]; exact .left a
  | copies n g h =>
    rw [value]
    induction n with
    | zero => rw [Nat.zero_mul]; exact .empty
    | succ n ih =>
      rw [Nat.succ_mul, Nat.add_comm (n * value g)]
      exact .more h ih

structure Cert (s : Nat) where
  game : Game
  ok : value game = s

def z : Cert 0 := ⟨.done, rfl⟩
def add (s t : Nat) (a : Cert s) (b : Cert t) : Cert (Nat.add s t) :=
  ⟨.see a.game b.game, by rw [value,a.ok,b.ok]; rfl⟩
def mul (m s : Nat) (a : Cert s) : Cert (Nat.mul m s) :=
  ⟨.copies m a.game, by rw [value,a.ok]; rfl⟩
def move (m s t : Nat) (a : Cert s) (b : Cert t) :
    Cert (Nat.add s (Nat.sub (Nat.add m t) s)) :=
  ⟨.choose a.game (.gain m b.game), by
    change max (value a.game) (m + value b.game) = s + (m + t - s)
    rw [a.ok,b.ok]; omega⟩

end Matching
