import Warning

namespace Warning.Example
abbrev Plan := Fin 5
abbrev Mode := Fin 3
abbrev Site := Fin 4
abbrev Menu := Plan → Site → Mode
abbrev Event := Site → Mode

def row (a b c d e : Mode) (p : Plan) : Mode :=
  match p.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def bad : Menu := fun p i =>
  match i.val with
  | 0 => row 0 0 1 0 2 p
  | 1 => row 0 1 0 2 0 p
  | 2 => row 0 1 1 2 2 p
  | _ => row 0 0 0 1 2 p

def good : Menu := fun p i =>
  match i.val with
  | 0 => row 0 0 0 1 2 p
  | 1 => row 0 1 2 0 0 p
  | 2 => row 0 1 2 1 2 p
  | _ => row 0 0 0 1 2 p

def frequency (f : Menu) (i : Site) (a : Mode) :=
  (List.finRange 5).countP fun p => decide (f p i = a)

def distance (f : Menu) (p q : Plan) :=
  (List.finRange 4).countP fun i => decide (f p i ≠ f q i)

def loss (f : Menu) (x : Event) (p : Plan) :=
  (List.finRange 4).countP fun i => decide (f p i = x i)

def event (a b c d : Mode) (i : Site) : Mode :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem sameData :
    (∀ i a, frequency bad i a = frequency good i a) ∧
    (∀ p q, distance bad p q = distance good p q) := by decide +kernel

private theorem upper (f : Menu) (b : Nat)
    (h : ∀ a c d e, ∃ p, loss f (event a c d e) p ≤ b) :
    ∀ x, ∃ p, loss f x p ≤ b := by
  intro x
  have he : event (x 0) (x 1) (x 2) (x 3) = x := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3)

theorem badSharp : Sharp (loss bad) 2 :=
  ⟨upper bad 2 (by decide +kernel), event 0 0 2 0, by decide +kernel⟩

theorem goodSharp : Sharp (loss good) 1 :=
  ⟨upper good 1 (by decide +kernel), event 2 2 1 0, by decide +kernel⟩

theorem gap (n : Nat) :
    Sharp (total (n := n) (loss bad)) (n*2) ∧ Sharp (total (n := n) (loss good)) n :=
  ⟨repeatSharp badSharp n, by simpa using repeatSharp goodSharp n⟩
end Warning.Example
