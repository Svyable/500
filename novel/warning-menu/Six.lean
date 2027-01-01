import Seven

/-!
Six plans on three sites suffice for a gap of exactly one third.
Only the outage 003 forces positive loss in the first menu. Every outage
in the second menu admits an undamaged plan.
-/
namespace Warning.Six

abbrev Plan := Fin 6
abbrev Menu := Plan → Seven.Triple

def bad (p : Plan) : Seven.Triple :=
  match p.val with
  | 0 => (2,3,3)
  | 1 => (1,1,3)
  | 2 => (2,0,1)
  | 3 => (0,2,2)
  | 4 => (0,1,1)
  | _ => (0,0,0)

def good (p : Plan) : Seven.Triple :=
  match p.val with
  | 0 => (2,3,3)
  | 1 => (2,1,2)
  | 2 => (0,2,3)
  | 3 => (1,0,1)
  | 4 => (0,1,1)
  | _ => (0,0,0)

def site (m : Menu) (p : Plan) (i : Fin 3) : Seven.Mode :=
  match i.val with
  | 0 => (m p).1
  | 1 => (m p).2.1
  | _ => (m p).2.2

def count (m : Menu) (i : Fin 3) (a : Seven.Mode) :=
  (List.finRange 6).countP fun p => decide (site m p i = a)

def hits (m : Menu) (x : Seven.Triple) (p : Plan) := Seven.three (m p) x
def hamming (m : Menu) (p q : Plan) := 3 - hits m (m q) p

theorem frequencies : ∀ i a, count bad i a = count good i a := by decide +kernel

theorem distances : ∀ p q, hamming bad p q = hamming good p q := by decide +kernel

theorem distinct : Function.Injective bad ∧ Function.Injective good := by
  constructor <;> intro p q <;> revert p q <;> decide +kernel

theorem uniqueOutage (x : Seven.Triple) :
    (∀ p, 1 ≤ hits bad x p) ↔ x = (0,0,3) := by
  obtain ⟨a,b,c⟩ := x
  revert a b c
  decide +kernel

theorem badCost : Sharp (hits bad) 1 := by
  constructor
  · rintro ⟨a,b,c⟩
    revert a b c
    decide +kernel
  · exact ⟨(0,0,3), (uniqueOutage _).mpr rfl⟩

theorem goodCost : Sharp (hits good) 0 := by
  constructor
  · rintro ⟨a,b,c⟩
    revert a b c
    decide +kernel
  · exact ⟨(0,0,0), fun _ => Nat.zero_le _⟩

theorem exactThird :
    Function.Injective bad ∧ Function.Injective good ∧
    (∀ i a, count bad i a = count good i a) ∧
    (∀ p q, hamming bad p q = hamming good p q) ∧
    Sharp (hits bad) 1 ∧ Sharp (hits good) 0 :=
  ⟨distinct.1, distinct.2, frequencies, distances, badCost, goodCost⟩

end Warning.Six
