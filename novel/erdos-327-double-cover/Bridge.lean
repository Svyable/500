import Basic

/-!
Certify a subtree relative to its ancestors. A branch inherits the occupied
slots and the omissions already paid for. The join checks both inputs, so
no branch may silently drop a charge or reuse an ancestor's slot.
-/
namespace SmoothTransfer.Pack

variable {idx : Nat → Nat} {k D lo u n need len pts : Nat}

def Ticket (idx : Nat → Nat) (k D lo u n need len pts : Nat) : Prop :=
  ∃ a : Pack, check idx k D a lo u n need = true ∧ size a = len ∧ score a = pts

theorem joinTicket {b l r s t : Nat} (hb : lo ≤ b)
    (hl : Ticket idx k D lo u n need l s)
    (hr : Ticket idx k D b u n (need + l + 1) r t) :
    Ticket idx k D lo u n need (l + 1 + r) (s + 10000000000 / b + t) := by
  obtain ⟨a, ha, rfl, rfl⟩ := hl
  obtain ⟨c, hc, rfl, rfl⟩ := hr
  refine ⟨cut b a c, ?_, rfl, rfl⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hb, ha⟩, hc⟩

inductive Chain where
  | stop
  | add (xs : List Nat) (tail : Chain)

def walk (idx : Nat → Nat) (k D lo : Nat) : Chain → Nat → Nat → Option (Nat × Nat)
  | .stop, u, n => some (u,n)
  | .add xs c, u, n =>
    if good idx k D lo xs u then
      walk idx k D lo c (occupy idx xs u) (n + (xs.length - 1))
    else none

theorem extendTicket {v m : Nat} (c : Chain)
    (hw : walk idx k D lo c u n = some (v,m))
    (ht : Ticket idx k D lo v m need len pts) :
    Ticket idx k D lo u n need len pts := by
  induction c generalizing u n with
  | stop =>
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ht
  | add xs c ih =>
    rw [walk] at hw
    split at hw
    · rename_i h
      obtain ⟨a, ha, hs, hp⟩ := ih hw
      refine ⟨put xs a, ?_, hs, hp⟩
      simp only [check, Bool.and_eq_true]
      exact ⟨h, ha⟩
    · contradiction

end SmoothTransfer.Pack
