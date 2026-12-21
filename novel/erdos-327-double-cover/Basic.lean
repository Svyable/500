import Std

/-! A split at b adds one required omission from b onward. A put stores a common
clique for all thresholds below that node. -/
namespace SmoothTransfer
inductive Pack where
  | done
  | put (xs : List Nat) (rest : Pack)
  | cut (b : Nat) (l r : Pack)

namespace Pack

def size : Pack → Nat
  | done => 0
  | put _ a => size a
  | cut _ l r => size l + 1 + size r

def score : Pack → Nat
  | done => 0
  | put _ a => score a
  | cut b l r => score l + 10000000000 / b + score r

def mark (idx : Nat → Nat) (u x : Nat) := u ||| (1 <<< idx x)

def occupy (idx : Nat → Nat) : List Nat → Nat → Nat
  | [], u => u
  | x :: xs, u => occupy idx xs (mark idx u x)

def good (idx : Nat → Nat) (k D lo : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, u =>
    decide (1 ≤ x ∧ x ≤ lo ∧ (D ^ 20) % x = 0) && !u.testBit (idx x) &&
    xs.all (fun y => decide (x ≠ y ∧ (k*x*y) % (x+y) = 0)) &&
    good idx k D lo xs (mark idx u x)

def check (idx : Nat → Nat) (k D : Nat) : Pack → Nat → Nat → Nat → Nat → Bool
  | done, _, _, n, need => decide (need ≤ n)
  | put xs a, lo, u, n, need =>
    good idx k D lo xs u &&
    check idx k D a lo (occupy idx xs u) (n + (xs.length - 1)) need
  | cut b l r, lo, u, n, need =>
    decide (lo ≤ b) && check idx k D l lo u n need &&
    check idx k D r b u n (need + size l + 1)

variable {idx : Nat → Nat}

theorem combine {k D lo need mid b : Nat} {l r : Pack}
    (hb : lo ≤ b) (hl : check idx k D l lo 0 0 need = true)
    (hm : need + l.size + 1 = mid) (hr : check idx k D r b 0 0 mid = true) :
    check idx k D (cut b l r) lo 0 0 need = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hm]
  exact ⟨⟨hb,hl⟩,hr⟩

end Pack
end SmoothTransfer
