import Noise
import ClassicalCost
set_option autoImplicit false
namespace Distinction.Capacity
open Distinction.Quantum
open Distinction.ClassicalCost
variable {k d m : Nat}

-- The apparent dimension saving has a quantitative cost.
theorem gain_budget (p q : Fin k → Fin d → Rat) (hp : Frame p) (hq : Frame q)
    (s : Fin d → Rat) (pos : ∀ j, 0 ≤ s j) (cap : ∀ j, s j ≤ 1)
    (g : Rat) (gain : ∀ a, value p s a + g ≤ value q s a) :
    (k:Rat) + (k:Rat)*g ≤ d := by
  have hi := budget q hq s pos
  have lo := budget p hp (fun j => 1-s j) (fun j => by have := cap j; grind)
  have inc := mono (List.finRange k) _ _ gain
  rw [add,constant,List.length_finRange] at inc
  have e (a : Fin k) : value p (fun j => 1-s j) a + value p s a = 1 := by
    unfold value all
    rw [← add]
    have eq : (fun j => (1-s j)*p a j + s j*p a j) = p a := by funext j; grind
    rw [eq]
    exact hp.1 a
  have e1 : all (value p (fun j => 1-s j)) + all (value p s) = (k:Rat) := by
    unfold all
    rw [← add,funext e,constant,List.length_finRange]
    grind
  have e2 : all (fun j => 1-s j) + all s = (d:Rat) := by
    unfold all
    rw [← add,show (fun j => 1-s j+s j) = (fun _ => (1:Rat)) by funext j; grind,
        constant,List.length_finRange]
    grind
  change all (value p s) + (k:Rat)*g ≤ all (value q s) at inc
  grind

-- m visits to the same visible symbol. One decoder must report both
-- the visit and the label. The decoder may abstain.
theorem visit_cost (P : Fin m → Fin k → Fin d → Rat)
    (D : Fin d → Fin m → Fin k → Rat) (p : Rat)
    (cap : ∀ t a h, P t a h ≤ 1) (pos : ∀ h t a, 0 ≤ D h t a)
    (rows : ∀ h, all (fun t => all (D h t)) ≤ 1)
    (ok : ∀ t, (k:Rat)*p ≤ all (fun a => all (fun h => P t a h * D h t a))) :
    (m:Rat)*((k:Rat)*p) ≤ d := by
  have bound (t : Fin m) : (k:Rat)*p ≤ all (fun h => all (D h t)) := by
    apply Rat.le_trans (ok t)
    unfold all
    rw [transpose]
    apply mono
    intro h
    apply mono
    intro a
    have := Rat.mul_le_mul_of_nonneg_right (cap t a h) (pos h t a)
    grind
  have e := mono (List.finRange m) _ _ bound
  unfold all at e
  rw [constant,List.length_finRange,transpose] at e
  apply Rat.le_trans e
  have z := mono (List.finRange d) _ _ rows
  rw [constant,List.length_finRange,Rat.mul_one] at z
  exact z

theorem expected_cost (hk : 0 < k) (seed : Fin k → Fin d)
    (P : Fin d → Fin d → Rat)
    (pos : ∀ x y, 0 ≤ P x y) (rows : ∀ x, all (P x) = 1)
    (n : Nat) (dec : Exact (fun x y => 0 < P x y) seed (n+1))
    (sy : Symmetric (fun x y => 0 < P x y) seed) (s : Fin d → Rat)
    (gain : ∀ a, s (seed a) < all (fun y => P (seed a) y * s y)) : k+k ≤ d := by
  have live (x : Fin d) : ∃ y, 0 < P x y := by
    apply Classical.byContradiction
    intro no
    have zero : P x = fun _ => 0 := by
      funext y
      have h := pos x y
      have u : ¬ 0 < P x y := fun g => no ⟨y,g⟩
      grind
    have e := rows x
    rw [zero,const_all] at e
    grind
  simpa using doubling hk _ seed live n dec sy s
    (fun a => improving_edge _ s _ (pos _) (rows _) (gain a)) (List.finRange d) List.mem_finRange

-- Finite sums of rank-one real decoder effects.
theorem multi_effect (x : Fin k → Fin d → Rat) (y : Fin k → Fin m → Fin d → Rat)
    (unit : ∀ a, all (fun j => x a j*x a j) = 1)
    (cap : ∀ j, all (fun a => all (fun r => y a r j*y a r j)) ≤ 1) :
    all (fun a => all (fun r => let c := all (fun j => x a j*y a r j); c*c)) ≤ (d:Rat) := by
  have h (a : Fin k) :
      all (fun r => let c := all (fun j => x a j*y a r j); c*c) ≤
      all (fun j => all (fun r => y a r j*y a r j)) := by
    unfold all
    rw [← transpose (List.finRange m) (List.finRange d) (fun r j => y a r j*y a r j)]
    exact mono _ _ _ (fun r => overlap (x a) (y a r) (unit a))
  have t := mono (List.finRange k) _ _ h
  unfold all at t
  rw [transpose (List.finRange k) (List.finRange d)] at t
  have b := mono (List.finRange d) _ _ cap
  rw [constant,List.length_finRange,Rat.mul_one] at b
  exact Rat.le_trans t b
end Distinction.Capacity
