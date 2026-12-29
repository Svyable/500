/- Copyright 2026 Frontier contributors. Apache-2.0.
Finite integer comparison for a repeated trace list with one neutral slot.
Motivated by Long, 2612.06645v1, Lemmas 2-3. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace UnionClosed.Frontier

theorem beat_blank {l h : ℕ} (pl : 0 < l) (lt : l < h) :
    l * l^(l*l) < h^(l*l) := by
  have b : ∀ k : ℕ, (l+k)*l^k ≤ l*h^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (l+k)*l^k*(l+1) := by
          rw [pow_succ]
          have aux : 0 ≤ k * l^k := Nat.zero_le _
          nlinarith only [aux]
        _ ≤ l*h^k*h := Nat.mul_le_mul ih lt
        _ = _ := by rw [pow_succ, Nat.mul_assoc]
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  calc
    _ = l*l*l^(l*l) := by rw [Nat.mul_assoc]
    _ < (l+l*l)*l^(l*l) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pl)
    _ ≤ _ := b _

theorem capacity_drop {l h z k g t : ℕ} (pl : 0 < l) (lt : l < h)
    (pz : 0 < z) (space : g+z ≤ t) (gap : k + l*l*z ≤ g) :
    h^k * l^(t-k) < h^g * l^(t-g-z) := by
  have hp : 0 < h := by omega
  have q : l^z * l^(l*l*z) < h^(l*l*z) := by
    rw [Nat.pow_mul, Nat.pow_mul h, ← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (beat_blank pl lt) (by omega)
  let d := g - (k+l*l*z)
  have dg : g = k+l*l*z+d := by unfold d; omega
  have e : t-k = z+l*l*z+d+(t-g-z) := by omega
  rw [e, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  calc
    _ = h^k * (l^z*l^(l*l*z)) * l^d * l^(t-g-z) := by ring
    _ < h^k * h^(l*l*z) * l^d * l^(t-g-z) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left q (Nat.pow_pos hp)) (Nat.pow_pos pl)) (Nat.pow_pos pl)
    _ ≤ h^k * h^(l*l*z) * h^d * l^(t-g-z) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le _))
    _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add, ← dg]

/-- Count all ordered pairs of distinct slots. Overcount nonblank pairs by
allowing replacement, and charge both orders of every blank pair as large. -/
theorem repeated_slots {l h m u c : ℕ} (pl : 0 < l) (lt : l < h)
    (pm : 0 < m) (bound : c ≤ m) (gap : u < c*m) :
    let r := m*(l*l+2)
    let z := m*r
    let t := z*(z+1)
    let k := u*r*r+2*z
    let g := c*r*z
    h^k * l^(t-k) < h^g * l^(t-g-z) := by
  intro r z t k g
  have pz : 0 < z := Nat.mul_pos pm (Nat.mul_pos pm (by omega))
  apply capacity_drop pl lt pz
  · have e : c*r ≤ z := Nat.mul_le_mul_right _ bound
    unfold t g
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right z e) _
  · calc
      k+l*l*z = (u+1)*r*r := by unfold k z r; ring
      _ ≤ c*m*r*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gap)
      _ = g := by unfold g z; ring

end UnionClosed.Frontier
