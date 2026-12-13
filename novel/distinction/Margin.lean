import Quantum
set_option autoImplicit false
namespace Distinction.Quantum
variable {N k : Nat}

theorem increment_identity (p : Step N) (i : Nat) :
    (phase p (i+1)).2 * (phase p (i+1)).2 - (phase p i).2 * (phase p i).2 =
    p.b*p.b + 2*p.b*(phase p i).2*(phase p (i+1)).1 := by
  have a := norm p i
  have b := p.unit
  simp only [phase,spin]
  grind

theorem margin_iff (p : Step N) (a : Fin k) (hN : 0 < N) (δ : Rat) :
    (∀ i, i < N → δ ≤ score (state p a (i+1)) - score (state p a i)) ↔
    δ ≤ p.b*p.b*(k:Rat)⁻¹ := by
  have y (n) : (state p a n).2 = (phase p n).2 := congrArg Prod.snd (trajectory p a n)
  simp only [score,y]
  constructor
  · intro h
    have z := h 0 hN
    simp only [phase,spin] at z
    grind
  · intro h i hi
    have s := (cone p i (by omega)).2.2
    have t := (cone p (i+1) hi).2.1
    have pos := p.pos
    have q := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*p.b by grind) s)
      (show 0 ≤ (phase p (i+1)).1 by grind)
    have step := increment_identity p i
    have kn := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt a.isLt))
    have nonneg := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt kn)
    have fact := congrArg (fun x => x * (k:Rat)⁻¹) step
    grind
end Distinction.Quantum
