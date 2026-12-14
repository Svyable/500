import Quantum
set_option autoImplicit false
namespace Distinction.Quantum
variable {N k : Nat}

private theorem atMost (x y : Rat) (unit : x*x+y*y = 1) : x ≤ 1 := by
  by_cases h : x ≤ 1
  · exact h
  have a := Rat.mul_lt_mul_of_pos_right (show 1 < x by grind) (show 0 < x by grind)
  have b : 0 ≤ y*y := by
    by_cases z : 0 ≤ y
    · exact Rat.mul_nonneg z z
    · have v : 0 ≤ -y := by grind
      have := Rat.mul_nonneg v v
      grind
  grind

theorem small_sine (p : Step N) (i : Nat) (hi : i ≤ N) : 8*(phase p i).2 ≤ 1 := by
  have h : (phase p i).2 ≤ (i:Rat)*p.b := by
    induction i with
    | zero => simp only [phase]; grind
    | succ i ih =>
      have prev := ih (by omega)
      have v := Rat.mul_le_mul_of_nonneg_left (atMost _ _ (norm p i)) (Rat.le_of_lt p.pos)
      have w := Rat.mul_le_mul_of_nonneg_right (atMost _ _ p.unit) (cone p i (by omega)).2.2
      simp only [phase,spin]
      grind
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hi) (Rat.le_of_lt p.pos)
  have b := p.tiny
  have c := p.pos
  grind

-- The cross term is a fixed observable, unlike a time-dependent readout.
theorem tilted_gain (p : Step N) (i : Nat) (hi : i < N) :
    p.b ≤ 4*((phase p (i+1)).1*(phase p (i+1)).2 - (phase p i).1*(phase p i).2) := by
  let c := (phase p i).1
  let s := (phase p i).2
  have u := norm p i
  have v := p.unit
  have hc : 3 ≤ 4*c := (cone p i (by omega)).2.1
  have hs : 0 ≤ s := (cone p i (by omega)).2.2
  have sc : 8*s ≤ 1 := small_sine p i (by omega)
  have top : c ≤ 1 := atMost _ _ u
  have pos := p.pos
  have tiny := p.tiny
  have nn : (0:Rat) ≤ N := Rat.natCast_le_natCast.mpr (Nat.zero_le N)
  have n := Rat.mul_nonneg nn (Rat.le_of_lt pos)
  have close := p.close
  have t : 8*p.b ≤ 1 := by grind
  have cc := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ c by grind)
  have ss := Rat.mul_le_mul_of_nonneg_right sc hs
  have cs := Rat.mul_le_mul_of_nonneg_right top hs
  have q := Rat.mul_le_mul_of_nonneg_left (show 1/2 ≤ c*c-s*s by grind)
    (show 0 ≤ p.a by grind)
  have r := Rat.mul_le_mul_of_nonneg_left (show 8*(c*s) ≤ 1 by grind) (Rat.le_of_lt pos)
  have gain := Rat.mul_le_mul_of_nonneg_left
    (show 1 ≤ 4*(p.a*(c*c-s*s) - 2*p.b*c*s) by grind) (Rat.le_of_lt pos)
  have eq := congrArg (fun z => z*c*s) v
  change p.b ≤ 4*((p.a*c-p.b*s)*(p.b*c+p.a*s)-c*s)
  grind

def tilted (x : Vec k) := (1/2:Rat) + total x * x.2 * (k:Rat)⁻¹

theorem uniform_margin (N k : Nat) :
    ∃ p : Step N, ∀ a : Fin k, ∀ i, i < N →
    1 ≤ 64*((N:Rat)+1)*k*(tilted (state p a (i+1)) - tilted (state p a i)) := by
  obtain ⟨p,hp⟩ := sized_step N
  refine ⟨p,?_⟩
  intro a i hi
  have x (j) : total (state p a j) = (phase p j).1 := congrArg Prod.fst (trajectory p a j)
  have y (j) : (state p a j).2 = (phase p j).2 := congrArg Prod.snd (trajectory p a j)
  have nn : (0:Rat) ≤ N := Rat.natCast_le_natCast.mpr (Nat.zero_le N)
  have b := Rat.mul_le_mul_of_nonneg_left (tilted_gain p i hi)
    (show (0:Rat) ≤ 16*((N:Rat)+1) by grind)
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt a.isLt)))
  simp only [tilted,x,y]
  have cancel (z : Rat) : (k:Rat)*(z*(k:Rat)⁻¹) = z := by grind
  have ce (u v : Rat) : 64*((N:Rat)+1)*k*(1/2+u*(k:Rat)⁻¹-(1/2+v*(k:Rat)⁻¹)) = 64*((N:Rat)+1)*(u-v) := by
    have c := cancel u
    have d := cancel v
    grind
  rw [ce]
  grind

theorem tilted_range (p : Step N) (a : Fin k) (n : Nat) :
    0 ≤ tilted (state p a n) ∧ tilted (state p a n) ≤ 1 := by
  have x : total (state p a n) = (phase p n).1 := congrArg Prod.fst (trajectory p a n)
  have y : (state p a n).2 = (phase p n).2 := congrArg Prod.snd (trajectory p a n)
  have sq (z : Rat) : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Rat.mul_nonneg h h
    · have w : 0 ≤ -z := by grind
      have := Rat.mul_nonneg w w
      grind
  have u := sq ((phase p n).1 + (phase p n).2)
  have v := sq ((phase p n).1 - (phase p n).2)
  have w := norm p n
  have hk : (1:Rat) ≤ k := Rat.natCast_le_natCast.mpr (Nat.zero_lt_of_lt a.isLt)
  have h := Rat.inv_pos.mpr (show (0:Rat) < k by grind)
  have c := Rat.mul_inv_cancel _ (Rat.ne_of_gt (show (0:Rat) < k by grind))
  have hi := Rat.mul_le_mul_of_nonneg_right
    (show 2*((phase p n).1 * (phase p n).2) ≤ k by grind) (Rat.le_of_lt h)
  have lo := Rat.mul_le_mul_of_nonneg_right
    (show -(k:Rat) ≤ 2*((phase p n).1 * (phase p n).2) by grind) (Rat.le_of_lt h)
  rw [tilted,x,y]
  grind
end Distinction.Quantum
