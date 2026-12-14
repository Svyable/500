import Init
set_option autoImplicit false
namespace Distinction.Quantum

-- Cayley step (a,b) of a plane rotation. Its angle depends on the horizon.
structure Step (N : Nat) where
  a : Rat
  b : Rat
  unit : a*a + b*b = 1
  pos : 0 < b
  tiny : 8*((N:Rat)+1)*b ≤ 1
  close : 1-a ≤ b

theorem sized_step (N : Nat) : ∃ p : Step N, 1 ≤ 16*((N:Rat)+1)*p.b := by
  let D : Rat := 16*((N:Rat)+1)
  have hn : (0:Rat) ≤ N := Rat.natCast_le_natCast.mpr (Nat.zero_le N)
  have hd : 1 ≤ D := by unfold D; grind
  have hp : 0 < D*D+1 := by
    have := Rat.mul_nonneg (a:=D) (b:=D) (by grind) (by grind)
    grind
  let w := (D*D+1)⁻¹
  have hw : 0 < w := Rat.inv_pos.mpr hp
  have ew : (D*D+1)*w = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  let b := 2*D*w
  have hb : 0 < b := Rat.mul_pos (by grind) hw
  refine ⟨⟨1-2*w,b,?_,hb,?_,?_⟩,?_⟩
  · have e := congrArg (fun r => r*w) ew
    unfold b
    grind
  · have e : 8*((N:Rat)+1)*b = D*D*w := by unfold b D; grind
    rw [e]
    grind
  · have e := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hw)
    unfold b
    grind

  · have s := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ D by grind)
    have u := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ D*D by grind) (Rat.le_of_lt hw)
    change 1 ≤ D*(2*D*w)
    grind

theorem small_step (N : Nat) : Nonempty (Step N) := by
  obtain ⟨p,_⟩ := sized_step N
  exact ⟨p⟩

variable {N : Nat}
def spin (p : Step N) (x : Rat × Rat) : Rat × Rat :=
  (p.a*x.1 - p.b*x.2, p.b*x.1 + p.a*x.2)

def phase (p : Step N) : Nat → Rat × Rat
  | 0 => (1,0)
  | n+1 => spin p (phase p n)

theorem preserves (p : Step N) (x y : Rat × Rat) :
    (spin p x).1 * (spin p y).1 + (spin p x).2 * (spin p y).2 =
    x.1*y.1 + x.2*y.2 := by
  have e := congrArg (fun a => a * (x.1*y.1+x.2*y.2)) p.unit
  simp only [spin]
  grind

theorem norm (p : Step N) (n : Nat) :
    (phase p n).1 * (phase p n).1 + (phase p n).2 * (phase p n).2 = 1 := by
  induction n with
  | zero => simp only [phase]; grind
  | succ n ih => rw [phase,preserves,ih]

private theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have a : 0 ≤ -x := by grind
    have := Rat.mul_nonneg a a
    grind

private theorem bound (x y : Rat) (e : x*x+y*y = 1) : x ≤ 1 := by
  have a := square y
  have b := square (x-1)
  grind

theorem step_growth (p : Step N) (x : Rat × Rat) (e : x.1*x.1+x.2*x.2 = 1)
    (h : 3 ≤ 4*x.1) (s : 0 ≤ x.2) :
    x.1-2*p.b ≤ (spin p x).1 ∧ x.2 < (spin p x).2 := by
  have c := bound _ _ e
  have b := bound _ _ p.unit
  have d := p.close
  have pos := p.pos
  have u := square (x.2-1/2)
  have t := square (x.1-3/4)
  have small : x.2 < 3/4 := by grind
  have k := Rat.mul_le_mul_of_nonneg_right d (show 0 ≤ x.1 by grind)
  have l := Rat.mul_le_mul_of_nonneg_right d s
  have m := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt pos)
  have n := Rat.mul_lt_mul_of_pos_left (show x.2 < x.1 by grind) pos
  simp only [spin]
  grind

theorem cone (p : Step N) (i : Nat) (hi : i ≤ N) :
    1-2*(i:Rat)*p.b ≤ (phase p i).1 ∧ 3 ≤ 4*(phase p i).1 ∧ 0 ≤ (phase p i).2 := by
  induction i with
  | zero => simp [phase]; grind
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨u,v⟩ := step_growth p _ (norm p i) b c
    have e := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hi) (Rat.le_of_lt p.pos)
    have tiny := p.tiny
    have pos := p.pos
    rw [phase]
    grind

theorem arbitrary_horizon (p : Step N) (i : Nat) (hi : i < N) :
    (phase p i).2 * (phase p i).2 < (phase p (i+1)).2 * (phase p (i+1)).2 := by
  obtain ⟨_,b,c⟩ := cone p i (by omega)
  have inc := (step_growth p _ (norm p i) b c).2
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt inc) c
  have d := Rat.mul_lt_mul_of_pos_left inc (show 0 < (spin p (phase p i)).2 by grind)
  rw [phase]
  grind

end Distinction.Quantum
