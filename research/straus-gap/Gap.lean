import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

namespace Straus

def Solution (p x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ x ≤ z ∧ 4*x*y*z = p*(x*y + x*z + y*z)

def Conjecture : Prop := ∀ n : ℕ, 2 ≤ n → ∃ x y z, Solution n x y z

def Window (p x : ℕ) : Prop :=
  p < 4*x ∧ 2*x ≤ p ∧ 22*(p+1) ≤ 23*(p+1-2*x)^2

def Sharp : Prop := ∀ p x y z : ℕ, p.Prime → p % 24 = 1 →
  Solution p x y z → Window p x

set_option maxHeartbeats 2000000

private theorem square16 (a : ℕ) :
    a^2 % 16 = 0 ∨ a^2 % 16 = 1 ∨ a^2 % 16 = 4 ∨ a^2 % 16 = 9 := by
  have H : ∀ r : Fin 16, r.val^2 % 16 = 0 ∨ r.val^2 % 16 = 1 ∨
      r.val^2 % 16 = 4 ∨ r.val^2 % 16 = 9 := by decide
  rw [Nat.pow_mod]
  exact H ⟨a%16, by omega⟩

private theorem square9 (a : ℕ) :
    a^2 % 9 = 0 ∨ a^2 % 9 = 1 ∨ a^2 % 9 = 4 ∨ a^2 % 9 = 7 := by
  have H : ∀ r : Fin 9, r.val^2 % 9 = 0 ∨ r.val^2 % 9 = 1 ∨
      r.val^2 % 9 = 4 ∨ r.val^2 % 9 = 7 := by decide
  rw [Nat.pow_mod]
  exact H ⟨a%9, by omega⟩

private theorem obstruction {p k a : ℕ} (hp : p%24 = 1) (hk : k%4 = 3)
    (he : k*a^2 + (p+1) = k*(p+1)) : 23 ≤ k := by
  by_contra! h
  have H : k = 3 ∨ k = 7 ∨ k = 11 ∨ k = 15 ∨ k = 19 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl
  · omega
  · have := square9 a
    omega
  · have := square16 a
    omega
  · omega
  · have := square16 a
    omega

theorem attained : Nat.Prime 24793 ∧ 24793 % 24 = 1 ∧
    Solution 24793 12320 12474 3534490080 ∧
    23*(24793+1-2*12320)^2 = 22*(24793+1) := by
  constructor
  · norm_num
  · unfold Solution
    decide

private theorem small {p x : ℕ} (hp : 25 ≤ p) (hx : 5*x ≤ 2*p) :
    2*x ≤ p ∧ 22*(p+1) ≤ 23*(p+1-2*x)^2 := by
  have h : p+5 ≤ 5*(p+1-2*x) := by omega
  constructor
  · omega
  · nlinarith [Nat.mul_le_mul h h, Nat.mul_le_mul_left (p-25) hp,
      Nat.sub_add_cancel hp, Nat.mul_le_mul_left p hp]

private theorem squeeze {p x y k : ℕ} (hp : p%24 = 1) (hb : 25 ≤ p)
    (hx : 2*p < 5*x) (hy : x ≤ y) (hk : k%4 = 3)
    (e : 4*k*x*y = k*p*(x+y)+(x+y)) :
    2*x ≤ p ∧ 22*(p+1) ≤ 23*(p+1-2*x)^2 := by
  have H : p < x+y := by
    by_contra! bad
    have m := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (x+y) bad)
    have g : 4*x*y ≤ (x+y)^2 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hy
      rw [hd]
      nlinarith
    nlinarith only [e, m, Nat.mul_le_mul_left k g, show 0 < x+y by omega]
  by_cases h : x+y = p+1
  · have f : k*(y-x)^2+(p+1) = k*(p+1) := by
      have g : (y-x)^2+4*x*y = (x+y)^2 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hy
        rw [hd, Nat.add_sub_cancel_left]
        ring
      rw [h] at g e
      linarith only [e, congrArg (k * ·) g]
    have b := obstruction hp hk f
    have le : (y-x)^2 < p+1 := by
      by_contra! bad
      linarith only [f, Nat.mul_le_mul_left k bad, hb]
    have pos : 0 < (y-x)^2 := by
      by_contra! bad
      nlinarith only [f, Nat.mul_le_mul_left k bad, Nat.mul_le_mul_right (p+1) b, hb]
    have ne : x ≠ y := by
      rintro rfl
      simp at pos
    rw [show p+1-2*x = y-x by omega]
    exact ⟨by omega, by nlinarith only [f, Nat.mul_le_mul_left (p+1-(y-x)^2) b, congrArg (· * k) (Nat.sub_add_cancel le.le), Nat.sub_add_cancel le.le]⟩
  · have b : 3*(4*x*y) ≤ (3*p+1)*(x+y) := by
      by_contra! bad
      nlinarith only [e, Nat.mul_lt_mul_of_pos_left bad (show 0 < k by omega),
        Nat.mul_le_mul_right (x+y) (show 3 ≤ k by omega)]
    have c : 12*x*(p+2) ≤ 12*x*x+(3*p+1)*(p+2) := by
      nlinarith only [b, Nat.mul_le_mul_left (12*x-(3*p+1)) (show p+2 ≤ x+y by omega),
        congrArg (· * (x+y)) (Nat.sub_add_cancel (show 3*p+1 ≤ 12*x by omega)),
        congrArg (· * (p+2)) (Nat.sub_add_cancel (show 3*p+1 ≤ 12*x by omega))]
    have l : 2*x < p+2 := by
      by_contra! bad
      nlinarith only [b, Nat.mul_le_mul_right y bad, Nat.mul_le_mul_left (3*p+1) hy,
        show 0 < y by omega]
    have u : p+1-2*x+2*x = p+1 := by omega
    have j : 5*(p+2) ≤ 3*(p+1-2*x+1)^2 := by
      nlinarith only [c,
        congrArg (· ^ 2) u, congrArg (· * x) u, u]
    have v : p+1 ≤ (p+1-2*x)^2 := by nlinarith only [j, show 5*(p+1-2*x) ≤ p+5 by omega, hb]
    have ne : 2*x ≠ p+1 := by
      intro hh
      rw [hh] at v
      simp at v
    exact ⟨by omega, by omega⟩

private theorem double {p x y z : ℕ} (hx : 2*p < 5*x) (hy : p ≤ y)
    (hz : 2*p ≤ z) (hp : 0 < p)
    (e : 4*x*y*z = p*(x*y+x*z+y*z)) : False := by
  nlinarith only [e, Nat.mul_le_mul_left (x*z) hy, Nat.mul_le_mul_left (x*y) hz,
    Nat.mul_lt_mul_of_pos_right hx (show 0 < y*z from Nat.mul_pos (by omega) (by omega))]

private theorem single {p x y z : ℕ} (hp : p.Prime) (hr : p%24 = 1) (hb : 25 ≤ p)
    (hx : 2*p < 5*x) (lx : x < p) (hy : x ≤ y) (hz : x ≤ z)
    (e : 4*x*y*z = p*(x*y+x*z+y*z)) (dz : p ∣ z) :
    2*x ≤ p ∧ 22*(p+1) ≤ 23*(p+1-2*x)^2 := by
  by_cases dy : p ∣ y
  · exfalso
    have py := Nat.le_of_dvd (show 0 < y by omega) dy
    have pz := Nat.le_of_dvd (show 0 < z by omega) dz
    have yy : y = p := by
      by_contra h
      have m : 2*p ≤ y := by
        obtain ⟨u,hu⟩ := dy
        have : 2 ≤ u := by
          by_contra! f
          rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> simp at hu <;> omega
        nlinarith
      exact double hx pz m hp.pos (by linarith only [e])
    have zz : z = p := by
      by_contra h
      have m : 2*p ≤ z := by
        obtain ⟨u,hu⟩ := dz
        have : 2 ≤ u := by
          by_contra! f
          rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> simp at hu <;> omega
        nlinarith
      exact double hx py m hp.pos e
    rw [yy, zz] at e
    have : 2*x = p := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) (by linarith only [e])
    omega
  obtain ⟨w, rfl⟩ := dz
  have f : 4*x*y*w = x*y+x*(p*w)+y*(p*w) :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by linarith only [e])
  have d : p ∣ (4*w-1)*(x*y) := by
    refine ⟨w*(x+y), ?_⟩
    have hw : 0 < w := Nat.pos_of_mul_pos_left (show 0 < p*w by omega)
    linarith only [f, congrArg (· * (x*y)) (Nat.sub_add_cancel (show 1 ≤ 4*w by omega))]
  have dx : ¬p ∣ x := fun h => (Nat.not_le_of_gt lx) (Nat.le_of_dvd (by omega) h)
  obtain ⟨k,hk⟩ := (hp.dvd_mul.mp d).resolve_right (mt hp.dvd_mul.mp (by tauto))
  have hw : 0 < w := Nat.pos_of_mul_pos_left (show 0 < p*w by omega)
  have g : 4*w = p*k+1 := by omega
  have r : k%4 = 3 := by
    obtain ⟨a,ha⟩ : ∃ a, p = 4*a+1 := ⟨p/4, by omega⟩
    have : 4*w = 4*(a*k)+k+1 := by rw [ha] at g; linarith only [g]
    omega
  apply squeeze hr hb hx hy r
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  linarith only [f, congrArg (· * (x*y)) g, congrArg (· * (p*(x+y))) g]

theorem sharp : Sharp := by
  intro p x y z hp hr sol
  obtain ⟨h, hy, hz, e⟩ := sol
  have hb : 25 ≤ p := by have := hp.two_le; omega
  have yp : 0 < y := by omega
  have zp : 0 < z := by omega
  constructor
  · by_contra! bad
    nlinarith only [e, Nat.mul_le_mul_right (y*z) bad, Nat.mul_pos hp.pos (Nat.mul_pos h yp),
      Nat.mul_pos hp.pos (Nat.mul_pos h zp)]
  by_cases hx : 5*x ≤ 2*p
  · exact small hb hx
  have lx : x < p := by
    by_contra! bad
    nlinarith only [e, Nat.mul_le_mul_right (y*z) bad, Nat.mul_le_mul_left (p*z) hy,
      Nat.mul_le_mul_left (p*y) hz, Nat.mul_pos h (Nat.mul_pos yp zp)]
  have d : p ∣ 4*x*y*z := ⟨_, e⟩
  have d4 : ¬p ∣ 4 := fun a => by have := Nat.le_of_dvd (by decide : 0 < 4) a; omega
  have dx : ¬p ∣ x := fun a => (Nat.not_le_of_gt lx) (Nat.le_of_dvd h a)
  simp only [hp.dvd_mul, d4, dx, false_or] at d
  rcases d with dy|dz
  · exact single hp hr hb (by omega) lx hz hy (by linarith only [e]) dy
  · exact single hp hr hb (by omega) lx hy hz e dz
end Straus
