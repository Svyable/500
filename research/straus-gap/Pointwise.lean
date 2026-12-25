import Gap

namespace Straus

/-- One divisor of the square, on its lower half. -/
def Hit (p : ℕ) : Prop := ∃ x t : ℕ, Window p x ∧ 0 < t ∧ t ≤ p*x ∧
  t ∣ (p*x)^2 ∧ (4*x-p) ∣ p*x+t

set_option maxHeartbeats 1500000

private theorem project {p x y z : ℕ} (hp : p.Prime) (hr : p%24 = 1)
    (s : Solution p x y z) (o : y ≤ z) : Hit p := by
  have W := sharp p x y z hp hr s
  obtain ⟨hx,hy,hz,e⟩ := s
  let d := 4*x-p
  have g : d+p = 4*x := Nat.sub_add_cancel W.1.le
  have m : d*y*z = p*x*(y+z) := by linarith only [e, congrArg (· * y * z) g]
  have P := Nat.mul_pos hp.pos hx
  have Y : 0 < y := by omega
  have Z : 0 < z := by omega
  have l : p*x < d*y := by
    by_contra! b
    linarith only [m, Nat.mul_le_mul_right z b, Nat.mul_pos P Y]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le l.le
  have tz : t*z = p*x*y := by linarith only [m, congrArg (· * z) ht]
  refine ⟨x,t,W,by omega,?_,?_,y,ht.symm⟩
  · apply (Nat.mul_le_mul_right_iff Z).mp
    rw [tz]
    exact Nat.mul_le_mul_left _ o
  · have u : p*x ≤ d*z := by linarith only [l, Nat.mul_le_mul_left d o]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le u
    refine ⟨v, ?_⟩
    linarith only [congrArg (· * t) hv, congrArg (· * d) tz, congrArg (· * (p*x)) ht]

private theorem liftHit {p : ℕ} (hp : p.Prime) (hr : p%24 = 1)
    (hit : Hit p) : ∃ x y z, Solution p x y z := by
  obtain ⟨x,t,⟨lo,hi,_⟩,ht,_,divt,y,ey⟩ := hit
  let d := 4*x-p
  have hd : d+p = 4*x := Nat.sub_add_cancel lo.le
  have dp : 0 < d := by unfold d; omega
  have yp : p*x+t = d*y := ey
  have xp : 0 < x := by omega
  have px := Nat.mul_pos hp.pos xp
  have cp : t.Coprime d := by
    apply Nat.coprime_of_dvd
    intro q hq qt qd
    have qpx := (Nat.dvd_add_iff_left qt).mpr (show q ∣ p*x+t by rw [yp]; exact dvd_mul_of_dvd_left qd _)
    have qp : q ∣ p := by
      rcases hq.dvd_mul.mp qpx with a|a
      · exact a
      · exact (Nat.dvd_add_iff_right qd).mpr (by rw [hd]; exact dvd_mul_of_dvd_right a _)
    have eq := (hp.eq_one_or_self_of_dvd q qp).resolve_left hq.ne_one
    subst q
    have : p ∣ 4*x := by rw [← hd]; exact dvd_add qd (dvd_refl _)
    rcases hp.dvd_mul.mp this with a|a
    · have := Nat.le_of_dvd (by decide : 0 < 4) a
      have := hp.two_le
      omega
    · have := Nat.le_of_dvd xp a
      omega
  have dv : t ∣ p*x*y := by
    apply cp.dvd_of_dvd_mul_left
    rw [show d*(p*x*y) = (p*x)^2 + t*(p*x) by linarith only [congrArg (· * (p*x)) yp]]
    exact dvd_add divt (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := dv
  have ypos : 0 < y := Nat.pos_of_mul_pos_left (show 0 < d*y by rw [← yp]; omega)
  have zp : 0 < z := Nat.pos_of_mul_pos_left (show 0 < t*z by
    rw [← hz]; exact Nat.mul_pos px ypos)
  have yz : d*y*z = p*x*(y+z) := by linarith only [hz, congrArg (· * z) yp]
  have dx : d*x ≤ p*x := Nat.mul_le_mul_right _ (by omega)
  refine ⟨x,y,z,xp, (Nat.mul_le_mul_left_iff dp).mp (by omega), ?_, ?_⟩
  · apply (Nat.mul_le_mul_left_iff dp).mp
    apply (Nat.mul_le_mul_right_iff ypos).mp
    linarith only [yz, Nat.mul_le_mul_right y dx, Nat.mul_pos px zp]
  · linarith only [yz, congrArg (· * y * z) hd]

theorem pointwise (p : ℕ) (hp : p.Prime) (hr : p%24 = 1) :
    (∃ x y z, Solution p x y z) ↔ Hit p := by
  refine ⟨?_, liftHit hp hr⟩
  rintro ⟨x,y,z,h⟩
  rcases le_total y z with o|o
  · exact project hp hr h o
  · exact project hp hr (x := x) ⟨h.1,h.2.2.1,h.2.1,by linarith only [h.2.2.2]⟩ o

private theorem primeCase (H : ∀ p : ℕ, p.Prime → p%24 = 1 → Hit p)
    (p : ℕ) (hp : p.Prime) : ∃ x y z, Solution p x y z := by
  rcases hp.eq_two_or_odd with rfl|odd
  · exact ⟨1,2,2,by unfold Solution; decide⟩
  by_cases c : p%4 = 3
  · obtain ⟨a,rfl⟩ : ∃ a, p = 4*a+3 := ⟨p/4, by omega⟩
    refine ⟨a+1,2*(4*a+3)*(a+1),2*(4*a+3)*(a+1),by omega,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · ring
  by_cases b : p%8 = 5
  · obtain ⟨a,rfl⟩ : ∃ a, p = 8*a+5 := ⟨p/8, by omega⟩
    refine ⟨2*(a+1),(8*a+5)*(a+1),2*(8*a+5)*(a+1),by omega,?_,?_,?_⟩
    · nlinarith
    · nlinarith
    · ring
  by_cases r : p%3 = 2
  · obtain ⟨a,rfl⟩ : ∃ a, p = 3*a+2 := ⟨p/3, by omega⟩
    refine ⟨a+1,3*a+2,(3*a+2)*(a+1),by omega,by omega,?_,?_⟩
    · nlinarith
    · ring
  have ne : p%3 ≠ 0 := by
    intro eq
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero eq)
    omega
  exact liftHit hp (by omega) (H p hp (by omega))

/-- The global conjecture with the sharp upper boundary and only one congruence. -/
theorem reduction : Conjecture ↔ ∀ p : ℕ, p.Prime → p%24 = 1 → Hit p := by
  constructor
  · exact fun h p hp hr => (pointwise p hp hr).mp (h p hp.two_le)
  intro H n hn
  obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := primeCase H p hp
  have hm := Nat.pos_of_mul_pos_left (show 0 < p*m by omega)
  exact ⟨x*m,y*m,z*m,Nat.mul_pos hx hm,Nat.mul_le_mul_right m hy,
    Nat.mul_le_mul_right m hz,by linarith only [congrArg (· * m^3) e]⟩

end Straus
