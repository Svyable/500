import Gap

namespace Erdos600

private theorem rise {q x y : Nat} (h : x < y) : q*x + q ≤ q*y := by
  simpa [Nat.mul_add] using Nat.mul_le_mul_left q (show x+1 ≤ y from h)

private theorem triple {P q n d e f : Nat} (hn : 0 < n) (hq : 9*P ≤ 4*q)
    (lo : P*n ≤ q*d) (next : P*n*n + 2*(q*d) ≤ (n+1)*(q*e))
    (last : P*n*n + 2*(q*d) + 2*(q*e) ≤ (n+2)*(q*f)) :
    6*(P*n) + 9*P ≤ 2*(q*d) + 2*(q*e) + 2*(q*f) := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n (q*e)] at next
  rw [Nat.add_mul, Nat.mul_comm n (q*f)] at last
  by_cases low : f ≤ min d e
  · have a := Nat.mul_le_mul_left q (Nat.le_trans low (Nat.min_le_left _ _))
    have b := Nat.mul_le_mul_left q (Nat.le_trans low (Nat.min_le_right _ _))
    have u : P*n ≤ q*f := Nat.le_of_mul_le_mul_right (by omega) hn
    have v : P*n + 2*P ≤ q*f := by
      apply Nat.le_of_mul_le_mul_right _ hn
      rw [Nat.add_mul, Nat.mul_assoc 2 P n]
      omega
    omega
  by_cases up : d < e
  · have a := rise (q := q) up
    have b := rise (q := q) (show d < f by omega)
    omega
  have a := Nat.mul_le_mul_left q (show e ≤ d by omega)
  have b := rise (q := q) (show e < f by omega)
  have u : P*n + P ≤ q*e := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.add_mul]
    omega
  omega

private theorem step_gain {n r q : Nat} (hn : 0 < n) (hr : 2 ≤ r) :
    ∃ d, q*A r n ≤ n*(q*d) ∧ q*A r n + 2*(q*d) ≤ q*A (r+1) (n+1) := by
  obtain ⟨d,a,b⟩ := degree_step hn hr (maximum_A r n).1 (maximum_A _ _)
  refine ⟨d,?_,?_⟩
  · rw [Nat.mul_left_comm n q]
    exact Nat.mul_le_mul_left q a
  rw [Nat.mul_left_comm 2 q, ← Nat.mul_add]
  exact Nat.mul_le_mul_left q b

theorem three_density {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hq : 9*p ≤ 2*q) (dense : 2*p*n*n ≤ q*A r n) :
    2*p*(n+3)*(n+3) ≤ q*A (r+3) (n+3) := by
  obtain ⟨d,da,db⟩ := step_gain (q := q) hn hr
  obtain ⟨e,ea,eb⟩ := step_gain (q := q) (by omega : 0 < n+1) (by omega : 2 ≤ r+1)
  obtain ⟨f,fa,fb⟩ := step_gain (q := q) (by omega : 0 < n+2) (by omega : 2 ≤ r+2)
  rw [Nat.mul_comm n (q*d)] at da
  have lo := Nat.le_of_mul_le_mul_right (Nat.le_trans dense da) hn
  have g := triple hn (by omega : 9*(2*p) ≤ 4*q) lo
    (show 2*p*n*n + 2*(q*d) ≤ (n+1)*(q*e) by omega)
    (show 2*p*n*n + 2*(q*d) + 2*(q*e) ≤ (n+2)*(q*f) by omega)
  rw [Nat.mul_add (2*p) n 3, Nat.add_mul, Nat.mul_add (2*p*n) n 3,
    Nat.mul_add (2*p*3) n 3, Nat.mul_right_comm (2*p) 3 n]
  omega

theorem offset_density {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hq : 9*p ≤ 2*q) (dense : 2*p*n*n ≤ q*A r n) (t : Nat) (ht : 2 ≤ t) :
    2*p*(n+t)*(n+t) ≤ q*A (r+t) (n+t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · rcases (show t = 2 ∨ t = 3 by omega) with rfl | rfl
      · exact two_step_density hn hr (by omega) dense
      exact three_density hn hr hq dense
    have a := ih (t-2) (by omega) (by omega)
    have b := two_step_density (by omega : 0 < n+(t-2)) (by omega : 2 ≤ r+(t-2))
      (by omega : 4*p ≤ q) a
    rwa [show n+(t-2)+2 = n+t by omega, show r+(t-2)+2 = r+t by omega] at b

theorem jump_shadow {p q n r s t j : Nat} (hn : 0 < n) (hq : 9*p ≤ 2*q)
    (a : LeastLevel p q n r) (b : LeastLevel p q (n+1) s)
    (c : LeastLevel p q (n+j) t) (hj : 2 ≤ j) :
    (t : Int) - s ≤ (j : Int) - ((s : Int) - r) := by
  have := b.1
  have h := c.2.2 (r+j) (by omega) (offset_density hn a.1 hq a.2.1 j hj)
  omega

#print axioms three_density
#print axioms offset_density
#print axioms jump_shadow
end Erdos600
